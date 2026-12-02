'use strict';

const ARRIVE = 'https://arrivelah2.busrouter.sg/?id=';
const STOPS_URL = 'https://data.busrouter.sg/v1/stops.min.json';
const API = 'https://api-open.data.gov.sg/v2/real-time/api/';
const SG_CENTER = [1.3521, 103.8198];
const NEARBY_M = 400;
const NEARBY_MAX = 8;
const COARSE_LOCATION_M = 250; // warn when the reported accuracy is worse than this
const SG_RADIUS_M = 30000;     // beyond this, a position isn't "in Singapore" for map/weather purposes
const inSingapore = ll => distM(ll, SG_CENTER) <= SG_RADIUS_M;
const WALK_M_PER_MIN = 80;
const MAX_WALK_SHOWN_M = 5000; // farther than this a walk time is meaningless, so show nothing
const REFRESH_MS = 30000;
const STORE_KEY = 'bsg.saved';

let stops = null;      // {code: [lng, lat, name, road]}
let saved = loadSaved();
let here = null;       // [lat, lng] or null
let hereAcc = null;    // accuracy radius in metres, if the device reported one
let mapCentered = false; // map has been centred on the user's position
let geoState = 'pending'; // pending | ok | denied | unavailable
let tab = 'stops';
let map = null, markerLayer = null, youLayer = null, popupOpen = false;
let pendingOpen = null;            // stop code whose popup should open once its marker is drawn
const markersByCode = new Map();   // code -> circleMarker currently on the map
let stopsError = null; // message if the stop list failed to load

/* ---------- helpers ---------- */
function h(tag, attrs, ...kids) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (k === 'class') el.className = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (v !== false && v != null) el.setAttribute(k, v);
  }
  for (const kid of kids.flat()) el.append(kid instanceof Node ? kid : document.createTextNode(kid ?? ''));
  return el;
}
function loadSaved() {
  try {
    const v = JSON.parse(localStorage.getItem(STORE_KEY));
    return Array.isArray(v) ? v.filter(x => typeof x === 'string') : [];
  } catch { return []; }
}
function persist() { try { localStorage.setItem(STORE_KEY, JSON.stringify(saved)); } catch {} }
function distM(a, b) {
  const R = 6371000, rad = Math.PI / 180;
  const dLat = (b[0] - a[0]) * rad, dLng = (b[1] - a[1]) * rad;
  const s = Math.sin(dLat / 2) ** 2 + Math.cos(a[0] * rad) * Math.cos(b[0] * rad) * Math.sin(dLng / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(s));
}
const stopLL = code => [stops[code][1], stops[code][0]];
const FETCH_TIMEOUT_MS = 15000;
async function getJSON(url) {
  // Without a timeout a hung request would stay "in flight" forever and block every later refresh.
  const signal = typeof AbortSignal.timeout === 'function' ? AbortSignal.timeout(FETCH_TIMEOUT_MS) : undefined;
  try {
    const r = await fetch(url, { signal });
    if (!r.ok) throw new Error('HTTP ' + r.status);
    return await r.json();
  } catch (e) {
    throw e.name === 'TimeoutError' ? new Error('timed out') : e;
  }
}

/* ---------- arrivals ---------- */
const LOAD_TEXT = { SEA: 'Seats', SDA: 'Standing', LSD: 'Crowded' };

function minsFrom(bus) {
  if (!bus.time) return NaN; // new Date(null) is the epoch, which would read as "Arr"
  const ms = new Date(bus.time).getTime() - Date.now();
  return Math.floor(ms / 60000);
}
function busChip(bus) {
  if (!bus) return h('div', { class: 'bus none' }, h('div', { class: 'm' }, '–'), h('div', { class: 'meta' }, 'none'));
  const m = minsFrom(bus);
  if (Number.isNaN(m)) return h('div', { class: 'bus none' }, h('div', { class: 'm' }, '?'), h('div', { class: 'meta' }, 'no time'));
  const meta = [LOAD_TEXT[bus.load] || '', bus.feature === 'WAB' ? '♿' : '', bus.type === 'DD' ? 'DD' : bus.type === 'BD' ? 'Bendy' : '']
    .filter(Boolean).join(' · ');
  return h('div', { class: 'bus ' + (bus.load || 'none'), title: bus.monitored ? '' : 'Scheduled, not tracked' },
    h('div', { class: 'm' }, m <= 0 ? 'Arr' : m + ' min'),
    h('div', { class: 'meta' }, meta + (bus.monitored ? '' : (meta ? ' · ' : '') + 'sched')));
}
function renderServices(data) {
  const svcs = (data.services || []).slice().sort((a, b) =>
    parseInt(a.no, 10) - parseInt(b.no, 10) || a.no.localeCompare(b.no));
  if (!svcs.length) return [h('div', { class: 'msg' }, 'No buses in service right now.')];
  return svcs.map(s => h('div', { class: 'svc' },
    h('div', { class: 'svc-no' }, s.no),
    h('div', { class: 'buses' }, [s.next, s.subsequent, s.next3].map(busChip))));
}
// Last good response per stop. arrivelah caches for 15 s, so fresher fetches add nothing.
const arrivalsCache = new Map(); // code -> {data, at}
const ARRIVALS_FRESH_MS = 15000;   // skip the fetch entirely
const ARRIVALS_SHOW_MS = 60000;    // show while refetching
const ARRIVALS_KEEP_MS = 300000;   // keep on screen if the refetch fails
// One request per stop at a time: several renders (startup, location update, tab return) share it,
// and a slower, older response can't overwrite a newer one in the cache.
const arrivalsInflight = new Map(); // code -> Promise
function fetchArrivals(code) {
  if (arrivalsInflight.has(code)) return arrivalsInflight.get(code);
  const p = getJSON(ARRIVE + encodeURIComponent(code))
    .then(data => {
      // arrivelah reports failures as HTTP 200 with {"error": ...}; don't mistake that for "no buses".
      if (!data || data.error || !Array.isArray(data.services)) throw new Error((data && data.error) || 'unexpected response');
      arrivalsCache.set(code, { data, at: Date.now() });
      return data;
    })
    .finally(() => arrivalsInflight.delete(code));
  arrivalsInflight.set(code, p);
  return p;
}
async function fillArrivals(container, code) {
  const cached = arrivalsCache.get(code);
  const age = cached ? Date.now() - cached.at : Infinity;
  // Times are absolute, so old data would read as every bus "Arr": don't show it as if it were current.
  if (age < ARRIVALS_SHOW_MS) container.replaceChildren(...renderServices(cached.data));
  else container.replaceChildren(h('div', { class: 'msg' }, 'Loading…'));
  if (age < ARRIVALS_FRESH_MS) return;
  try {
    container.replaceChildren(...renderServices(await fetchArrivals(code)));
  } catch (e) {
    const retry = h('button', { class: 'link', onclick: () => fillArrivals(container, code) }, 'Retry');
    if (age < ARRIVALS_KEEP_MS) {
      container.replaceChildren(...renderServices(cached.data),
        h('div', { class: 'msg err' }, 'Could not refresh — showing data from ' +
          new Date(cached.at).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' }) + '. '), retry);
    } else {
      container.replaceChildren(h('div', { class: 'msg err' }, 'Arrival data unavailable (' + e.message + ').'), retry);
    }
  }
}

/* ---------- stop cards ---------- */
function stopCard(code, opts = {}) {
  const s = stops[code];
  const arrivals = h('div');
  const sub = [code, s[3]].filter(Boolean).join(' · ');
  const extra = opts.dist != null && opts.dist <= MAX_WALK_SHOWN_M
    ? ` · ${Math.round(opts.dist)} m, ~${Math.max(1, Math.round(opts.dist / WALK_M_PER_MIN))} min walk` : '';
  const isSaved = saved.includes(code);
  const btn = opts.remove || !isSaved
    ? h('button', { class: 'icon-btn', 'aria-label': opts.remove ? 'Remove stop' : 'Save stop',
        onclick: () => {
          if (!opts.remove) return save(code);
          if (confirm(`Remove ${s[2]} (${code}) from your saved stops?`)) unsave(code);
        } }, opts.remove ? '✕' : '☆')
    : h('span', { class: 'stop-sub', 'aria-label': 'Saved' }, '★');
  const card = h('div', { class: 'card', 'data-code': code },
    h('div', { class: 'stop-head' },
      h('div', {}, h('div', { class: 'stop-name' }, s[2]), h('div', { class: 'stop-sub' }, sub + extra)),
      btn),
    arrivals);
  card._arrivals = arrivals;
  return card;
}
function loadCards(root) {
  root.querySelectorAll('.card[data-code]').forEach(c => fillArrivals(c._arrivals, c.dataset.code));
}

function legend() {
  return h('p', { class: 'legend' }, 'Bar colour: green seats · amber standing · red crowded. ♿ wheelchair accessible. “sched” = not live-tracked.');
}

/* ---------- views ---------- */
// Placeholder shown in place of a view until the stop list is available (or has failed).
function stopsUnavailable() {
  if (stopsError) {
    return h('div', { class: 'card' }, h('p', { class: 'err' }, 'Could not load the stop list (' + stopsError + ').'),
      h('button', { class: 'primary', onclick: () => location.reload() }, 'Reload'));
  }
  return h('div', { class: 'msg' }, 'Loading stops…');
}
function renderStops() {
  const root = document.getElementById('tab-stops');
  if (!stops) return root.replaceChildren(stopsUnavailable());
  const codes = saved.filter(c => stops[c]);
  if (!codes.length) {
    return root.replaceChildren(
      h('div', { class: 'card' },
        h('p', {}, 'No saved stops yet.'),
        h('button', { class: 'primary', onclick: () => setTab('add') }, 'Pick a stop on the map')));
  }
  const cards = codes.map(c => {
    const d = here ? distM(here, stopLL(c)) : null;
    return stopCard(c, { remove: true, dist: d });
  });
  root.replaceChildren(legend(), ...cards);
  loadCards(root);
}

function renderNearby() {
  const root = document.getElementById('tab-nearby');
  if (!stops) return root.replaceChildren(stopsUnavailable());
  if (geoState === 'pending') return root.replaceChildren(h('div', { class: 'msg' }, 'Finding your location…'));
  if (!here) {
    const why = !window.isSecureContext ? 'Location only works on a secure (https) page.'
      : geoState === 'denied' ? 'Location permission was denied.' : 'Location is unavailable.';
    return root.replaceChildren(h('div', { class: 'card' },
      h('p', {}, why + ' Nearby stops need your location; your saved stops still work.'),
      h('button', { class: 'primary', onclick: retryLocation }, 'Try again')));
  }
  const near = Object.keys(stops)
    .map(code => ({ code, d: distM(here, stopLL(code)) }))
    .filter(x => x.d <= NEARBY_M)
    .sort((a, b) => a.d - b.d)
    .slice(0, NEARBY_MAX);
  const coarse = hereAcc > COARSE_LOCATION_M
    ? [h('p', { class: 'msg err' }, `Your location is only accurate to about ${Math.round(hereAcc)} m, so these results may be off.`)] : [];
  if (!near.length) return root.replaceChildren(...coarse, h('div', { class: 'msg' }, `No bus stops within ${NEARBY_M} m.`));
  root.replaceChildren(...coarse, legend(), ...near.map(x => stopCard(x.code, { dist: x.d })));
  loadCards(root);
}

function renderAdd() {
  const status = document.getElementById('add-status');
  status.replaceChildren(...(stops ? [] : [stopsUnavailable()]));
  if (!stops) return;
  if (!map) {
    const start = here && inSingapore(here) ? here : null;
    map = L.map('map', { zoomControl: true }).setView(start || SG_CENTER, start ? 17 : 12);
    mapCentered = !!start;
    L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', {
      maxZoom: 19,
      attribution: '© <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors'
    }).addTo(map);
    markerLayer = L.layerGroup().addTo(map);
    youLayer = L.layerGroup().addTo(map);
    map.on('moveend', drawMarkers);
    // Redrawing removes markers, which would close a popup that auto-pan just opened.
    map.on('popupopen', () => { popupOpen = true; });
    map.on('popupclose', () => { popupOpen = false; drawMarkers(); });
  } else if (here && inSingapore(here) && !mapCentered) {
    map.setView(here, 17);
    mapCentered = true;
  }
  drawYou();
  updateLocStatus();
  setTimeout(() => { map.invalidateSize(); drawMarkers(); }, 0);
}
// "You are here": an orange dot plus an accuracy circle. Not interactive, so taps reach the stop markers below.
function drawYou() {
  document.getElementById('locate').hidden = !here;
  if (!map) return;
  youLayer.clearLayers();
  if (!here) return;
  if (hereAcc > 0) {
    L.circle(here, { radius: Math.min(hereAcc, 3000), interactive: false, weight: 1,
      color: '#f26b00', fillColor: '#f26b00', fillOpacity: .12 }).addTo(youLayer);
  }
  L.marker(here, { interactive: false, keyboard: false, zIndexOffset: -1000,
    icon: L.divIcon({ className: 'you-dot', html: '<span></span>', iconSize: [22, 22] }) }).addTo(youLayer);
}
function drawMarkers() {
  if (!map || !stops || popupOpen) return;
  markerLayer.clearLayers();
  markersByCode.clear();
  if (map.getZoom() < 16) return;
  const b = map.getBounds();
  let n = 0;
  for (const code in stops) {
    const [lng, lat, name, road] = stops[code];
    if (!b.contains([lat, lng])) continue;
    if (++n > 300) break;
    const isSaved = saved.includes(code);
    const m = L.circleMarker([lat, lng], {
      radius: 9, weight: 2, color: isSaved ? '#1a9a4a' : '#0b5fff',
      fillColor: isSaved ? '#1a9a4a' : '#0b5fff', fillOpacity: .6
    });
    m.on('click', () => {
      const pop = h('div', {}, h('b', {}, name), h('br'), `${code} · ${road || ''}`, h('br'),
        isSaved
          ? h('button', { class: 'primary', onclick: () => { unsave(code); map.closePopup(); } }, 'Remove')
          : h('button', { class: 'primary', onclick: () => { save(code); map.closePopup(); } }, 'Save stop'));
      m.bindPopup(pop).openPopup();
    });
    m.addTo(markerLayer);
    markersByCode.set(code, m);
  }
  if (pendingOpen) {
    const m = markersByCode.get(pendingOpen);
    pendingOpen = null;
    if (m) m.fire('click'); // opens the same Save/Remove popup as tapping the marker
  }
}

/* ---------- stop search ---------- */
const SEARCH_MAX = 8;
function searchStops(raw) {
  const q = raw.trim().toLowerCase();
  const digits = /^\d+$/.test(q);
  if (!stops || !q || (!digits && q.length < 2)) return { hits: [], total: 0 };
  const tokens = q.split(/\s+/);
  const hits = [];
  for (const code in stops) {
    const name = stops[code][2].toLowerCase();
    const hay = name + ' ' + (stops[code][3] || '').toLowerCase();
    let score;
    if (code === q) score = 0;
    else if (code.startsWith(q)) score = 1;
    else if (digits && code.includes(q)) score = 2;
    else if (tokens.every(t => hay.includes(t))) score = name.startsWith(q) ? 2.5 : 3;
    else continue;
    hits.push({ code, score, d: here ? distM(here, stopLL(code)) : 0 });
  }
  // best match first; among equals, nearest to you (or by name when location is unknown)
  hits.sort((a, b) => a.score - b.score || (here ? a.d - b.d : stops[a.code][2].localeCompare(stops[b.code][2])));
  return { hits: hits.slice(0, SEARCH_MAX), total: hits.length };
}
function renderSearch() {
  const box = document.getElementById('search-results');
  const q = document.getElementById('search').value;
  if (!q.trim()) { box.hidden = true; box.replaceChildren(); return; }
  box.hidden = false;
  if (!stops) return box.replaceChildren(h('li', { class: 'note' }, 'Stop list still loading…'));
  const { hits, total } = searchStops(q);
  if (!hits.length) {
    const short = q.trim().length < 2 && !/^\d+$/.test(q.trim());
    return box.replaceChildren(h('li', { class: 'note' }, short ? 'Keep typing…' : 'No stops match.'));
  }
  const items = hits.map(({ code }) => {
    const [, , name, road] = stops[code];
    return h('li', {}, h('button', { type: 'button', onclick: () => pickSearchResult(code) },
      (saved.includes(code) ? '★ ' : '') + name,
      h('span', { class: 'r-sub' }, [code, road].filter(Boolean).join(' · '))));
  });
  if (total > hits.length) items.push(h('li', { class: 'note' }, `Showing ${hits.length} of ${total}. Keep typing to narrow it down.`));
  box.replaceChildren(...items);
}
function pickSearchResult(code) {
  if (!map || !stops || !stops[code]) return;
  const input = document.getElementById('search');
  input.value = '';
  input.blur(); // dismiss the phone keyboard so the map is visible
  renderSearch();
  map.closePopup();
  pendingOpen = code;
  map.setView(stopLL(code), 18, { animate: false });
  drawMarkers(); // no-op if the move already redrew (popup open) — needed when the view didn't change
}

/* ---------- state changes ---------- */
function save(code) {
  if (!saved.includes(code)) { saved.push(code); persist(); }
  afterChange();
}
function unsave(code) {
  saved = saved.filter(c => c !== code); persist();
  afterChange();
}
function afterChange() {
  drawMarkers();
  renderStops();
  if (tab === 'nearby') renderNearby();
}

function setTab(t) {
  tab = t;
  document.querySelectorAll('nav [role=tab]').forEach(b => {
    const on = b.dataset.tab === t;
    b.setAttribute('aria-selected', String(on));
    b.tabIndex = on ? 0 : -1; // roving tabindex: arrow keys move between tabs
  });
  for (const id of ['stops', 'nearby', 'add']) document.getElementById('tab-' + id).hidden = id !== t;
  if (t === 'stops') renderStops();
  if (t === 'nearby') renderNearby();
  if (t === 'add') renderAdd();
}

function refreshAll() {
  if (tab === 'stops') renderStops();
  else if (tab === 'nearby') renderNearby();
  loadWeather();
}

/* ---------- location ---------- */
// Tracks the position with GPS-grade accuracy while the page is visible. A one-shot, low-accuracy fix
// (Wi-Fi / cell / IP) is often hundreds of metres off and never improves; watching lets it sharpen
// as GPS locks on and follow you as you walk. maximumAge 0 = never reuse an old position.
const GEO_OPTIONS = { enableHighAccuracy: true, maximumAge: 0, timeout: 20000 };
const MOVED_M = 30; // re-render Nearby / distances / weather only after moving this far
let watchId = null, pendingTimer = null;
let lastUsed = null; // position the views were last rendered for

function startLocation() {
  if (watchId !== null) return;
  if (!navigator.geolocation) { geoState = 'unavailable'; updateLocStatus(); return onLocation(); }
  if (geoState !== 'ok') { // no fix yet
    geoState = 'pending';
    if (tab === 'nearby') renderNearby();
    updateLocStatus();
    clearTimeout(pendingTimer);
    // The API's own timeout only starts once permission is granted, so an ignored prompt never reports back.
    pendingTimer = setTimeout(() => {
      if (geoState !== 'pending') return;
      geoState = 'unavailable'; // a late fix still wins: onFix sets state and `here`
      updateLocStatus();
      onLocation();
    }, 15000);
  }
  watchId = navigator.geolocation.watchPosition(onFix, onGeoError, GEO_OPTIONS);
}
function stopLocation() { // GPS drains the battery, so only watch while the page is visible
  if (watchId !== null) navigator.geolocation.clearWatch(watchId);
  watchId = null;
}
function retryLocation() {
  stopLocation();
  if (geoState !== 'ok') geoState = 'unavailable'; // startLocation turns this into 'pending'
  startLocation();
}
function onFix(p) {
  const next = [p.coords.latitude, p.coords.longitude];
  const first = geoState !== 'ok' || !here;
  const wasCoarse = hereAcc > COARSE_LOCATION_M;
  here = next; hereAcc = p.coords.accuracy; geoState = 'ok';
  // A coarse first fix may have centred the map in the wrong place; once GPS corrects it, bring the dot back into view.
  if (map && wasCoarse && inSingapore(next) && !map.getBounds().contains(next)) {
    map.setView(next, Math.max(map.getZoom(), 17));
    mapCentered = true;
  }
  drawYou();
  updateLocStatus();
  const moved = !lastUsed || distM(lastUsed, next) > MOVED_M;
  if (first || moved || wasCoarse !== (hereAcc > COARSE_LOCATION_M)) { lastUsed = next; onLocation(); }
}
function onGeoError(err) {
  if (err.code === 1) { // permission denied: stop asking
    stopLocation();
    here = null; hereAcc = null; lastUsed = null; geoState = 'denied';
  } else if (!here) {
    geoState = 'unavailable'; // timeout / no signal before any fix; the watch keeps trying
  } else {
    return; // keep showing the last known position
  }
  drawYou();
  updateLocStatus();
  onLocation();
}
function updateLocStatus() {
  const el = document.getElementById('loc-status');
  let text;
  if (geoState === 'ok' && here) {
    text = `Location accurate to about ${Math.round(hereAcc)} m` +
      (hereAcc > COARSE_LOCATION_M ? ' — still locking on, or precise location is off for this site.' : '.');
  } else if (geoState === 'pending') text = 'Finding your location…';
  else if (geoState === 'denied') text = window.isSecureContext ? 'Location permission denied, so your position isn\'t shown.' : 'Location only works on a secure (https) page.';
  else text = 'Location unavailable.';
  if (el.textContent !== text) el.textContent = text;
}
function onLocation() {
  loadWeather();
  if (tab === 'nearby') renderNearby();
  if (tab === 'stops') renderStops();
  if (tab === 'add' && map) renderAdd();
}

/* ---------- weather ---------- */
function nearest(items, ll, getLL) {
  let best = null, bd = Infinity;
  for (const it of items) {
    const d = distM(ll, getLL(it));
    if (d < bd) { bd = d; best = it; }
  }
  return best;
}
// data.gov.sg without a key allows 6 requests / 10 s, so share one in-flight
// request and cache the result for 2 minutes (rain readings update every 5 min).
const WEATHER_TTL = 120000;
let weatherCache = null; // {at, promise}
function fetchWeather() {
  if (weatherCache && Date.now() - weatherCache.at < WEATHER_TTL) return weatherCache.promise;
  const promise = Promise.allSettled([getJSON(API + 'two-hr-forecast'), getJSON(API + 'rainfall')])
    .then(r => {
      // retry next time, unless a newer request has already replaced this entry
      if (r.some(x => x.status === 'rejected') && weatherCache && weatherCache.promise === promise) weatherCache = null;
      return r;
    });
  weatherCache = { at: Date.now(), promise };
  return promise;
}
async function loadWeather() {
  const el = document.getElementById('weather');
  try { await renderWeather(el); } catch { setWeather(el, ['Weather unavailable.']); }
}
// The badge is an aria-live region: only touch the DOM when the text actually changed,
// otherwise screen readers would re-announce it on every 30 s refresh.
function setWeather(el, nodes) {
  const text = nodes.map(n => (n instanceof Node ? n.textContent : n)).join('|');
  if (el.dataset.text === text) return;
  el.dataset.text = text;
  el.replaceChildren(...nodes);
}
function forecastPart(res, ref) {
  if (res.status !== 'fulfilled') return null;
  try {
    const d = res.value.data;
    const area = nearest(d.area_metadata, ref, a => [a.label_location.latitude, a.label_location.longitude]);
    const f = d.items[0].forecasts.find(x => x.area === area.name);
    return f ? h('span', {}, h('b', {}, f.forecast), ` in ${area.name} (${d.items[0].valid_period.text})`) : null;
  } catch { return null; }
}
function rainPart(res, ref) {
  if (res.status !== 'fulfilled') return null;
  try {
    const d = res.value.data;
    const reading = d.readings[0];
    const vals = new Map(reading.data.map(x => [x.stationId, x.value]));
    const st = nearest(d.stations.filter(s => vals.has(s.id)), ref, s => [s.location.latitude, s.location.longitude]);
    if (!st) return null;
    const v = vals.get(st.id);
    return h('span', {}, v > 0 ? h('b', {}, `Raining now: ${v} mm`) : 'No rain now', ` near ${st.name}`);
  } catch { return null; }
}
async function renderWeather(el) {
  let ref = here && inSingapore(here) ? here : null;
  if (!ref && stops) { const c = saved.find(x => stops[x]); if (c) ref = stopLL(c); }
  ref = ref || SG_CENTER;
  const [fc, rain] = await fetchWeather();
  // Each feed is rendered on its own so one malformed response doesn't hide the other.
  const parts = [forecastPart(fc, ref), rainPart(rain, ref)].filter(Boolean);
  if (!parts.length) return setWeather(el, ['Weather unavailable.']);
  const out = [];
  parts.forEach((p, i) => { if (i) out.push(h('br')); out.push(p); });
  setWeather(el, out);
}

/* ---------- boot ---------- */
async function boot() {
  document.querySelectorAll('nav [role=tab]').forEach(b => b.addEventListener('click', () => setTab(b.dataset.tab)));
  document.querySelector('nav').addEventListener('keydown', e => {
    const tabs = [...document.querySelectorAll('nav [role=tab]')];
    const i = tabs.indexOf(document.activeElement);
    const next = { ArrowRight: (i + 1) % tabs.length, ArrowLeft: (i + tabs.length - 1) % tabs.length,
                   Home: 0, End: tabs.length - 1 }[e.key];
    if (i < 0 || next === undefined) return;
    e.preventDefault();
    tabs[next].focus();
    setTab(tabs[next].dataset.tab);
  });
  const search = document.getElementById('search');
  search.addEventListener('input', renderSearch);
  search.addEventListener('keydown', e => {
    if (e.key === 'Enter') {
      const first = searchStops(search.value).hits[0];
      if (first) { e.preventDefault(); pickSearchResult(first.code); }
    } else if (e.key === 'Escape') { search.value = ''; renderSearch(); }
  });
  document.getElementById('locate').addEventListener('click', () => {
    if (!map || !here) return;
    map.setView(here, Math.max(map.getZoom(), 17));
    mapCentered = true;
  });
  document.getElementById('refresh').addEventListener('click', refreshAll);
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) return stopLocation(); // no GPS drain in the background
    refreshAll();
    if (geoState !== 'denied') startLocation(); // a denied permission isn't re-asked on every tab return
  });
  setInterval(() => { if (!document.hidden && tab !== 'add') refreshAll(); }, REFRESH_MS);

  renderStops();
  startLocation();
  loadWeather();
  try {
    stops = await getJSON(STOPS_URL);
  } catch (e) {
    stopsError = e.message;
    setTab(tab);
    return;
  }
  setTab(tab);
  loadWeather();
}
boot();
