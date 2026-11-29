"""
Crust n KO · Pedidos
App de pedidos para la pizzería, en Streamlit.

  - Caja:   se arma el pedido, se quitan ingredientes y se envía a cocina.
            Arriba se ven los pedidos que están en cocina y se pueden cancelar.
  - Cocina: pantalla para la tablet; los pedidos llegan solos (se actualiza cada 3 segundos),
            se marcan Listo, y los cancelados desaparecen con un aviso.
  - Menú:   se agregan, cambian o borran productos.

Todo se guarda solo en un Google Sheet; la app crea las pestañas la primera vez:
  Resumen            ventas de hoy y del historial, pizzas vendidas, productos y ventas por día (fórmulas)
  Pedidos            una fila por pedido
  Productos vendidos una fila por producto de cada pedido
  Menú / Ajustes     productos y precios / tiempos de prioridad
Todas las tablets que abren el mismo enlace ven lo mismo.

Secrets que usa (Settings → Secrets en share.streamlit.io):
  PIN = "1234"                      # clave para entrar (opcional pero recomendada)
  SHEET_URL = "https://docs.google.com/spreadsheets/d/.../edit"
  [gcp_service_account]             # el mismo bloque de la app aarons-pricing
"""

import copy
import hashlib
import hmac
import html
import json
import threading
import time
import uuid
from datetime import datetime
from zoneinfo import ZoneInfo

import streamlit as st

# ============================================================
# Configuración
# ============================================================

TZ = ZoneInfo("Australia/Melbourne")
APP_NAME = "Crust n KO · Pedidos"

ORDERS_SHEET = "Pedidos"
MENU_SHEET = "Menú"
ORDER_HEADER = ["ID", "Número", "Fecha", "Hora", "Cliente", "Nota", "Detalle",
                "Total", "Estado", "Hora listo", "Items", "Hora cancelado"]
MENU_HEADER = ["Categoría", "Nombre", "Precio", "Ingredientes"]
SETTINGS_SHEET = "Ajustes"
SETTINGS_HEADER = ["Ajuste", "Valor"]
ITEMS_SHEET = "Productos vendidos"
ITEMS_HEADER = ["ID pedido", "Número", "Fecha", "Hora", "Producto", "Categoría", "Cantidad", "Precio",
                "Subtotal", "Sin", "Nota", "Estado"]
SUMMARY_SHEET = "Resumen"

# Tiempos para las prioridades (se cambian en la pestaña Menú y se guardan en el Sheet)
DEFAULT_SETTINGS = {"base": 7, "extra": 2, "margin": 5}
SETTINGS_LABELS = {
    "base": "Minutos de preparación (pedido de 1 pizza)",
    "extra": "Minutos extra por cada pizza adicional",
    "margin": "Minutos en amarillo antes de pasar a rojo",
}
LEVELS = {
    "green": {"label": "EN TIEMPO", "emoji": "🟢", "color": "#1e8e3e", "text": "#ffffff", "md": "green"},
    "yellow": {"label": "EN ESPERA", "emoji": "🟡", "color": "#f9ab00", "text": "#3b2a00", "md": "orange"},
    "red": {"label": "DEMORADO", "emoji": "🔴", "color": "#d93025", "text": "#ffffff", "md": "red"},
}

PENDING = "Pendiente"
DONE = "Listo"
CANCELLED = "Cancelado"

KEEP_DONE_IN_MEMORY = 300      # pedidos terminados que se guardan en memoria
KITCHEN_REFRESH_SECONDS = 3    # cada cuánto se actualiza la pantalla de cocina
KITCHEN_COLUMNS = 3

SAMPLE_MENU = [
    {"cat": "Pizzas", "name": "Margarita", "price": 18.0,
     "ingredients": ["Salsa de tomate", "Mozzarella", "Albahaca"]},
    {"cat": "Pizzas", "name": "Pepperoni", "price": 21.0,
     "ingredients": ["Salsa de tomate", "Mozzarella", "Pepperoni"]},
    {"cat": "Pizzas", "name": "Hawaiana", "price": 21.0,
     "ingredients": ["Salsa de tomate", "Mozzarella", "Jamón", "Piña"]},
    {"cat": "Pizzas", "name": "Cuatro quesos", "price": 23.0,
     "ingredients": ["Mozzarella", "Queso azul", "Parmesano", "Provolone"]},
    {"cat": "Pizzas", "name": "Vegetariana", "price": 22.0,
     "ingredients": ["Salsa de tomate", "Mozzarella", "Pimiento", "Cebolla", "Champiñones", "Aceitunas"]},
    {"cat": "Pizzas", "name": "Suprema", "price": 25.0,
     "ingredients": ["Salsa de tomate", "Mozzarella", "Pepperoni", "Jamón", "Cebolla", "Pimiento",
                     "Champiñones", "Aceitunas"]},
    {"cat": "Entradas", "name": "Pan de ajo", "price": 7.0, "ingredients": ["Ajo", "Mantequilla", "Perejil"]},
    {"cat": "Entradas", "name": "Alitas (6)", "price": 12.0, "ingredients": ["Salsa BBQ"]},
    {"cat": "Bebidas", "name": "Gaseosa lata", "price": 3.5, "ingredients": []},
    {"cat": "Bebidas", "name": "Agua", "price": 3.0, "ingredients": []},
]


# ============================================================
# Utilidades
# ============================================================

def now():
    return datetime.now(TZ)


def to_float(value, default=None):
    """Convierte '$1,234.50', 18, '18' a float. Devuelve default si no se puede."""
    if value is None:
        return default
    if isinstance(value, (int, float)):
        return default if value != value else float(value)  # NaN
    text = str(value).strip().replace("$", "").replace(",", "")
    if not text:
        return default
    try:
        return float(text)
    except ValueError:
        return default


def money(x):
    return f"${x:,.2f}"


def clean_text(value):
    if value is None or type(value).__name__ in ("NAType", "NaTType"):
        return ""
    if isinstance(value, float) and value != value:  # NaN
        return ""
    return str(value).strip()


def clean_ingredients(value):
    """'Ajo, Perejil , ajo' -> ['Ajo', 'Perejil'] (sin repetidos ni vacíos)."""
    if isinstance(value, (list, tuple)):
        parts = value
    else:
        parts = clean_text(value).split(",")
    out, seen = [], set()
    for p in parts:
        p = clean_text(p)
        if p and p.lower() not in seen:
            seen.add(p.lower())
            out.append(p)
    return out


def normalize_menu(rows):
    """Recibe filas con Categoría/Nombre/Precio/Ingredientes (o cat/name/price/ingredients).
    Devuelve (menu, errores)."""
    menu, errors = [], []
    for i, r in enumerate(rows, start=1):
        name = clean_text(r.get("Nombre", r.get("name")))
        cat = clean_text(r.get("Categoría", r.get("cat"))) or "Otros"
        price_raw = r.get("Precio", r.get("price"))
        ingredients = clean_ingredients(r.get("Ingredientes", r.get("ingredients")))
        if not name:
            if clean_text(price_raw) or ingredients:
                errors.append(f"Fila {i}: falta el nombre del producto.")
            continue
        price = to_float(price_raw)
        if price is None or price < 0:
            errors.append(f"{name}: el precio no es válido.")
            continue
        menu.append({"cat": cat, "name": name, "price": round(price, 2), "ingredients": ingredients})
    return menu, errors


def merge_lines(lines):
    """Junta líneas iguales (mismo producto, mismos ingredientes quitados y misma nota)."""
    merged, index = [], {}
    for ln in lines:
        qty = int(ln.get("qty", 0) or 0)
        if qty <= 0:
            continue
        without = [w for w in ln.get("without", []) if w]
        note = clean_text(ln.get("note"))
        key = (ln["name"], float(ln["price"]), tuple(without), note.lower())
        if key in index:
            merged[index[key]]["qty"] += qty
        else:
            index[key] = len(merged)
            merged.append({"name": ln["name"], "price": float(ln["price"]), "qty": qty,
                           "without": without, "note": note, "cat": clean_text(ln.get("cat"))})
    return merged


def item_text(it):
    s = f"{it['qty']}× {it['name']}"
    extras = []
    if it.get("without"):
        extras.append("SIN " + ", ".join(it["without"]))
    if it.get("note"):
        extras.append(it["note"])
    if extras:
        s += " (" + "; ".join(extras) + ")"
    return s


def order_to_row(o):
    return [
        o["id"], o["num"], o["fecha"], o["hora"], o["cliente"], o["nota"],
        " | ".join(item_text(it) for it in o["items"]),
        o["total"], o["status"], o.get("hora_listo", ""),
        json.dumps(o["items"], ensure_ascii=False), o.get("hora_cancelado", ""),
    ]


def order_item_rows(o, menu_cats=None):
    """Una fila por producto del pedido, para la pestaña "Productos vendidos"."""
    rows = []
    for it in o["items"]:
        cat = it.get("cat") or (menu_cats or {}).get(it["name"], "")
        rows.append([o["id"], o["num"], o["fecha"], o["hora"], it["name"], cat, it["qty"], it["price"],
                     round(it["price"] * it["qty"], 2), ", ".join(it.get("without", [])), it.get("note", ""),
                     o["status"]])
    return rows


def summary_layout():
    """Pestaña "Resumen": fórmulas de Google Sheets que se recalculan solas con cada pedido."""
    pv = "'Productos vendidos'!"
    not_cancelled = '"<>Cancelado"'
    q_today = ('=IFERROR(QUERY(' + pv + '$A$2:$L,"select E, sum(G), sum(I) where L <> \'Cancelado\' '
               'and C = \'"&$B$3&"\' group by E order by sum(G) desc '
               'label E \'Producto\', sum(G) \'Cantidad\', sum(I) \'Ventas\'",0),'
               '"Todavía no hay ventas hoy")')
    q_all = ('=IFERROR(QUERY(' + pv + '$A$2:$L,"select E, sum(G), sum(I) where L <> \'Cancelado\' '
             'and E is not null group by E order by sum(G) desc '
             'label E \'Producto\', sum(G) \'Cantidad\', sum(I) \'Ventas\'",0),'
             '"Todavía no hay ventas")')
    q_days = ('=IFERROR(QUERY(Pedidos!$A$2:$L,"select C, count(A), sum(H) where I <> \'Cancelado\' '
              'and C is not null group by C order by C desc limit 60 '
              'label C \'Fecha\', count(A) \'Pedidos\', sum(H) \'Ventas\'",0),'
              '"Todavía no hay ventas")')
    return [
        ["📊 Resumen de ventas"],
        ["Se calcula solo con cada pedido y no cuenta los cancelados. "
         "Si borras esta pestaña, la app la vuelve a crear."],
        ["Hoy es", '=TEXT(TODAY(),"yyyy-mm-dd")'],
        [],
        ["", "Hoy", "Todo el historial"],
        ["Pedidos",
         f'=COUNTIFS(Pedidos!$C$2:$C,$B$3,Pedidos!$I$2:$I,{not_cancelled})',
         f'=COUNTIFS(Pedidos!$A$2:$A,"?*",Pedidos!$I$2:$I,{not_cancelled})'],
        ["Ventas",
         f'=SUMIFS(Pedidos!$H$2:$H,Pedidos!$C$2:$C,$B$3,Pedidos!$I$2:$I,{not_cancelled})',
         f'=SUMIFS(Pedidos!$H$2:$H,Pedidos!$A$2:$A,"?*",Pedidos!$I$2:$I,{not_cancelled})'],
        ["Pizzas vendidas",
         f'=SUMIFS({pv}$G$2:$G,{pv}$C$2:$C,$B$3,{pv}$F$2:$F,"*pizza*",{pv}$L$2:$L,{not_cancelled})',
         f'=SUMIFS({pv}$G$2:$G,{pv}$F$2:$F,"*pizza*",{pv}$L$2:$L,{not_cancelled})'],
        ["Ticket promedio", "=IF(B6=0,0,B7/B6)", "=IF(C6=0,0,C7/C6)"],
        ["Pedidos cancelados",
         '=COUNTIFS(Pedidos!$C$2:$C,$B$3,Pedidos!$I$2:$I,"Cancelado")',
         '=COUNTIF(Pedidos!$I$2:$I,"Cancelado")'],
        [],
        ["Productos vendidos hoy", "", "", "", "Productos vendidos (todo el historial)", "", "", "",
         "Ventas por día"],
        [q_today, "", "", "", q_all, "", "", "", q_days],
    ]


def _parse_ts(fecha, hora):
    try:
        dt = datetime.strptime(f"{fecha} {hora}", "%Y-%m-%d %H:%M:%S")
    except ValueError:
        try:
            dt = datetime.strptime(f"{fecha} {hora}", "%Y-%m-%d %H:%M")
        except ValueError:
            return None
    return dt.replace(tzinfo=TZ).timestamp()


def row_to_order(row):
    r = [clean_text(c) for c in (list(row) + [""] * len(ORDER_HEADER))[:len(ORDER_HEADER)]]
    (oid, num, fecha, hora, cliente, nota, _detalle, total, estado, hora_listo, items_json,
     hora_cancelado) = r
    if not oid:
        return None
    try:
        items = json.loads(items_json) if items_json else []
        if not isinstance(items, list):
            items = []
    except ValueError:
        items = []
    items = [{"name": clean_text(it.get("name")), "price": to_float(it.get("price"), 0.0),
              "qty": int(to_float(it.get("qty"), 1)), "without": list(it.get("without") or []),
              "note": clean_text(it.get("note")), "cat": clean_text(it.get("cat"))}
             for it in items if isinstance(it, dict)]
    created = _parse_ts(fecha, hora) or time.time()
    status = {DONE.lower(): DONE, CANCELLED.lower(): CANCELLED}.get(estado.lower(), PENDING)

    def closed_at(hora_fin):
        ts = _parse_ts(fecha, hora_fin) or created
        return ts + 86400 if ts < created else ts   # se cerró después de medianoche

    return {"id": oid, "num": int(to_float(num, 0)), "fecha": fecha, "hora": hora,
            "created": created, "cliente": cliente, "nota": nota, "items": items,
            "total": to_float(total, 0.0), "status": status,
            "hora_listo": hora_listo if status == DONE else "",
            "done_at": closed_at(hora_listo) if status == DONE else None,
            "hora_cancelado": hora_cancelado if status == CANCELLED else "",
            "cancel_at": closed_at(hora_cancelado) if status == CANCELLED else None}


def normalize_settings(raw):
    out = dict(DEFAULT_SETTINGS)
    for k in out:
        v = to_float((raw or {}).get(k))
        if v is not None:
            out[k] = int(round(v))
    out["base"] = min(120, max(1, out["base"]))
    out["extra"] = min(60, max(0, out["extra"]))
    out["margin"] = min(120, max(1, out["margin"]))
    return out


def count_pizzas(items, menu_cats=None):
    """Cuenta como pizza todo producto cuya categoría diga 'pizza'."""
    n = 0
    for it in items:
        cat = it.get("cat") or (menu_cats or {}).get(it.get("name"), "")
        if "pizza" in cat.lower():
            n += int(it.get("qty", 1) or 1)
    return n


def priority(o, settings, menu_cats=None, at=None):
    """Verde mientras está dentro del tiempo objetivo, amarillo al pasarlo, rojo al pasar el margen."""
    at = time.time() if at is None else at
    pizzas = count_pizzas(o["items"], menu_cats)
    target = settings["base"] + settings["extra"] * max(0, pizzas - 1)
    elapsed = max(0.0, (at - o["created"]) / 60)
    if elapsed < target:
        level = "green"
    elif elapsed < target + settings["margin"]:
        level = "yellow"
    else:
        level = "red"
    return {"level": level, "target": target, "elapsed": int(elapsed), "elapsed_exact": elapsed,
            "deadline": o["created"] + target * 60, "pizzas": pizzas}


def priority_text(pr):
    """Usa los mismos minutos enteros que el reloj de la tarjeta, para que cuadren."""
    if pr["level"] == "green":
        return f"quedan {max(1, pr['target'] - pr['elapsed'])} min"
    late = pr["elapsed"] - pr["target"]
    return "en el límite" if late <= 0 else f"+{late} min tarde"


def priority_key(o, pr):
    """Primero el que tiene el plazo más cercano (o más vencido)."""
    return (pr["deadline"], o["created"], o["num"])


def settings_ranges(settings, pizzas):
    t = settings["base"] + settings["extra"] * max(0, pizzas - 1)
    r = t + settings["margin"]
    return f"🟢 0–{t} min · 🟡 {t}–{r} min · 🔴 desde {r} min"


def order_key(o):
    """Orden de llegada (si dos pedidos caen en el mismo segundo, decide el número)."""
    return (o["created"], o["fecha"], o["num"])


def recent_orders(orders):
    """Todos los pendientes + los últimos terminados o cancelados."""
    pending = [o for o in orders if o["status"] == PENDING]
    done = sorted((o for o in orders if o["status"] != PENDING), key=order_key)
    keep = pending + done[-KEEP_DONE_IN_MEMORY:]
    return sorted(keep, key=order_key)


# ============================================================
# Errores y reintentos con Google Sheets
# ============================================================

TRANSIENT_CODES = {429, 500, 502, 503, 504}
NETWORK_ERRORS = {"ConnectionError", "Timeout", "ReadTimeout", "ConnectTimeout",
                  "ChunkedEncodingError", "TransportError", "RemoteDisconnected"}


def _status_code(e):
    resp = getattr(e, "response", None)
    code = getattr(resp, "status_code", None)
    if code is None:
        code = getattr(e, "code", None)
    return code if isinstance(code, int) else None


def is_transient(e):
    code = _status_code(e)
    if code is not None:
        return code in TRANSIENT_CODES
    return isinstance(e, (ConnectionError, TimeoutError)) or type(e).__name__ in NETWORK_ERRORS


def with_retry(fn, *args, attempts=4, base_delay=1.0, **kwargs):
    for i in range(attempts):
        try:
            return fn(*args, **kwargs)
        except Exception as e:  # noqa: BLE001
            if i == attempts - 1 or not is_transient(e):
                raise
            time.sleep(base_delay * (2 ** i))


def friendly_error(e):
    name = type(e).__name__
    code = _status_code(e)
    if name == "SpreadsheetNotFound" or code == 404:
        return ("No se encontró el Google Sheet, o todavía no está compartido con la app. "
                "Revisa SHEET_URL en los Secrets y comparte el Sheet como Editor con el correo de abajo.")
    if code == 403:
        return "Google Sheets no da permiso. Comparte el Sheet como Editor con el correo de abajo."
    if code == 429:
        return "Google Sheets está ocupado (demasiadas solicitudes). Se reintenta solo."
    if code is not None and code >= 500:
        return "Google Sheets no responde en este momento. Se reintenta solo."
    if is_transient(e):
        return "Sin conexión con Google Sheets. Se reintenta solo."
    return f"{name}: {str(e)[:200]}"


# ============================================================
# Dónde se guardan los datos
# ============================================================

class MemoryBackend:
    """Modo prueba: todo queda en memoria (se pierde al reiniciar la app)."""
    url = ""

    def __init__(self, menu):
        self._menu = copy.deepcopy(menu)
        self._settings = dict(DEFAULT_SETTINGS)
        self.rows = []
        self.item_rows = []

    def append_items(self, rows):
        self.item_rows.extend(list(r) for r in rows)

    def load_settings(self):
        return dict(self._settings)

    def save_settings(self, settings):
        self._settings = dict(settings)

    def load_menu(self):
        return copy.deepcopy(self._menu)

    def save_menu(self, menu):
        self._menu = copy.deepcopy(menu)

    def load_orders(self):
        return [o for o in (row_to_order(r) for r in self.rows) if o]

    def append_order(self, row):
        self.rows.append(list(row))

    def set_status(self, oid, status, hora_listo, hora_cancelado):
        for r in self.rows:
            if r[0] == oid:
                r.extend([""] * (len(ORDER_HEADER) - len(r)))
                r[8], r[9], r[11] = status, hora_listo, hora_cancelado
        for r in self.item_rows:
            if r[0] == oid:
                r[11] = status


class SheetsBackend:
    """Guarda el menú y los pedidos en un Google Sheet."""

    def __init__(self, spreadsheet):
        self.sh = spreadsheet
        self.url = getattr(spreadsheet, "url", "") or ""
        self.ws_orders, _ = self._worksheet(ORDERS_SHEET, ORDER_HEADER)
        self.ws_menu, self._menu_is_new = self._worksheet(MENU_SHEET, MENU_HEADER)
        self.ws_settings, self._settings_is_new = self._worksheet(SETTINGS_SHEET, SETTINGS_HEADER)
        self.ws_items, self._items_is_new = self._worksheet(ITEMS_SHEET, ITEMS_HEADER)
        self._menu_cats = {}
        self._ensure_summary()

    def _ensure_summary(self):
        """Crea la pestaña Resumen (primera) si no existe o está vacía. No toca una que ya tenga datos."""
        try:
            ws = with_retry(self.sh.worksheet, SUMMARY_SHEET)
        except Exception as e:  # noqa: BLE001
            if type(e).__name__ != "WorksheetNotFound":
                raise
            ws = with_retry(self.sh.add_worksheet, title=SUMMARY_SHEET, rows=200, cols=12, index=0)
        if any(clean_text(c) for c in with_retry(ws.row_values, 1)):
            return
        with_retry(ws.update, range_name="A1", values=summary_layout(), value_input_option="USER_ENTERED")
        try:  # solo presentación: si falla, el resumen igual funciona
            if getattr(self.sh, "timezone", "") != "Australia/Melbourne":
                self.sh.update_timezone("Australia/Melbourne")   # para que "Hoy" sea la fecha de Melbourne
            ws.format("A1", {"textFormat": {"bold": True, "fontSize": 16}})
            ws.format("A5:C5", {"textFormat": {"bold": True}})
            ws.format("A12:K12", {"textFormat": {"bold": True, "fontSize": 12}})
            ws.format("A13:K13", {"textFormat": {"bold": True}})
            money_fmt = {"numberFormat": {"type": "CURRENCY", "pattern": "$#,##0.00"}}
            for rng in ("B7:C7", "B9:C9", "C14:C200", "G14:G200", "K14:K200"):
                ws.format(rng, money_fmt)
        except Exception:  # noqa: BLE001
            pass

    def load_settings(self):
        if self._settings_is_new:
            self.save_settings(DEFAULT_SETTINGS)
            self._settings_is_new = False
            return dict(DEFAULT_SETTINGS)
        by_label = {v.lower(): k for k, v in SETTINGS_LABELS.items()}
        raw = {}
        for r in with_retry(self.ws_settings.get_all_values)[1:]:
            r = (list(r) + ["", ""])[:2]
            key = by_label.get(clean_text(r[0]).lower())
            if key:
                raw[key] = r[1]
        return normalize_settings(raw)

    def save_settings(self, settings):
        values = [SETTINGS_HEADER] + [[SETTINGS_LABELS[k], settings[k]] for k in DEFAULT_SETTINGS]
        with_retry(self.ws_settings.update, range_name="A1", values=values)

    def _worksheet(self, title, header):
        """Abre la pestaña; si no existe la crea con sus encabezados. Devuelve (hoja, era_nueva)."""
        try:
            ws = with_retry(self.sh.worksheet, title)
        except Exception as e:  # noqa: BLE001
            if type(e).__name__ != "WorksheetNotFound":
                raise
            ws = with_retry(self.sh.add_worksheet, title=title, rows=1000, cols=len(header))
        first_row = [clean_text(c) for c in with_retry(ws.row_values, 1)]
        is_new = not any(first_row)
        outdated = not is_new and len(first_row) < len(header) and first_row == header[:len(first_row)]
        if is_new or outdated:            # hoja nueva, o de la versión anterior sin columnas nuevas
            with_retry(ws.update, range_name="A1", values=[header])
        if is_new:
            try:  # solo presentación
                ws.freeze(rows=1)
                ws.format("1:1", {"textFormat": {"bold": True}})
            except Exception:  # noqa: BLE001
                pass
        return ws, is_new

    def load_menu(self):
        if self._menu_is_new:
            self.save_menu(SAMPLE_MENU)
            self._menu_is_new = False
            return copy.deepcopy(SAMPLE_MENU)
        rows = with_retry(self.ws_menu.get_all_values)[1:]
        records = [dict(zip(MENU_HEADER, (list(r) + [""] * 4)[:4])) for r in rows]
        menu, _errors = normalize_menu(records)
        self._menu_cats = {p["name"]: p["cat"] for p in menu}
        return menu

    def save_menu(self, menu):
        values = [MENU_HEADER] + [[p["cat"], p["name"], p["price"], ", ".join(p["ingredients"])]
                                  for p in menu]
        with_retry(self.ws_menu.update, range_name="A1", values=values)
        last = int(getattr(self.ws_menu, "row_count", 0) or 0)
        if last > len(values):
            with_retry(self.ws_menu.batch_clear, [f"A{len(values) + 1}:D{last}"])

    def load_orders(self):
        rows = with_retry(self.ws_orders.get_all_values)[1:]
        orders = [o for o in (row_to_order(r) for r in rows) if o]
        if self._items_is_new:
            # La pestaña "Productos vendidos" es nueva: se llena con los pedidos que ya había.
            menu_cats = self._menu_cats or {p["name"]: p["cat"] for p in SAMPLE_MENU}
            item_rows = [r for o in orders for r in order_item_rows(o, menu_cats)]
            if item_rows:
                self.append_items(item_rows)
            self._items_is_new = False
        return orders

    def append_order(self, row):
        with_retry(self.ws_orders.append_row, list(row), value_input_option="RAW",
                   insert_data_option="INSERT_ROWS", table_range="A1")

    def append_items(self, rows):
        with_retry(self.ws_items.append_rows, [list(r) for r in rows], value_input_option="RAW",
                   insert_data_option="INSERT_ROWS", table_range="A1")

    def set_status(self, oid, status, hora_listo, hora_cancelado):
        cell = with_retry(self.ws_orders.find, oid, in_column=1)
        if cell is None:
            return  # alguien borró la fila en el Sheet
        row = cell.row
        # (se puede repetir sin problema si un reintento lo vuelve a hacer)
        with_retry(self.ws_orders.batch_update, [
            {"range": f"I{row}:J{row}", "values": [[status, hora_listo]]},   # Estado, Hora listo
            {"range": f"L{row}", "values": [[hora_cancelado]]},              # Hora cancelado
        ])
        cells = with_retry(self.ws_items.findall, oid, in_column=1)          # Productos vendidos
        if cells:
            with_retry(self.ws_items.batch_update,
                       [{"range": f"L{c.row}", "values": [[status]]} for c in cells])


# ============================================================
# Store: los datos en memoria, compartidos por todas las tablets
# ============================================================

class Store:
    """Una sola copia en el servidor para todas las tablets.
    Lee de Google Sheets solo al arrancar; cada cambio se guarda en el Sheet en segundo plano."""

    def __init__(self, backend, demo=False):
        self.backend = backend
        self.demo = demo
        self._lock = threading.RLock()
        self._sync_lock = threading.Lock()
        self._queue = []
        self._last_flush_try = 0.0
        self.sync_error = None
        self.menu_version = 0
        self._menu = []
        self._settings = dict(DEFAULT_SETTINGS)
        self._orders = []
        self.reload()

    # ---------- lectura ----------
    def reload(self):
        menu = self.backend.load_menu()
        settings = normalize_settings(self.backend.load_settings())
        orders = recent_orders(self.backend.load_orders())
        with self._lock:
            self._menu = menu
            self._settings = settings
            self._orders = orders
            self.menu_version += 1

    @property
    def menu(self):
        with self._lock:
            return copy.deepcopy(self._menu)

    @property
    def settings(self):
        with self._lock:
            return dict(self._settings)

    def menu_cats(self):
        with self._lock:
            return {p["name"]: p["cat"] for p in self._menu}

    def save_settings(self, settings):
        settings = normalize_settings(settings)
        self.backend.save_settings(settings)   # si falla, quedan los tiempos anteriores
        with self._lock:
            self._settings = settings

    def orders_snapshot(self):
        with self._lock:
            return copy.deepcopy(self._orders)

    @property
    def queue_len(self):
        with self._lock:
            return len(self._queue)

    # ---------- cambios ----------
    def add_order(self, cliente, nota, lines):
        items = merge_lines(lines)
        if not items:
            raise ValueError("El pedido está vacío.")
        t = now()
        with self._lock:
            fecha = t.strftime("%Y-%m-%d")
            num = 1 + max((o["num"] for o in self._orders if o["fecha"] == fecha), default=0)
            order = {
                "id": uuid.uuid4().hex[:12], "num": num, "fecha": fecha,
                "hora": t.strftime("%H:%M:%S"), "created": t.timestamp(),
                "cliente": clean_text(cliente), "nota": clean_text(nota), "items": items,
                "total": round(sum(it["price"] * it["qty"] for it in items), 2),
                "status": PENDING, "hora_listo": "", "done_at": None,
                "hora_cancelado": "", "cancel_at": None,
            }
            self._orders.append(order)
            self._orders = recent_orders(self._orders)
            self._queue.append(("append", order_to_row(order)))
            self._queue.append(("items", order_item_rows(order)))
        self.flush_async()
        return copy.deepcopy(order)

    # Cambios permitidos: cocina marca Listo (o lo devuelve), caja cancela un pendiente.
    ALLOWED = {DONE: {PENDING}, PENDING: {DONE}, CANCELLED: {PENDING}}

    def set_status(self, oid, status):
        """Devuelve True si se cambió; False si el pedido ya no estaba en el estado esperado."""
        with self._lock:
            order = next((o for o in self._orders if o["id"] == oid), None)
            if order is None or order["status"] not in self.ALLOWED[status]:
                return False
            order["status"] = status
            order["done_at"], order["hora_listo"] = None, ""
            order["cancel_at"], order["hora_cancelado"] = None, ""
            if status == DONE:
                order["done_at"] = time.time()
                order["hora_listo"] = now().strftime("%H:%M:%S")
            elif status == CANCELLED:
                order["cancel_at"] = time.time()
                order["hora_cancelado"] = now().strftime("%H:%M:%S")
            self._queue.append(("status", oid, status, order["hora_listo"], order["hora_cancelado"]))
        self.flush_async()
        return True

    def save_menu(self, menu):
        self.backend.save_menu(menu)          # si falla, el menú anterior queda igual
        with self._lock:
            self._menu = copy.deepcopy(menu)
            self.menu_version += 1

    # ---------- guardado en Google Sheets ----------
    def flush_async(self):
        threading.Thread(target=self.flush, daemon=True).start()

    def maybe_flush(self, every=10):
        """Reintenta lo pendiente, como máximo cada `every` segundos."""
        if self.queue_len and not self._sync_lock.locked() and time.time() - self._last_flush_try > every:
            self.flush_async()

    def flush(self):
        """Guarda en el Sheet los cambios pendientes, en orden."""
        while True:
            if not self._sync_lock.acquire(blocking=False):
                return  # otro hilo ya está guardando
            failed = False
            try:
                self._last_flush_try = time.time()
                while True:
                    with self._lock:
                        if not self._queue:
                            self.sync_error = None
                            break
                        op = self._queue[0]
                    try:
                        if op[0] == "append":
                            self.backend.append_order(op[1])
                        elif op[0] == "items":
                            self.backend.append_items(op[1])
                        elif op[0] == "status":
                            self.backend.set_status(op[1], op[2], op[3], op[4])
                    except Exception as e:  # noqa: BLE001
                        with self._lock:
                            self.sync_error = friendly_error(e)
                        failed = True
                        break
                    with self._lock:
                        self._queue.pop(0)
            finally:
                self._sync_lock.release()
            # Si llegó un cambio justo mientras se soltaba el candado, se guarda ahora.
            if failed or not self.queue_len:
                return


# ============================================================
# INTERFAZ
# ============================================================

def secret(name, default=None):
    try:
        return st.secrets[name]
    except Exception:  # noqa: BLE001  (no hay secrets o falta la clave)
        return default


@st.cache_resource(show_spinner="Conectando con Google Sheets…")
def _build_store(sheet_ref, account_email):
    sa = secret("gcp_service_account")
    if not sheet_ref or not sa:
        return Store(MemoryBackend(SAMPLE_MENU), demo=True)
    import gspread
    gc = gspread.service_account_from_dict(dict(sa))
    if "docs.google.com" in sheet_ref:
        sh = with_retry(gc.open_by_url, sheet_ref)
    else:
        sh = with_retry(gc.open_by_key, sheet_ref)
    return Store(SheetsBackend(sh), demo=False)


def service_account_email():
    sa = secret("gcp_service_account") or {}
    try:
        return clean_text(sa.get("client_email"))
    except Exception:  # noqa: BLE001
        return ""


def get_store():
    sheet_ref = clean_text(secret("SHEET_URL") or secret("SHEET_ID"))
    return _build_store(sheet_ref, service_account_email())


CSS = """
<style>
.block-container {padding-top: 2.4rem; padding-bottom: 2rem; max-width: 100%;}
div.stButton button {width: 100%; min-height: 3rem; font-size: 1.05rem; font-weight: 600;}
/* Botones principales en gris oscuro, para no confundirlos con el rojo de "demorado" */
div.stButton button[kind="primary"], div.stButton button[data-testid="stBaseButton-primary"],
div.stFormSubmitButton button[kind="primaryFormSubmit"],
div.stFormSubmitButton button[data-testid="stBaseButton-primaryFormSubmit"] {
    background: #262730; border-color: #262730; color: #ffffff;}
div.stButton button[kind="primary"]:hover, div.stButton button[data-testid="stBaseButton-primary"]:hover {
    background: #45464f; border-color: #45464f; color: #ffffff;}
.app-title {font-size: 1.6rem; font-weight: 800; margin: 0;}
.k-head {display: flex; justify-content: space-between; align-items: center; gap: .5rem;}
.k-num {font-size: 2.1rem; font-weight: 800; line-height: 1;}
.k-name {font-size: 1.15rem; font-weight: 700; margin-top: .2rem;}
.k-meta {opacity: .65; font-size: .9rem;}
.k-time {color: #fff; border-radius: 999px; padding: .2rem .7rem; font-weight: 700;
         font-size: 1rem; white-space: nowrap;}
.k-item {font-size: 1.3rem; margin: .45rem 0 .2rem 0; line-height: 1.35;}
.k-sin {display: inline-block; background: #fde7e9; color: #b3261e; border: 1px solid #f2b8b5;
        border-radius: 6px; padding: 0 .45rem; margin: .15rem .3rem 0 0; font-size: 1rem; font-weight: 800;}
.k-inote {font-size: 1.05rem; color: #b06000; font-weight: 600;}
.k-note {background: #fff4e0; color: #5f3b00; border-left: 5px solid #e37400; border-radius: 4px;
         padding: .35rem .6rem; margin-top: .5rem; font-size: 1.1rem; font-weight: 600;}
.k-card {border: 4px solid; border-radius: 12px; padding: 0 .8rem .7rem .8rem; overflow: hidden;}
.k-band {margin: 0 -.8rem .6rem -.8rem; padding: .4rem .8rem; font-weight: 800; font-size: 1.1rem;
         letter-spacing: .02em;}
.done-row {font-size: 1.05rem; padding-top: .55rem;}
.cancel-row {color: #b3261e; text-decoration: line-through; text-decoration-thickness: 1px;}
.cancel-row .k-meta {text-decoration: none; display: inline-block;}
</style>
"""


def esc(text):
    return html.escape(str(text))


# ---------- acceso con PIN ----------

def pin_gate():
    pin = clean_text(secret("PIN"))
    if not pin:
        return
    token = hashlib.sha256(f"crustnko|{pin}".encode()).hexdigest()[:16]
    from_link = clean_text(st.query_params.get("k", ""))
    if st.session_state.get("auth_ok") or hmac.compare_digest(from_link.encode(), token.encode()):
        st.session_state.auth_ok = True
        if from_link != token:
            st.query_params["k"] = token   # así el enlace guardado en la tablet ya entra solo
        return
    st.markdown(f'<p class="app-title">🍕 {APP_NAME}</p>', unsafe_allow_html=True)
    with st.form("pin_form"):
        value = st.text_input("PIN", type="password")
        ok = st.form_submit_button("Entrar", type="primary")
    if ok:
        if hmac.compare_digest(clean_text(value).encode(), pin.encode()):
            st.session_state.auth_ok = True
            st.query_params["k"] = token
            st.rerun()
        else:
            st.error("PIN incorrecto.")
    st.stop()


# ---------- avisos ----------

def sync_banner(store):
    if store.demo:
        st.warning("MODO PRUEBA: falta configurar Google Sheets en los Secrets. "
                   "Los pedidos no se guardan y se borran si la app se reinicia.")
    n = store.queue_len
    if n:
        msg = store.sync_error or "Guardando en Google Sheets…"
        st.warning(f"{n} cambio(s) todavía sin guardar en Google Sheets. {msg}")


# ---------- Caja ----------

def cart():
    return st.session_state.setdefault("cart", [])


def _drop_line_keys(uid):
    for k in (f"rm_{uid}", f"nt_{uid}"):
        st.session_state.pop(k, None)


def add_line(product):
    cart().append({"uid": uuid.uuid4().hex[:8], "name": product["name"], "price": product["price"],
                   "cat": product["cat"], "ingredients": list(product["ingredients"]), "qty": 1})


def change_qty(uid, delta):
    for ln in cart():
        if ln["uid"] == uid:
            ln["qty"] = max(1, ln["qty"] + delta)


def remove_line(uid):
    st.session_state.cart = [ln for ln in cart() if ln["uid"] != uid]
    _drop_line_keys(uid)


def clear_cart():
    for ln in cart():
        _drop_line_keys(ln["uid"])
    st.session_state.cart = []
    st.session_state.cliente = ""
    st.session_state.nota = ""


def send_order():
    lines = []
    for ln in cart():
        removed = st.session_state.get(f"rm_{ln['uid']}") or []
        lines.append({"name": ln["name"], "price": ln["price"], "qty": ln["qty"], "cat": ln.get("cat", ""),
                      "without": [i for i in ln["ingredients"] if i in removed],
                      "note": st.session_state.get(f"nt_{ln['uid']}", "")})
    if not lines:
        return
    try:
        order = get_store().add_order(st.session_state.get("cliente", ""),
                                      st.session_state.get("nota", ""), lines)
    except Exception as e:  # noqa: BLE001
        st.session_state.flash = ("error", f"No se pudo enviar el pedido: {e}")
        return
    clear_cart()
    st.session_state.flash = ("ok", f"Pedido #{order['num']} enviado a cocina")


def ask_cancel(oid):
    st.session_state.confirm_cancel = oid


def keep_order():
    st.session_state.confirm_cancel = None


def cancel_order(oid, num):
    st.session_state.confirm_cancel = None
    if get_store().set_status(oid, CANCELLED):
        st.session_state.caja_msg = ("ok", f"Pedido #{num} cancelado. Ya no aparece en cocina.")
    else:
        st.session_state.caja_msg = ("warn", f"El pedido #{num} ya estaba listo o cancelado; no se cambió.")


def prio_md(pr):
    lv = LEVELS[pr["level"]]
    return f"{lv['emoji']} :{lv['md']}[**{lv['label']}** · ⏱ {pr['elapsed']} min · {priority_text(pr)}]"


@st.fragment(run_every=5)
def caja_status():
    """Pedidos que están en cocina, con opción de cancelarlos (se actualiza solo)."""
    store = get_store()
    store.maybe_flush()

    msg = st.session_state.pop("caja_msg", None)
    if msg:
        if msg[0] == "ok":
            st.toast(msg[1], icon="❌")
        else:
            st.warning(msg[1])

    settings, menu_cats = store.settings, store.menu_cats()
    pending = [(o, priority(o, settings, menu_cats))
               for o in store.orders_snapshot() if o["status"] == PENDING]
    pending.sort(key=lambda x: priority_key(*x))
    c1, c2 = st.columns([3, 2], vertical_alignment="center")
    c1.markdown(f"**🔥 En cocina: {len(pending)} pedido(s)**")
    with c2:
        show = st.toggle("Ver y cancelar pedidos", value=True, key="show_queue")
    sync_banner(store)
    if not show or not pending:
        return

    confirm = st.session_state.get("confirm_cancel")
    per_row = 4
    for start in range(0, len(pending), per_row):
        cols = st.columns(per_row)
        for col, (o, pr) in zip(cols, pending[start:start + per_row]):
            with col:
                with st.container(border=True):
                    who = f" · {o['cliente']}" if o["cliente"] else ""
                    st.markdown(f"**#{o['num']}**{who}  \n{prio_md(pr)}")
                    st.caption(", ".join(item_text(it) for it in o["items"]))
                    if confirm == o["id"]:
                        st.markdown(f"**¿Cancelar el pedido #{o['num']}?**")
                        b1, b2 = st.columns(2)
                        b1.button("Sí, cancelar", key=f"yes_{o['id']}", type="primary",
                                  on_click=cancel_order, args=(o["id"], o["num"]))
                        b2.button("No", key=f"no_{o['id']}", on_click=keep_order)
                    else:
                        st.button("❌ Cancelar", key=f"cancel_{o['id']}", on_click=ask_cancel,
                                  args=(o["id"],))


def view_caja(store):
    menu = store.menu
    caja_status()
    left, right = st.columns([3, 2], gap="large")

    with left:
        cats = list(dict.fromkeys(p["cat"] for p in menu))
        chosen = st.pills("Categoría", cats, key="cat_filter", label_visibility="collapsed")
        if not menu:
            st.info("El menú está vacío. Agrega productos en la pestaña Menú.")
        for cat in cats:
            if chosen and cat != chosen:
                continue
            st.markdown(f"#### {esc(cat)}")
            items = [(i, p) for i, p in enumerate(menu) if p["cat"] == cat]
            for start in range(0, len(items), 3):
                cols = st.columns(3)
                for col, (i, p) in zip(cols, items[start:start + 3]):
                    col.button(f"{p['name']} · {money(p['price'])}", key=f"prod_{i}",
                               on_click=add_line, args=(p,))

    with right:
        st.markdown("### 🧾 Pedido")
        lines = cart()
        if not lines:
            st.caption("Toca un producto para agregarlo.")
        for ln in lines:
            uid = ln["uid"]
            with st.container(border=True):
                c1, c2, c3, c4 = st.columns([4, 1, 1, 1], vertical_alignment="center")
                c1.markdown(f"**{ln['qty']}× {ln['name']}**  \n{money(ln['price'] * ln['qty'])}")
                c2.button("−", key=f"dec_{uid}", on_click=change_qty, args=(uid, -1))
                c3.button("+", key=f"inc_{uid}", on_click=change_qty, args=(uid, 1))
                c4.button("🗑", key=f"del_{uid}", on_click=remove_line, args=(uid,))
                if ln["ingredients"]:
                    st.pills("Toca para quitar (SIN):", ln["ingredients"], selection_mode="multi",
                             key=f"rm_{uid}")
                st.text_input("Nota", key=f"nt_{uid}", placeholder="Nota para este producto (opcional)",
                              label_visibility="collapsed")

        st.text_input("Cliente o mesa", key="cliente", placeholder="Nombre del cliente o número de mesa")
        st.text_area("Nota para cocina", key="nota", height=80, placeholder="Opcional")
        total = sum(ln["price"] * ln["qty"] for ln in lines)
        st.markdown(f"## Total: {money(total)}")
        st.button("📤 Enviar a cocina", type="primary", disabled=not lines, on_click=send_order)
        st.button("Vaciar pedido", disabled=not lines, on_click=clear_cart)


# ---------- Cocina ----------

def mark(oid, status):
    get_store().set_status(oid, status)


def card_html(o, pr):
    lv = LEVELS[pr["level"]]
    today = now().strftime("%Y-%m-%d")
    when = o["hora"][:5] if o["fecha"] == today else f"{o['fecha'][5:]} {o['hora'][:5]}"
    items = ""
    for it in o["items"]:
        sin = "".join(f'<span class="k-sin">SIN {esc(w)}</span>' for w in it.get("without", []))
        inote = f'<div class="k-inote">✎ {esc(it["note"])}</div>' if it.get("note") else ""
        extra = f"<br>{sin}" if sin else ""
        items += f'<div class="k-item"><b>{it["qty"]}×</b> {esc(it["name"])}{extra}{inote}</div>'
    name = f'<div class="k-name">{esc(o["cliente"])}</div>' if o["cliente"] else ""
    note = f'<div class="k-note">📝 {esc(o["nota"])}</div>' if o["nota"] else ""
    pizzas = f' · {pr["pizzas"]} pizza(s)' if pr["pizzas"] else ""
    return (f'<div class="k-card" style="border-color:{lv["color"]}">'
            f'<div class="k-band" style="background:{lv["color"]};color:{lv["text"]}">'
            f'{lv["emoji"]} {lv["label"]} · {esc(priority_text(pr))}</div>'
            f'<div class="k-head"><div><div class="k-num">#{o["num"]}</div>{name}'
            f'<div class="k-meta">Entró {esc(when)} · objetivo {pr["target"]} min{pizzas}</div></div>'
            f'<span class="k-time" style="background:{lv["color"]};color:{lv["text"]}">⏱ {pr["elapsed"]} min</span>'
            f'</div>{items}{note}</div>')


@st.fragment(run_every=KITCHEN_REFRESH_SECONDS)
def kitchen_live():
    store = get_store()
    store.maybe_flush()
    orders = store.orders_snapshot()
    settings, menu_cats = store.settings, store.menu_cats()
    prios = {o["id"]: priority(o, settings, menu_cats) for o in orders if o["status"] == PENDING}
    pending = sorted((o for o in orders if o["status"] == PENDING), key=lambda o: priority_key(o, prios[o["id"]]))

    # Aviso cuando llega un pedido nuevo
    seen = st.session_state.get("seen_ids")
    ids = {o["id"] for o in orders}
    if seen is not None:
        for o in pending:
            if o["id"] not in seen:
                try:
                    st.toast(f"Nuevo pedido #{o['num']}", icon="🍕")
                except Exception:  # noqa: BLE001
                    st.info(f"🍕 Nuevo pedido #{o['num']}")
        ids |= seen
    st.session_state.seen_ids = ids

    # Aviso cuando la caja cancela un pedido que estaba en preparación
    by_id = {o["id"]: o for o in orders}
    for oid in st.session_state.get("k_pending", set()):
        o = by_id.get(oid)
        if o and o["status"] == CANCELLED:
            try:
                st.toast(f"Pedido #{o['num']} CANCELADO: no prepararlo", icon="❌")
            except Exception:  # noqa: BLE001
                st.error(f"❌ Pedido #{o['num']} CANCELADO: no prepararlo")
    st.session_state.k_pending = {o["id"] for o in pending}

    sync_banner(store)
    counts = {lv: sum(1 for pr in prios.values() if pr["level"] == lv) for lv in LEVELS}
    st.markdown(f"### 🔥 En preparación ({len(pending)})")
    st.markdown(f"🔴 **{counts['red']}** demorado(s) · 🟡 **{counts['yellow']}** en espera · "
                f"🟢 **{counts['green']}** en tiempo")
    if not pending:
        st.info("No hay pedidos pendientes.")
    for start in range(0, len(pending), KITCHEN_COLUMNS):
        cols = st.columns(KITCHEN_COLUMNS)
        for col, o in zip(cols, pending[start:start + KITCHEN_COLUMNS]):
            with col:
                st.markdown(card_html(o, prios[o["id"]]), unsafe_allow_html=True)
                st.button("✅ Listo", key=f"done_{o['id']}", type="primary",
                          on_click=mark, args=(o["id"], DONE))

    today = now().strftime("%Y-%m-%d")
    done = sorted((o for o in orders if o["status"] == DONE and o["fecha"] == today),
                  key=lambda o: o["done_at"] or 0, reverse=True)[:6]
    if done:
        st.markdown("#### ✔️ Listos recientes")
        for o in done:
            c1, c2 = st.columns([4, 1], vertical_alignment="center")
            who = f" · {o['cliente']}" if o["cliente"] else ""
            c1.markdown(f'<div class="done-row"><b>#{o["num"]}</b>{esc(who)} — '
                        f'{esc(", ".join(item_text(it) for it in o["items"]))}</div>',
                        unsafe_allow_html=True)
            c2.button("↩ Volver a cocina", key=f"undo_{o['id']}", on_click=mark, args=(o["id"], PENDING))

    cancelled = sorted((o for o in orders if o["status"] == CANCELLED and o["fecha"] == today),
                       key=lambda o: o["cancel_at"] or 0, reverse=True)[:4]
    if cancelled:
        st.markdown("#### ❌ Cancelados por caja")
        for o in cancelled:
            who = f" · {o['cliente']}" if o["cliente"] else ""
            st.markdown(f'<div class="done-row cancel-row"><b>#{o["num"]}</b>{esc(who)} — '
                        f'{esc(", ".join(item_text(it) for it in o["items"]))} '
                        f'<span class="k-meta">(cancelado {esc(o["hora_cancelado"][:5])})</span></div>',
                        unsafe_allow_html=True)


def view_cocina(store):
    kitchen_live()


# ---------- Menú ----------

def view_menu(store):
    import pandas as pd

    st.markdown("### 📋 Menú")
    st.caption("Edita directamente en la tabla. Para agregar un producto usa la fila vacía de abajo; "
               "para borrar, selecciona la fila y toca el ícono de basura. "
               "Los ingredientes van separados por coma. Al terminar toca **Guardar menú**.")
    df = pd.DataFrame(
        [{"Categoría": p["cat"], "Nombre": p["name"], "Precio": p["price"],
          "Ingredientes": ", ".join(p["ingredients"])} for p in store.menu],
        columns=MENU_HEADER,
    )
    edited = st.data_editor(
        df, num_rows="dynamic", hide_index=True, key=f"menu_editor_{store.menu_version}",
        column_config={
            "Categoría": st.column_config.TextColumn("Categoría", help="Pizzas, Entradas, Bebidas…"),
            "Nombre": st.column_config.TextColumn("Nombre", required=True),
            "Precio": st.column_config.NumberColumn("Precio", min_value=0.0, step=0.5, format="$%.2f"),
            "Ingredientes": st.column_config.TextColumn("Ingredientes", help="Separados por coma"),
        },
    )
    c1, c2, _ = st.columns([1, 1, 2])
    if c1.button("💾 Guardar menú", type="primary"):
        menu, errors = normalize_menu(edited.to_dict("records"))
        if errors:
            st.error("Revisa esto antes de guardar:\n\n- " + "\n- ".join(errors))
        else:
            saved = False
            try:
                store.save_menu(menu)
                saved = True
            except Exception as e:  # noqa: BLE001
                st.error(f"No se pudo guardar el menú: {friendly_error(e)}")
            if saved:
                st.session_state.flash = ("ok", f"Menú guardado ({len(menu)} productos).")
                st.rerun()
    if c2.button("🔄 Recargar del Sheet"):
        if store.queue_len:
            st.warning("Hay pedidos esperando guardarse en Google Sheets. Intenta en un momento.")
        else:
            reloaded = False
            try:
                store.reload()
                reloaded = True
            except Exception as e:  # noqa: BLE001
                st.error(f"No se pudo recargar: {friendly_error(e)}")
            if reloaded:
                st.session_state.flash = ("ok", "Datos recargados desde Google Sheets.")
                st.rerun()
    if store.backend.url:
        st.link_button("Abrir el Google Sheet", store.backend.url)

    st.divider()
    view_settings(store)


def view_settings(store):
    s = store.settings
    st.markdown("### ⏱ Tiempos y colores de prioridad")
    st.caption("La cocina ordena los pedidos por urgencia: primero los que están más cerca de pasarse "
               "de su tiempo. Se cuentan como pizzas los productos cuya categoría dice «Pizza».")
    with st.form("settings_form"):
        c1, c2, c3 = st.columns(3)
        base = c1.number_input(SETTINGS_LABELS["base"], min_value=1, max_value=120, value=s["base"], step=1)
        extra = c2.number_input(SETTINGS_LABELS["extra"], min_value=0, max_value=60, value=s["extra"], step=1)
        margin = c3.number_input(SETTINGS_LABELS["margin"], min_value=1, max_value=120, value=s["margin"],
                                 step=1)
        submitted = st.form_submit_button("💾 Guardar tiempos", type="primary")
    st.markdown(f"- **1 pizza:** {settings_ranges(s, 1)}\n"
                f"- **2 pizzas:** {settings_ranges(s, 2)}\n"
                f"- **3 pizzas:** {settings_ranges(s, 3)}")
    if submitted:
        saved = False
        try:
            store.save_settings({"base": base, "extra": extra, "margin": margin})
            saved = True
        except Exception as e:  # noqa: BLE001
            st.error(f"No se pudieron guardar los tiempos: {friendly_error(e)}")
        if saved:
            st.session_state.flash = ("ok", "Tiempos guardados. Las tablets los usan de inmediato.")
            st.rerun()


# ---------- navegación ----------

VIEWS = {"caja": "🧾 Caja", "cocina": "👨‍🍳 Cocina", "menu": "📋 Menú"}


def on_nav():
    value = st.session_state.get("nav")
    if value is None:                     # se tocó la opción ya elegida: no cambiar
        st.session_state.nav = st.session_state.get("vista", "caja")
    else:
        st.session_state.vista = value
        st.query_params["vista"] = value


def main():
    st.set_page_config(page_title=APP_NAME, page_icon="🍕", layout="wide",
                       initial_sidebar_state="collapsed")
    st.markdown(CSS, unsafe_allow_html=True)
    pin_gate()

    try:
        store = get_store()
    except Exception as e:  # noqa: BLE001
        st.markdown(f'<p class="app-title">🍕 {APP_NAME}</p>', unsafe_allow_html=True)
        st.error(f"No se pudo conectar con Google Sheets. {friendly_error(e)}")
        email = service_account_email()
        if email and (_status_code(e) in (403, 404) or type(e).__name__ == "SpreadsheetNotFound"):
            st.markdown("Comparte el Sheet como **Editor** con este correo (tócalo para copiarlo):")
            st.code(email, language=None)
        st.button("Reintentar")
        st.stop()

    if "vista" not in st.session_state:
        v = clean_text(st.query_params.get("vista", "caja"))
        st.session_state.vista = v if v in VIEWS else "caja"
    if "nav" not in st.session_state:
        st.session_state.nav = st.session_state.vista

    t1, t2 = st.columns([2, 3], vertical_alignment="center")
    t1.markdown(f'<p class="app-title">🍕 {APP_NAME}</p>', unsafe_allow_html=True)
    with t2:
        st.segmented_control("Vista", list(VIEWS), format_func=VIEWS.get, key="nav",
                             on_change=on_nav, label_visibility="collapsed")

    flash = st.session_state.pop("flash", None)
    if flash:
        kind, msg = flash
        if kind == "ok":
            st.toast(msg, icon="✅")
        else:
            st.error(msg)

    vista = st.session_state.vista
    if vista == "cocina":
        view_cocina(store)
    elif vista == "menu":
        sync_banner(store)
        view_menu(store)
    else:
        view_caja(store)


main()
