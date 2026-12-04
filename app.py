"""
Crust n KO · Orders
App de pedidos para la pizzería, en Streamlit (todo lo que se ve está en inglés).

  - Register:        se arma el pedido, se cobra y, cuando el cliente paga, pasa a cocina.
                     Arriba se ven los pedidos que están en cocina y se pueden cancelar.
  - Customer screen: el cliente ve en vivo su pedido, el total a pagar y su número.
                     No tiene botones; solo un candado con PIN para el personal.
  - Kitchen:         los pedidos llegan solos (cada 3 segundos), por prioridad y con colores;
                     se marcan Ready, y los cancelados desaparecen con un aviso. También con candado.
  - Menu:            productos, precios y tiempos de prioridad.

Todo se guarda solo en un Google Sheet; la app crea las pestañas la primera vez:
  Summary     ventas de hoy y del historial, pizzas vendidas, productos y ventas por día (fórmulas)
  Orders      una fila por pedido
  Items Sold  una fila por producto de cada pedido
  Menu / Settings  productos y precios / tiempos de prioridad
Si el Sheet tiene las pestañas de la versión en español, las renombra y traduce sola.

Secrets (Settings → Secrets en share.streamlit.io):
  PIN = "1234"
  SHEET_URL = "https://docs.google.com/spreadsheets/d/.../edit"
  [gcp_service_account]   # el mismo bloque de la app aarons-pricing
"""

import base64
import copy
import hashlib
import hmac
import html
import json
import math
import re
import threading
import textwrap
import time
import unicodedata
import uuid
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

import streamlit as st

# ============================================================
# Configuración
# ============================================================

TZ = ZoneInfo("Australia/Melbourne")
# Cambia en cada versión: así, al subir un app.py nuevo, la app vuelve a leer el Sheet con el código nuevo
APP_VERSION = "2026-12-05-v1"
APP_NAME = "Crust n KO · Orders"

ORDERS_SHEET = "Orders"
MENU_SHEET = "Menu"
ORDER_HEADER = ["ID", "Number", "Date", "Time", "Customer", "Note", "Details",
                "Total", "Status", "Ready at", "Items", "Cancelled at", "Payment", "Cash received", "Change",
                "Handed over at"]
MENU_HEADER = ["Category", "Name", "Price", "Ingredients"]
SETTINGS_SHEET = "Settings"
SETTINGS_HEADER = ["Setting", "Value"]
ITEMS_SHEET = "Items Sold"
ITEMS_HEADER = ["Order ID", "Number", "Date", "Time", "Product", "Category", "Qty", "Price",
                "Subtotal", "Removed", "Note", "Status"]
SUMMARY_SHEET = "Summary"
SUMMARY_TITLE = "📊 Sales summary"

# Tiempos para las prioridades (se cambian en la pestaña Menu y se guardan en el Sheet)
DEFAULT_SETTINGS = {"base": 7, "extra": 2, "margin": 5, "printer": 0}
SETTINGS_LABELS = {
    "base": "Prep minutes (1-pizza order)",
    "extra": "Extra minutes per additional pizza",
    "margin": "Minutes in yellow before turning red",
    "printer": "Kitchen printer (1 = on, 0 = off)",
}
LEVELS = {
    "green": {"label": "ON TIME", "emoji": "🟢", "color": "#1e8e3e", "text": "#ffffff", "md": "green"},
    "yellow": {"label": "WAITING", "emoji": "🟡", "color": "#f9ab00", "text": "#3b2a00", "md": "orange"},
    "red": {"label": "DELAYED", "emoji": "🔴", "color": "#d93025", "text": "#ffffff", "md": "red"},
}

PENDING = "Pending"
DONE = "Ready"            # la cocina lo terminó: espera que se lo entreguen al cliente
DELIVERED = "Handed over"  # ya se le entregó al cliente
CANCELLED = "Cancelled"
PAY_CARD = "Card"
PAY_CASH = "Cash"

KEEP_DONE_IN_MEMORY = 300      # pedidos terminados que se guardan en memoria
KITCHEN_REFRESH_SECONDS = 3    # cada cuánto se actualiza la pantalla de cocina
KITCHEN_COLUMNS = 3
CUSTOMER_REFRESH_SECONDS = 1   # la pantalla del cliente sigue a la caja casi al instante
THANKS_SECONDS = 20            # cuánto se ve "Thank you, your order number is #N"
PAY_MESSAGE = "Tap your card on the terminal or pay cash at the counter"
BRAND = "Crust n KO"
TAGLINE = "Not Just Pizza. A Moment."
KOSHER_TEXT = "Our pizza is all under<br>Kosher Australia"   # como en el cartel del menú
FIXED_VIEWS = {"kitchen", "customer", "pickup"}   # pantallas fijas: sin menú arriba, se salen con PIN

# Entrega: la persona que llama al cliente por su nombre y le da el pedido
PICKUP_REFRESH_SECONDS = 3
PICKUP_COLUMNS = 3
PICKUP_YELLOW_MIN = 3      # minutos esperando en la ventanilla antes de pasar a amarillo
PICKUP_RED_MIN = 6         # ... y a rojo (hay que volver a llamarlo)
PICKUP_KEEP_HOURS = 12     # un pedido listo hace más de esto ya no se muestra para entregar
PICKUP_LEVELS = {
    "green": {"label": "JUST READY", "emoji": "🟢", "color": "#1e8e3e", "text": "#ffffff"},
    "yellow": {"label": "WAITING", "emoji": "🟡", "color": "#f9ab00", "text": "#3b2a00"},
    "red": {"label": "CALL AGAIN", "emoji": "🔴", "color": "#d93025", "text": "#ffffff"},
}

def _pizza(cat, name, ingredients, small=20.0, large=25.0):
    return [{"cat": cat, "name": f"{name} (Small)", "price": small, "ingredients": ingredients},
            {"cat": cat, "name": f"{name} (Large)", "price": large, "ingredients": ingredients}]


# Menú de Crust n KO (el del cartel). Se edita en la pestaña Menu de la app o en el Sheet.
CLASSIC = "Classic Dairy Pizzas"
GOURMET = "Gourmet Dairy Pizzas"
SIDES = "Woodfire Sides"
SAMPLE_MENU = (
    _pizza(CLASSIC, "Margarita Pizza", ["Tomato sauce", "Mozzarella", "Fresh basil"])
    + _pizza(CLASSIC, "Veggie Supreme", ["Mozzarella", "Capsicum", "Onion", "Olives", "Mushrooms"])
    + _pizza(CLASSIC, "Mushroom Melt", ["Mushrooms", "Mozzarella", "Garlic oil"])
    + _pizza(CLASSIC, "Garlic & Herb", ["Garlic base", "Mozzarella", "Herbs"])
    + _pizza(GOURMET, "Truffle Mushroom", ["Mushrooms", "Truffle oil", "Mozzarella"])
    + _pizza(GOURMET, "Mediterranean", ["Olives", "Sun-dried tomato", "Feta"])
    + _pizza(GOURMET, "Pesto Passion", ["Pesto base", "Mozzarella", "Cherry tomatoes"])
    + _pizza(SIDES, "Cheesy Garlic Pizza", ["Garlic", "Mozzarella"])
    + [
        {"cat": SIDES, "name": "Garlic Bread", "price": 7.0, "ingredients": ["Garlic", "Butter", "Parsley"]},
        {"cat": "Extras", "name": "Extra Topping", "price": 2.0, "ingredients": []},
        {"cat": "Extras", "name": "Garlic Dip", "price": 2.0, "ingredients": []},
        {"cat": "Extras", "name": "BBQ Dip", "price": 2.0, "ingredients": []},
        {"cat": "Extras", "name": "Chilli Dip", "price": 2.0, "ingredients": []},
        {"cat": "Drinks", "name": "Coca-Cola", "price": 4.0, "ingredients": []},
        {"cat": "Drinks", "name": "Fanta", "price": 4.0, "ingredients": []},
        {"cat": "Drinks", "name": "Pepsi", "price": 4.0, "ingredients": []},
        {"cat": "Drinks", "name": "Water", "price": 4.0, "ingredients": []},
        {"cat": "Drinks", "name": "Soda Water", "price": 4.0, "ingredients": []},
    ]
)

# Menús de ejemplo de versiones anteriores: si el Sheet todavía tiene uno de estos sin cambios,
# se reemplaza solo por el menú de Crust n KO.
OLD_DEMO_MENU = [
    ("Pizzas", "Margherita", 18.0), ("Pizzas", "Pepperoni", 21.0), ("Pizzas", "Hawaiian", 21.0),
    ("Pizzas", "Four Cheese", 23.0), ("Pizzas", "Vegetarian", 22.0), ("Pizzas", "Supreme", 25.0),
    ("Sides", "Garlic Bread", 7.0), ("Sides", "Wings (6)", 12.0), ("Drinks", "Soft Drink Can", 3.5),
    ("Drinks", "Water", 3.0),
]

# Nombres de los menús de ejemplo viejos (español e inglés). Si el menú del Sheet es casi todo de estos,
# se cambia solo por el de Crust n KO, aunque los precios o categorías se hayan leído distinto.
DEMO_NAMES = {
    "margarita", "pepperoni", "hawaiana", "cuatro quesos", "vegetariana", "suprema", "pan de ajo",
    "alitas (6)", "gaseosa lata", "agua", "margherita", "hawaiian", "four cheese", "vegetarian", "supreme",
    "garlic bread", "wings (6)", "soft drink can", "water",
}


def looks_like_demo_menu(menu):
    names = [clean_text(p["name"]).lower() for p in menu]
    if not names:
        return False
    official = {p["name"].lower() for p in SAMPLE_MENU} - DEMO_NAMES
    if any(n in official for n in names):
        return False                     # ya tiene productos de Crust n KO: es un menú real
    hits = sum(1 for n in names if n in DEMO_NAMES)
    return hits >= max(3, 0.6 * len(names))


# Tamaños: "Margarita Pizza (Small)" y "Margarita Pizza (Large)" salen en una sola fila en la caja
SIZE_RE = re.compile(r"^(.*\S)\s*\((Small|Medium|Large|Regular|Family)\)$", re.I)


def split_size(name):
    m = SIZE_RE.match(name)
    return (m.group(1), m.group(2).title()) if m else (name, None)


# ---- Versión anterior en español: se reconoce y se pasa a inglés sola ----
LEGACY_TABS = {"Orders": "Pedidos", "Menu": "Menú", "Settings": "Ajustes", "Items Sold": "Productos vendidos"}
LEGACY_STATUS = {"pendiente": PENDING, "listo": DONE, "cancelado": CANCELLED, "entregado": DELIVERED}
LEGACY_PAYMENT = {"tarjeta": PAY_CARD, "efectivo": PAY_CASH}
LEGACY_SETTINGS_LABELS = {
    "minutos de preparación (pedido de 1 pizza)": "base",
    "minutos extra por cada pizza adicional": "extra",
    "minutos en amarillo antes de pasar a rojo": "margin",
}
LEGACY_VIEWS = {"caja": "register", "cocina": "kitchen", "cliente": "customer", "menu": "menu",
                "entrega": "pickup"}
LEGACY_SAMPLE_MENU = [
    ("Pizzas", "Margarita", 18.0), ("Pizzas", "Pepperoni", 21.0), ("Pizzas", "Hawaiana", 21.0),
    ("Pizzas", "Cuatro quesos", 23.0), ("Pizzas", "Vegetariana", 22.0), ("Pizzas", "Suprema", 25.0),
    ("Entradas", "Pan de ajo", 7.0), ("Entradas", "Alitas (6)", 12.0), ("Bebidas", "Gaseosa lata", 3.5),
    ("Bebidas", "Agua", 3.0),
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
        name = clean_text(r.get("Name", r.get("name")))
        cat = clean_text(r.get("Category", r.get("cat"))) or "Other"
        price_raw = r.get("Price", r.get("price"))
        ingredients = clean_ingredients(r.get("Ingredients", r.get("ingredients")))
        if not name:
            if clean_text(price_raw) or ingredients:
                errors.append(f"Row {i}: the product name is missing.")
            continue
        price = to_float(price_raw)
        if price is None or price < 0:
            errors.append(f"{name}: the price isn't valid.")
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
        extras.append("NO " + ", ".join(it["without"]))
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
        json.dumps(o["items"], ensure_ascii=False), o.get("hora_cancelado", ""), o.get("pago", ""),
        "" if o.get("cash") is None else o["cash"], "" if o.get("change") is None else o["change"],
        o.get("hora_entregado", ""),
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


# ---------- Ticket para la impresora de cocina ----------
# La impresora (Sunmi NT311 u otra térmica de 80 mm con ESC/POS) va por Bluetooth a la tablet de la caja.
# La app arma el ticket y lo pasa a la app gratis RawBT (Google Play), que lo imprime y lo corta.
PRINT_WIDTH = 48                       # letras por línea en papel de 80 mm
RAWBT_PACKAGE = "ru.a402d.rawbtprinter"


def ticket_ascii(text):
    """La impresora no tiene tildes ni símbolos raros: se pasan a letras simples."""
    t = str(text or "").replace("×", "x").replace("–", "-").replace("—", "-").replace("’", "'")
    t = unicodedata.normalize("NFKD", t)
    return t.encode("ascii", "ignore").decode("ascii")


def ticket_time(hora):
    try:
        return datetime.strptime(str(hora)[:5], "%H:%M").strftime("%I:%M %p").lstrip("0")
    except ValueError:
        return str(hora or "")


def kitchen_ticket_lines(o):
    """El ticket como texto: (texto, estilo). Estilos: big, tall, bold, center, normal."""
    out = [(BRAND.upper(), "center"), (f"ORDER #{o['num']}", "big"),
           (ticket_time(o.get("hora")), "center")]
    if o.get("cliente"):
        out.append((f"Customer: {o['cliente']}", "tall"))
    out.append(("-" * PRINT_WIDTH, "normal"))
    for it in o["items"]:
        out.append((f"{it['qty']}x {it['name']}", "tall"))
        if it.get("without"):
            out.append(("   NO " + ", ".join(it["without"]), "tall"))
        if it.get("note"):
            out.append((f"   * {it['note']}", "bold"))
    out.append(("-" * PRINT_WIDTH, "normal"))
    if o.get("nota"):
        out.append((f"NOTE: {o['nota']}", "tall"))
    paid = f"Paid ({o['pago'].lower()})" if o.get("pago") else "Paid"
    out.append((f"{paid} - {money(o['total'])}", "normal"))
    return out


def kitchen_ticket_bytes(o):
    """Ticket en comandos ESC/POS: letra grande para el número y los productos, y corte al final."""
    esc, gs = b"\x1b", b"\x1d"
    data = bytearray(esc + b"@")                      # reiniciar la impresora
    for text, style in kitchen_ticket_lines(o):
        big = style == "big"
        width = PRINT_WIDTH // 2 if big else PRINT_WIDTH
        data += esc + b"a" + (b"\x01" if style in ("big", "center") else b"\x00")       # centrado o no
        data += gs + b"!" + {"big": b"\x11", "tall": b"\x01"}.get(style, b"\x00")     # tamaño
        data += esc + b"E" + (b"\x01" if style in ("big", "tall", "bold") else b"\x00")  # negrita
        for part in textwrap.wrap(ticket_ascii(text), width) or [""]:
            data += part.encode("ascii") + b"\n"
    data += gs + b"!\x00" + esc + b"E\x00" + esc + b"a\x00"
    data += esc + b"d\x04"                            # unas líneas en blanco para que salga entero
    data += gs + b"V\x42\x00"                          # cortar el papel
    return bytes(data)


def print_url(o):
    """Link que abre RawBT en la tablet con el ticket listo para imprimir."""
    b64 = base64.b64encode(kitchen_ticket_bytes(o)).decode("ascii")
    return f"intent:base64,{b64}#Intent;scheme=rawbt;package={RAWBT_PACKAGE};end;"


def summary_layout(sep=","):
    """Pestaña "Summary": fórmulas de Google Sheets que se recalculan solas con cada pedido.
    sep = separador de las fórmulas: "," (Australia, EE. UU.) o ";" (regiones que usan coma decimal)."""
    S = sep
    pv = "'Items Sold'!"
    od = "Orders!"
    nc = '"<>Cancelled"'

    def query(rng, q, empty):
        return f'=IFERROR(QUERY({rng}{S}"{q}"{S}0){S}"{empty}")'

    q_today = query(pv + "$A$2:$L",
                    "select E, sum(G), sum(I) where L <> 'Cancelled' and C = '\"&$B$3&\"' "
                    "group by E order by sum(G) desc label E 'Product', sum(G) 'Qty', sum(I) 'Sales'",
                    "No sales yet today")
    q_all = query(pv + "$A$2:$L",
                  "select E, sum(G), sum(I) where L <> 'Cancelled' and E is not null "
                  "group by E order by sum(G) desc label E 'Product', sum(G) 'Qty', sum(I) 'Sales'",
                  "No sales yet")
    q_days = query(od + "$A$2:$L",
                   "select C, count(A), sum(H) where I <> 'Cancelled' and C is not null "
                   "group by C order by C desc limit 60 label C 'Date', count(A) 'Orders', sum(H) 'Sales'",
                   "No sales yet")
    return [
        [SUMMARY_TITLE],
        ["Updates automatically with every order and leaves out cancelled orders. "
         "If you delete this tab, the app creates it again."],
        ["Today is", f'=TEXT(TODAY(){S}"yyyy-mm-dd")'],
        [],
        ["", "Today", "All time"],
        ["Orders",
         f'=COUNTIFS({od}$C$2:$C{S}$B$3{S}{od}$I$2:$I{S}{nc})',
         f'=COUNTIFS({od}$A$2:$A{S}"?*"{S}{od}$I$2:$I{S}{nc})'],
        ["Sales",
         f'=SUMIFS({od}$H$2:$H{S}{od}$C$2:$C{S}$B$3{S}{od}$I$2:$I{S}{nc})',
         f'=SUMIFS({od}$H$2:$H{S}{od}$A$2:$A{S}"?*"{S}{od}$I$2:$I{S}{nc})'],
        ["Pizzas sold",
         f'=SUMIFS({pv}$G$2:$G{S}{pv}$C$2:$C{S}$B$3{S}{pv}$F$2:$F{S}"*pizza*"{S}{pv}$L$2:$L{S}{nc})',
         f'=SUMIFS({pv}$G$2:$G{S}{pv}$F$2:$F{S}"*pizza*"{S}{pv}$L$2:$L{S}{nc})'],
        ["Average order", f"=IF(B6=0{S}0{S}B7/B6)", f"=IF(C6=0{S}0{S}C7/C6)"],
        ["Cancelled orders",
         f'=COUNTIFS({od}$C$2:$C{S}$B$3{S}{od}$I$2:$I{S}"Cancelled")',
         f'=COUNTIF({od}$I$2:$I{S}"Cancelled")'],
        [],
        ["Items sold today", "", "", "", "Items sold (all time)", "", "", "", "Sales by day"],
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
     hora_cancelado, pago, cash, change, hora_entregado) = r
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
    status = {DONE.lower(): DONE, CANCELLED.lower(): CANCELLED, DELIVERED.lower(): DELIVERED,
              **LEGACY_STATUS}.get(estado.lower(), PENDING)
    finished = status in (DONE, DELIVERED)
    pago = LEGACY_PAYMENT.get(pago.lower(), pago)

    def closed_at(hora_fin):
        ts = _parse_ts(fecha, hora_fin) or created
        return ts + 86400 if ts < created else ts   # se cerró después de medianoche

    return {"id": oid, "num": int(to_float(num, 0)), "fecha": fecha, "hora": hora,
            "created": created, "cliente": cliente, "nota": nota, "items": items,
            "total": to_float(total, 0.0), "status": status,
            "hora_listo": hora_listo if finished else "",
            "done_at": closed_at(hora_listo) if finished else None,
            "hora_entregado": hora_entregado if status == DELIVERED else "",
            "delivered_at": closed_at(hora_entregado) if status == DELIVERED else None,
            "pago": pago, "cash": to_float(cash), "change": to_float(change),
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
    out["printer"] = 1 if out["printer"] else 0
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
        return f"{max(1, pr['target'] - pr['elapsed'])} min left"
    late = pr["elapsed"] - pr["target"]
    return "time's up" if late <= 0 else f"+{late} min late"


def priority_key(o, pr):
    """Primero el que tiene el plazo más cercano (o más vencido)."""
    return (pr["deadline"], o["created"], o["num"])


def settings_ranges(settings, pizzas):
    t = settings["base"] + settings["extra"] * max(0, pizzas - 1)
    r = t + settings["margin"]
    return f"🟢 0–{t} min · 🟡 {t}–{r} min · 🔴 from {r} min"


def cash_due(total):
    """En efectivo se redondea a 5 centavos (en Australia no hay monedas de 1 y 2 centavos)."""
    return round(round(total * 20) / 20, 2)


def quick_cash(total):
    """Botones rápidos: el monto exacto y los billetes que más probablemente den ($5 a $100)."""
    due = cash_due(total)
    options = [due]
    for step in (5, 10, 20, 50, 100):
        amount = float(math.ceil(due / step) * step)
        if amount == due:
            amount += step
        if amount not in options:
            options.append(amount)
    return sorted(options)[:6]


def order_key(o):
    """Orden de llegada (si dos pedidos caen en el mismo segundo, decide el número)."""
    return (o["created"], o["fecha"], o["num"])


def waiting_pickup(o, at=None):
    """Listo en la cocina y todavía no entregado (si no es de hace demasiadas horas)."""
    at = time.time() if at is None else at
    return o["status"] == DONE and (o.get("done_at") or o["created"]) >= at - PICKUP_KEEP_HOURS * 3600


def recent_orders(orders):
    """Todos los pendientes y los que esperan entrega + los últimos terminados o cancelados."""
    active = [o for o in orders if o["status"] == PENDING or waiting_pickup(o)]
    ids = {o["id"] for o in active}
    done = sorted((o for o in orders if o["id"] not in ids), key=order_key)
    keep = active + done[-KEEP_DONE_IN_MEMORY:]
    return sorted(keep, key=order_key)


def pickup_level(o, at=None):
    """Cuánto lleva esperando en la ventanilla: verde, amarillo o rojo."""
    at = time.time() if at is None else at
    waited = max(0.0, (at - (o.get("done_at") or o["created"])) / 60)
    level = "green" if waited < PICKUP_YELLOW_MIN else "yellow" if waited < PICKUP_RED_MIN else "red"
    return level, int(waited)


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
        return ("The Google Sheet wasn't found, or it isn't shared with the app yet. "
                "Check SHEET_URL in Secrets and share the Sheet as Editor with the email below.")
    if code == 403:
        return "Google Sheets denied access. Share the Sheet as Editor with the email below."
    if code == 429:
        return "Google Sheets is busy (too many requests). It will retry automatically."
    if code is not None and code >= 500:
        return "Google Sheets isn't responding right now. It will retry automatically."
    if is_transient(e):
        return "No connection to Google Sheets. It will retry automatically."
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

    def set_status(self, oid, status, hora_listo, hora_cancelado, hora_entregado=""):
        for r in self.rows:
            if r[0] == oid:
                r.extend([""] * (len(ORDER_HEADER) - len(r)))
                r[8], r[9], r[11], r[15] = status, hora_listo, hora_cancelado, hora_entregado
        for r in self.item_rows:
            if r[0] == oid:
                r[11] = status


def fit_columns(ws, n):
    """Si la pestaña tiene menos columnas que las que vamos a escribir, se le agregan."""
    missing = n - (getattr(ws, "col_count", None) or n)
    if missing > 0:
        with_retry(ws.add_cols, missing)


def read_values(ws):
    """Todas las celdas con su valor real (3.5, no "3,5"), sin importar la región del Sheet."""
    return with_retry(ws.get_all_values, value_render_option="UNFORMATTED_VALUE")


class SheetsBackend:
    """Guarda el menú y los pedidos en un Google Sheet."""

    def __init__(self, spreadsheet):
        self.sh = spreadsheet
        self.url = getattr(spreadsheet, "url", "") or ""
        self._australian_settings()
        self._migrate_from_spanish()
        self.ws_orders, _ = self._worksheet(ORDERS_SHEET, ORDER_HEADER)
        self.ws_menu, self._menu_is_new = self._worksheet(MENU_SHEET, MENU_HEADER)
        self.ws_settings, self._settings_is_new = self._worksheet(SETTINGS_SHEET, SETTINGS_HEADER)
        self.ws_items, self._items_is_new = self._worksheet(ITEMS_SHEET, ITEMS_HEADER)
        self._menu_cats = {}
        self._ensure_summary()

    def _find(self, title):
        try:
            return with_retry(self.sh.worksheet, title)
        except Exception as e:  # noqa: BLE001
            if type(e).__name__ != "WorksheetNotFound":
                raise
            return None

    def _migrate_from_spanish(self):
        """Si el Sheet tiene las pestañas de la versión en español, las renombra y traduce
        (encabezados, estados y forma de pago) sin perder datos."""
        settings_map = {k: SETTINGS_LABELS[v] for k, v in LEGACY_SETTINGS_LABELS.items()}
        plan = {
            ORDERS_SHEET: (ORDER_HEADER, [(8, LEGACY_STATUS), (12, LEGACY_PAYMENT)]),
            MENU_SHEET: (MENU_HEADER, []),
            SETTINGS_SHEET: (SETTINGS_HEADER, [(0, settings_map)]),
            ITEMS_SHEET: (ITEMS_HEADER, [(11, LEGACY_STATUS)]),
        }
        for title, (header, columns) in plan.items():
            if self._find(title) is not None:
                continue
            ws = self._find(LEGACY_TABS[title])
            if ws is None:
                continue
            with_retry(ws.update_title, title)
            fit_columns(ws, len(header))
            with_retry(ws.update, range_name="A1", values=[header])
            rows = read_values(ws)[1:]
            updates = []
            for col, mapping in columns:
                letter = chr(ord("A") + col)
                values, changed = [], False
                for r in rows:
                    old = r[col] if len(r) > col else ""
                    new = mapping.get(clean_text(old).lower(), old)
                    changed = changed or new != old
                    values.append([new])
                if changed:
                    updates.append({"range": f"{letter}2:{letter}{len(rows) + 1}", "values": values})
            if updates:
                with_retry(ws.batch_update, updates)
        old_summary = self._find("Resumen")
        if old_summary is not None:
            first = with_retry(old_summary.row_values, 1)
            if first and clean_text(first[0]) == "📊 Resumen de ventas":   # la creó la app: se reemplaza
                try:
                    with_retry(self.sh.del_worksheet, old_summary)
                except Exception:  # noqa: BLE001
                    pass

    def _ensure_summary(self):
        """Crea la pestaña Summary (primera). Si la creó la app y sus fórmulas dan error, la rehace.
        Una pestaña Summary cambiada por el usuario no se toca."""
        ws = self._find(SUMMARY_SHEET)
        if ws is None:
            ws = with_retry(self.sh.add_worksheet, title=SUMMARY_SHEET, rows=200, cols=12, index=0)
        first = [clean_text(c) for c in with_retry(ws.row_values, 1)]
        if any(first):
            if first[0] != SUMMARY_TITLE or not self._summary_broken(ws):
                return
        for sep in (",", ";"):        # si la región del Sheet usa ";" en las fórmulas, se reescriben así
            with_retry(ws.update, range_name="A1", values=summary_layout(sep),
                       value_input_option="USER_ENTERED")
            if not self._summary_broken(ws):
                break
        try:  # solo presentación: si falla, el resumen igual funciona
            ws.format("A1", {"textFormat": {"bold": True, "fontSize": 16}})
            ws.format("A5:C5", {"textFormat": {"bold": True}})
            ws.format("A12:K12", {"textFormat": {"bold": True, "fontSize": 12}})
            ws.format("A13:K13", {"textFormat": {"bold": True}})
            money_fmt = {"numberFormat": {"type": "CURRENCY", "pattern": "$#,##0.00"}}
            for rng in ("B7:C7", "B9:C9", "C14:C200", "G14:G200", "K14:K200"):
                ws.format(rng, money_fmt)
        except Exception:  # noqa: BLE001
            pass

    def _summary_broken(self, ws):
        """La celda B3 (=TEXT(TODAY()...)) da error si el Sheet no entendió las fórmulas."""
        try:
            value = clean_text(with_retry(ws.acell, "B3").value)
        except Exception:  # noqa: BLE001
            return False
        return value.startswith("#")

    def _australian_settings(self):
        """Región y hora de Australia: fórmulas con coma, $ y "Today" con la fecha de Melbourne."""
        props = getattr(self.sh, "_properties", None) or {}
        if props.get("locale") == "en_AU" and props.get("timeZone") == "Australia/Melbourne":
            return
        body = {"requests": [{"updateSpreadsheetProperties": {
            "properties": {"locale": "en_AU", "timeZone": "Australia/Melbourne"},
            "fields": "locale,timeZone"}}]}
        try:
            with_retry(self.sh.batch_update, body)
        except Exception:  # noqa: BLE001
            pass            # si Google no deja, igual funciona: los números se leen sin formato

    def load_settings(self):
        if self._settings_is_new:
            self.save_settings(DEFAULT_SETTINGS)
            self._settings_is_new = False
            return dict(DEFAULT_SETTINGS)
        by_label = {v.lower(): k for k, v in SETTINGS_LABELS.items()}
        by_label.update(LEGACY_SETTINGS_LABELS)
        raw = {}
        for r in read_values(self.ws_settings)[1:]:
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
            fit_columns(ws, len(header))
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
        rows = read_values(self.ws_menu)[1:]
        records = [dict(zip(MENU_HEADER, (list(r) + [""] * 4)[:4])) for r in rows]
        menu, _errors = normalize_menu(records)
        signature = [(p["cat"], p["name"], p["price"]) for p in menu]
        current_sample = [(p["cat"], p["name"], p["price"]) for p in SAMPLE_MENU]
        if signature != current_sample and (signature in (LEGACY_SAMPLE_MENU, OLD_DEMO_MENU)
                                            or looks_like_demo_menu(menu)):
            self.save_menu(SAMPLE_MENU)          # era un menú de ejemplo viejo, sin cambios
            menu = copy.deepcopy(SAMPLE_MENU)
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
        rows = read_values(self.ws_orders)[1:]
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

    def set_status(self, oid, status, hora_listo, hora_cancelado, hora_entregado=""):
        cell = with_retry(self.ws_orders.find, oid, in_column=1)
        if cell is None:
            return  # alguien borró la fila en el Sheet
        row = cell.row
        # (se puede repetir sin problema si un reintento lo vuelve a hacer)
        with_retry(self.ws_orders.batch_update, [
            {"range": f"I{row}:J{row}", "values": [[status, hora_listo]]},   # Estado, Hora listo
            {"range": f"L{row}", "values": [[hora_cancelado]]},              # Hora cancelado
            {"range": f"P{row}", "values": [[hora_entregado]]},              # Hora entregado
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
        self._display = {"stage": "idle", "items": [], "total": 0.0, "cliente": "", "num": None,
                         "updated": time.time()}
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
    # ---------- pantalla del cliente (solo en memoria, no se guarda en el Sheet) ----------
    def display(self):
        with self._lock:
            return copy.deepcopy(self._display)

    def set_display(self, stage, items=(), total=0.0, cliente="", num=None, cash=None, change=None):
        new = {"stage": stage, "items": copy.deepcopy(list(items)), "total": round(float(total), 2),
               "cliente": clean_text(cliente), "num": num,
               "cash": None if cash is None else round(float(cash), 2),
               "change": None if change is None else round(float(change), 2)}
        with self._lock:
            old = {k: self._display.get(k) for k in new}
            if old != new:
                self._display = dict(new, updated=time.time())

    def add_order(self, cliente, nota, lines, pago="", cash=None, change=None):
        items = merge_lines(lines)
        if not items:
            raise ValueError("The order is empty.")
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
                "hora_cancelado": "", "cancel_at": None, "hora_entregado": "", "delivered_at": None,
                "pago": clean_text(pago),
                "cash": None if cash is None else round(float(cash), 2),
                "change": None if change is None else round(float(change), 2),
            }
            self._orders.append(order)
            self._orders = recent_orders(self._orders)
            self._queue.append(("append", order_to_row(order)))
            self._queue.append(("items", order_item_rows(order)))
        self.flush_async()
        return copy.deepcopy(order)

    # Cambios permitidos: cocina marca Listo (o lo devuelve), caja cancela un pendiente,
    # la persona de la entrega marca Entregado (o lo deshace).
    ALLOWED = {DONE: {PENDING, DELIVERED}, PENDING: {DONE}, CANCELLED: {PENDING}, DELIVERED: {DONE}}

    def set_status(self, oid, status):
        """Devuelve True si se cambió; False si el pedido ya no estaba en el estado esperado."""
        with self._lock:
            order = next((o for o in self._orders if o["id"] == oid), None)
            if order is None or order["status"] not in self.ALLOWED[status]:
                return False
            prev = order["status"]
            order["status"] = status
            stamp, ts = now().strftime("%H:%M:%S"), time.time()
            order["cancel_at"], order["hora_cancelado"] = None, ""
            order["delivered_at"], order["hora_entregado"] = None, ""
            if status in (PENDING, CANCELLED):
                order["done_at"], order["hora_listo"] = None, ""
            if status == DONE and prev != DELIVERED:      # deshacer una entrega no cambia la hora de listo
                order["done_at"], order["hora_listo"] = ts, stamp
            elif status == DELIVERED:
                order["delivered_at"], order["hora_entregado"] = ts, stamp
            elif status == CANCELLED:
                order["cancel_at"], order["hora_cancelado"] = ts, stamp
            self._queue.append(("status", oid, status, order["hora_listo"], order["hora_cancelado"],
                                order["hora_entregado"]))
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
                            self.backend.set_status(*op[1:])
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


@st.cache_resource(show_spinner="Connecting to Google Sheets…")
def _build_store(sheet_ref, account_email, version):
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
    return _build_store(sheet_ref, service_account_email(), APP_VERSION)


CSS = """
<style>
/* Pantalla completa: sin barra superior, menú ni indicador de Streamlit */
header[data-testid="stHeader"], div[data-testid="stToolbar"], div[data-testid="stDecoration"],
div[data-testid="stStatusWidget"], #MainMenu, footer {display: none !important;}
div[data-stale="true"] {opacity: 1 !important; transition: none !important;}
.block-container {padding-top: 1rem; padding-bottom: 1.5rem; max-width: 100%;}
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
.p-name {font-size: 2.6rem; font-weight: 800; line-height: 1.1; margin-top: .3rem; overflow-wrap: anywhere;}
.p-num {font-size: 1.5rem; font-weight: 700; opacity: .75; margin-bottom: .2rem;}
.p-item {font-size: 1.15rem; margin: .35rem 0 .1rem 0; line-height: 1.3;}
.cancel-row {color: #b3261e; text-decoration: line-through; text-decoration-thickness: 1px;}
.cancel-row .k-meta {text-decoration: none; display: inline-block;}
.pay-box {border: 3px solid #262730; border-radius: 12px; padding: .8rem 1rem; margin-bottom: .6rem;}
.pay-total {font-size: 2rem; font-weight: 800;}
.change-box {border: 3px solid #1e8e3e; background: #e6f4ea; color: #0d652d; border-radius: 12px;
             padding: .6rem 1rem; margin: .5rem 0; font-size: 1.2rem; font-weight: 700;}
.change-amount {font-size: 3rem; font-weight: 900; line-height: 1.1;}
</style>
"""

# Pantalla del cliente: fondo oscuro con dorado, letras grandes
CUSTOMER_CSS = """
<style>
.stApp {background: #000000;}
/* sin botón de "ver en grande" sobre las imágenes */
[data-testid="stElementToolbar"], [data-testid="StyledFullScreenButton"],
button[title="View fullscreen"] {display: none !important;}
/* sello Kosher Australia: abajo a la izquierda; se oculta mientras se muestra un pedido */
.kosher-badge {position: fixed; left: 24px; bottom: 22px; z-index: 50; display: flex; align-items: center;
               gap: .9rem; pointer-events: none;}
.kosher-badge img {width: 110px; height: 110px;}
.kosher-text {color: #e8b94a; font-family: system-ui, -apple-system, "Segoe UI", Roboto, sans-serif;
               font-size: 1.15rem; font-weight: 600; line-height: 1.3; letter-spacing: .02em;}
body:has(.cx-order) .kosher-badge {display: none !important;}
/* logo: centrado; grande en la bienvenida, chico mientras se muestra un pedido o el "Thank you" */
.cx-logo-wrap {width: 100%; text-align: center; margin: 0; padding: 0;}
.cx-logo {display: inline-block; width: 250px; max-width: 92%; height: auto;}
body:has(.cx-idle) .cx-logo {width: 760px; margin-top: 14vh;}
.cx.cx-after-logo {min-height: 0; text-align: center;}
.cx-after-logo .cx-hello {margin-top: 2rem;}
.cx.cx-short {min-height: 70vh;}
.block-container {padding: .8rem 2rem 0 2rem !important;}
.cx {color: #f6f1e7; font-family: system-ui, -apple-system, "Segoe UI", sans-serif; min-height: 88vh;
     display: flex; flex-direction: column;}
.cx-center {justify-content: center; align-items: center; text-align: center;}
.cx-brand {font-family: "Brush Script MT", "Segoe Script", "Snell Roundhand", cursive; color: #e8b94a;
           font-size: 6rem; font-weight: 700; line-height: 1.05;}
.cx-tag {color: #e8b94a; letter-spacing: .25em; text-transform: uppercase; font-size: 1.1rem; margin-top: .4rem;}
.cx-hello {font-size: 2rem; margin-top: 2.5rem; opacity: .9;}
.cx-top {display: flex; justify-content: space-between; align-items: baseline;
         border-bottom: 2px solid #3a3326; padding-bottom: .4rem; margin-bottom: .6rem;}
.cx-brand-sm {font-family: "Brush Script MT", "Segoe Script", "Snell Roundhand", cursive; color: #e8b94a;
              font-size: 2.6rem; font-weight: 700;}
.cx-title {font-size: 1.6rem; font-weight: 700; opacity: .9;}
.cx-list {flex: 1;}
.cx-row {display: flex; gap: 1rem; align-items: baseline; padding: .55rem 0; border-bottom: 1px solid #2a261e;
         font-size: 1.7rem;}
.cx-qty {color: #e8b94a; font-weight: 800; min-width: 3.2rem;}
.cx-name {flex: 1; font-weight: 600;}
.cx-price {font-weight: 700; white-space: nowrap;}
.cx-sin {display: inline-block; margin: .2rem .4rem 0 0; padding: 0 .5rem; border-radius: 6px;
         background: #4a1c1a; color: #ffb4ab; font-size: 1.15rem; font-weight: 700;}
.cx-note {font-size: 1.15rem; color: #e8b94a; font-weight: 500;}
.cx-compact .cx-row {font-size: 1.25rem; padding: .3rem 0;}
.cx-total {display: flex; justify-content: space-between; font-size: 2.6rem; font-weight: 800;
           padding: .8rem 0 .4rem 0; border-top: 3px solid #e8b94a; margin-top: .6rem;}
.cx-total span:last-child {color: #e8b94a;}
.cx-pay {background: #e8b94a; color: #1c1608; border-radius: 18px; padding: 1.1rem 1.4rem; margin-top: .8rem;
         text-align: center;}
.cx-pay-amount {font-size: 3.6rem; font-weight: 900; line-height: 1.1;}
.cx-pay-msg {font-size: 1.6rem; font-weight: 700;}
.cx-thanks {font-size: 4rem; font-weight: 800; color: #e8b94a;}
.cx-num {font-size: 9rem; font-weight: 900; line-height: 1; color: #f6f1e7;}
.cx-sub {font-size: 1.8rem; margin-top: 1rem; opacity: .9;}
.cx-cash {font-size: 2rem; margin-top: 1rem; color: #e8b94a;}
/* el candado para el personal: casi invisible */
.cx-lock-hint {height: .2rem;}
div.stButton button {min-height: 2.2rem;}
</style>
"""


def esc(text):
    return html.escape(str(text))


def asset_file(name):
    """Archivo (logo.png, kosher.png) en la misma carpeta que app.py, o None si no está."""
    try:
        base = Path(__file__).resolve().parent
    except NameError:
        base = Path.cwd()
    path = base / name
    return str(path) if path.is_file() else None


def logo_file():
    """logo.png (si no está, se muestra el nombre en texto)."""
    return asset_file("logo.png")


def customer_logo_html():
    """Logo de la pantalla del cliente, dibujado por la app (no con st.image) para centrarlo bien.
    Va fuera del fragmento: la imagen se manda una sola vez al abrir la pantalla."""
    path = logo_file()
    if not path:
        return ""
    with open(path, "rb") as f:
        b64 = base64.b64encode(f.read()).decode()
    return (f'<div class="cx-logo-wrap"><img class="cx-logo" src="data:image/png;base64,{b64}" '
            f'alt="{esc(BRAND)}"></div>')


def kosher_badge_html():
    """Sello de Kosher Australia abajo a la izquierda de la pantalla del cliente (si está kosher.png)."""
    path = asset_file("kosher.png")
    if not path:
        return ""
    with open(path, "rb") as f:
        b64 = base64.b64encode(f.read()).decode()
    return (f'<div class="kosher-badge"><img src="data:image/png;base64,{b64}" alt="Kosher Australia">'
            f'<div class="kosher-text">{KOSHER_TEXT}</div></div>')


def show_logo(width):
    logo = logo_file()
    if logo:
        st.image(logo, width=width)
    else:
        st.markdown(f'<p class="app-title">🍕 {APP_NAME}</p>', unsafe_allow_html=True)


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
    show_logo(320)
    with st.form("pin_form"):
        value = st.text_input("PIN", type="password")
        ok = st.form_submit_button("Enter", type="primary")
    if ok:
        if hmac.compare_digest(clean_text(value).encode(), pin.encode()):
            st.session_state.auth_ok = True
            st.query_params["k"] = token
            st.rerun()
        else:
            st.error("Wrong PIN.")
    st.stop()


# ---------- avisos ----------

def sync_banner(store):
    if store.demo:
        st.warning("TEST MODE: Google Sheets isn't set up in Secrets. "
                   "Orders aren't saved and will be lost if the app restarts.")
    n = store.queue_len
    if n:
        msg = store.sync_error or "Saving to Google Sheets…"
        st.warning(f"{n} change(s) not saved to Google Sheets yet. {msg}")


# ---------- Caja ----------

def cart():
    return st.session_state.setdefault("cart", [])


def _drop_line_keys(uid):
    for k in (f"rm_{uid}", f"nt_{uid}"):
        st.session_state.pop(k, None)


def add_line(product):
    cart().append({"uid": uuid.uuid4().hex[:8], "name": product["name"], "price": product["price"],
                   "cat": product["cat"], "ingredients": list(product["ingredients"]), "qty": 1,
                   "without": [], "note": ""})


def sync_cart_from_widgets():
    """Copia al carrito lo marcado en pantalla (SIN, notas, cliente). Streamlit borra el valor de un
    campo cuando no se muestra (por ejemplo al cobrar o al ir al Menú), así no se pierde nada."""
    ss = st.session_state
    for ln in cart():
        if f"rm_{ln['uid']}" in ss:
            ln["without"] = list(ss[f"rm_{ln['uid']}"] or [])
        if f"nt_{ln['uid']}" in ss:
            ln["note"] = ss[f"nt_{ln['uid']}"] or ""
    for field in ("cliente", "nota"):
        if field in ss:
            ss[f"order_{field}"] = ss[field] or ""


def restore_widgets():
    """Vuelve a poner en pantalla lo guardado en el carrito si Streamlit lo había borrado."""
    ss = st.session_state
    for ln in cart():
        if f"rm_{ln['uid']}" not in ss:
            ss[f"rm_{ln['uid']}"] = list(ln.get("without", []))
        if f"nt_{ln['uid']}" not in ss:
            ss[f"nt_{ln['uid']}"] = ln.get("note", "")
    for field in ("cliente", "nota"):
        if field not in ss:
            ss[field] = ss.get(f"order_{field}", "")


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
    for field in ("cliente", "nota"):
        st.session_state[field] = ""
        st.session_state[f"order_{field}"] = ""
    st.session_state.paying = False
    st.session_state.need_name = False
    close_cash()


def cart_lines():
    """El pedido de la caja tal como está, con ingredientes quitados y notas."""
    ss = st.session_state
    lines = []
    for ln in cart():
        removed = ss.get(f"rm_{ln['uid']}", ln.get("without", [])) or []
        lines.append({"name": ln["name"], "price": ln["price"], "qty": ln["qty"], "cat": ln.get("cat", ""),
                      "without": [i for i in ln["ingredients"] if i in removed],
                      "note": ss.get(f"nt_{ln['uid']}", ln.get("note", "")) or ""})
    return lines


def order_field(field):
    return st.session_state.get(field, st.session_state.get(f"order_{field}", "")) or ""


def start_payment():
    if cart():
        sync_cart_from_widgets()
        if not clean_text(order_field("cliente")):
            st.session_state.need_name = True      # sin nombre no se cobra: se le llama por su nombre
            return
        st.session_state.need_name = False
        st.session_state.paying = True


def back_to_edit():
    st.session_state.paying = False
    close_cash()


def confirm_payment(method, cash=None):
    """El cliente pagó: el pedido se guarda y recién ahí va a cocina."""
    lines = cart_lines()
    if not lines:
        return
    store = get_store()
    total = sum(ln["price"] * ln["qty"] for ln in merge_lines(lines))
    change = None if cash is None else round(cash - cash_due(total), 2)
    if change is not None and change < 0:
        return                                     # no alcanza: el botón ya está desactivado
    try:
        order = store.add_order(order_field("cliente"), order_field("nota"), lines, pago=method,
                                cash=cash, change=change)
    except Exception as e:  # noqa: BLE001
        st.session_state.flash = ("error", f"Couldn't send the order: {e}")
        return
    clear_cart()
    st.session_state.print_order = copy.deepcopy(order)    # para el botón "Print kitchen ticket"
    store.set_display("thanks", order["items"], order["total"], order["cliente"], order["num"],
                      cash=cash, change=change)
    if change is None:
        msg = f"Order #{order['num']} paid ({method.lower()}) and sent to the kitchen"
    else:
        msg = f"Order #{order['num']} paid in cash. Change given: {money(change)}"
    st.session_state.flash = ("ok", msg)


def open_cash():
    st.session_state.cash_mode = True
    st.session_state.cash_received = 0.0


def close_cash():
    st.session_state.cash_mode = False
    st.session_state.pop("cash_received", None)


def set_cash(amount):
    st.session_state.cash_received = float(amount)


def confirm_cash():
    confirm_payment(PAY_CASH, cash=float(st.session_state.get("cash_received") or 0))


def publish_to_customer(store):
    """Lo que la caja está armando se ve en vivo en la pantalla del cliente."""
    lines = cart_lines()
    if lines:
        items = merge_lines(lines)
        total = sum(it["price"] * it["qty"] for it in items)
        stage = "pay" if st.session_state.get("paying") else "building"
        cash = change = None
        received = float(st.session_state.get("cash_received") or 0)
        if stage == "pay" and st.session_state.get("cash_mode") and received >= cash_due(total) > 0:
            cash, change = received, round(received - cash_due(total), 2)
        store.set_display(stage, items, total, order_field("cliente"), cash=cash, change=change)
        return
    d = store.display()
    if d["stage"] == "thanks" and time.time() - d["updated"] < THANKS_SECONDS:
        return                                   # dejar el "Gracias" unos segundos
    store.set_display("idle")


def ask_cancel(oid):
    st.session_state.confirm_cancel = oid


def keep_order():
    st.session_state.confirm_cancel = None


def cancel_order(oid, num):
    st.session_state.confirm_cancel = None
    if get_store().set_status(oid, CANCELLED):
        st.session_state.caja_msg = ("ok", f"Order #{num} cancelled. It's no longer on the kitchen screen.")
    else:
        st.session_state.caja_msg = ("warn", f"Order #{num} was already ready or cancelled, so nothing changed.")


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
    c1.markdown(f"**🔥 In the kitchen: {len(pending)} order(s)**")
    with c2:
        show = st.toggle("Show and cancel orders", value=True, key="show_queue")
    sync_banner(store)
    if not show or not pending:
        return

    confirm = st.session_state.get("confirm_cancel")
    printer = bool(settings.get("printer"))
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
                        st.markdown(f"**Cancel order #{o['num']}?**")
                        b1, b2 = st.columns(2)
                        b1.button("Yes, cancel", key=f"yes_{o['id']}", type="primary",
                                  on_click=cancel_order, args=(o["id"], o["num"]))
                        b2.button("No", key=f"no_{o['id']}", on_click=keep_order)
                    else:
                        st.button("❌ Cancel", key=f"cancel_{o['id']}", on_click=ask_cancel,
                                  args=(o["id"],))
                        if printer:
                            st.link_button("🖨 Print again", print_url(o))


def view_caja(store):
    menu = store.menu
    paying = bool(st.session_state.get("paying")) and bool(cart())
    caja_status()
    left, right = st.columns([3, 2], gap="large")

    with left:
        cats = list(dict.fromkeys(p["cat"] for p in menu))
        chosen = st.pills("Category", cats, key="cat_filter", label_visibility="collapsed")
        if not menu:
            st.info("The menu is empty. Add products in the Menu tab.")
        for cat in cats:
            if chosen and cat != chosen:
                continue
            st.markdown(f"#### {esc(cat)}")
            items = [(i, p) for i, p in enumerate(menu) if p["cat"] == cat]
            sized, plain = {}, []
            for i, p in items:
                base, size = split_size(p["name"])
                if size:
                    sized.setdefault(base, []).append((i, p, size))
                else:
                    plain.append((i, p))
            for base, options in sized.items():       # una fila por pizza: nombre + Small + Large
                cols = st.columns([2] + [1] * len(options), vertical_alignment="center")
                cols[0].markdown(f"**{esc(base)}**")
                for col, (i, p, size) in zip(cols[1:], options):
                    col.button(f"{size} · {money(p['price'])}", key=f"prod_{i}",
                               on_click=add_line, args=(p,), disabled=paying)
            for start in range(0, len(plain), 3):
                cols = st.columns(3)
                for col, (i, p) in zip(cols, plain[start:start + 3]):
                    col.button(f"{p['name']} · {money(p['price'])}", key=f"prod_{i}",
                               on_click=add_line, args=(p,), disabled=paying)

    with right:
        if paying:
            view_payment()
        else:
            view_ticket()
    publish_to_customer(store)


def view_payment():
    """Esperando que el cliente pague; el pedido todavía no está en cocina."""
    lines = merge_lines(cart_lines())
    total = sum(it["price"] * it["qty"] for it in lines)
    st.markdown("### 💳 Taking payment")
    st.markdown(f'<div class="pay-box"><div class="pay-total">{money(total)}</div>'
                f'The customer can see the total and the payment prompt on their screen. '
                f'Once they have paid, tap how they paid and the order goes to the kitchen.</div>',
                unsafe_allow_html=True)
    for it in lines:
        st.markdown(f"- {esc(item_text(it))} — {money(it['price'] * it['qty'])}")
    if st.session_state.get("cash_mode"):
        view_cash(total)
        return
    c1, c2 = st.columns(2)
    c1.button("💳 Paid by card", key="pay_card", type="primary", on_click=confirm_payment,
              args=(PAY_CARD,))
    c2.button("💵 Paid in cash", key="pay_cash", type="primary", on_click=open_cash)
    st.button("✏️ Back to edit the order", key="back_edit", on_click=back_to_edit)


def view_cash(total):
    """Efectivo: cuánto dio el cliente y cuánto cambio hay que darle."""
    due = cash_due(total)
    st.markdown("#### 💵 Cash received")
    options = quick_cash(total)
    for start in range(0, len(options), 3):            # botones rápidos de a 3 por fila
        cols = st.columns(3)
        for col, amount in zip(cols, options[start:start + 3]):
            label = f"Exact {money(amount)}" if amount == due else money(amount)
            col.button(label, key=f"cash_{amount:.2f}", on_click=set_cash, args=(amount,))
    st.session_state.setdefault("cash_received", 0.0)
    st.number_input("Or type the amount received", min_value=0.0, max_value=10000.0, step=5.0,
                    format="%.2f", key="cash_received")
    received = float(st.session_state.get("cash_received") or 0)
    if received and received >= due:
        st.markdown(f'<div class="change-box">Change to give<div class="change-amount">'
                    f'{money(received - due)}</div></div>', unsafe_allow_html=True)
    elif received:
        st.warning(f"Not enough: {money(due - received)} short.")
    if due != round(total, 2):
        st.caption(f"Cash total rounded to the nearest 5c: {money(due)}")
    c1, c2 = st.columns(2)
    c1.button("✅ Confirm cash payment", key="cash_confirm", type="primary",
              disabled=received < due or received == 0, on_click=confirm_cash)
    c2.button("← Back", key="cash_back", on_click=close_cash)


def hide_print():
    st.session_state.print_order = None


def view_print_panel(store):
    """Después de cobrar: botón para imprimir el ticket del pedido en la impresora de la cocina."""
    o = st.session_state.get("print_order")
    if not o or not store.settings.get("printer") or cart():
        return
    with st.container(border=True):
        st.markdown(f"**✅ Order #{o['num']} is on the kitchen screen.**")
        st.link_button(f"🖨 Send to kitchen printer · #{o['num']}", print_url(o), type="primary",
                       use_container_width=True)
        st.button("Done", key="print_done", on_click=hide_print)


def view_ticket():
    """El pedido que se está armando, editable."""
    restore_widgets()
    view_print_panel(get_store())
    st.markdown("### 🧾 Order")
    lines = cart()
    if not lines:
        st.caption("Tap a product to add it.")
    for ln in lines:
        uid = ln["uid"]
        with st.container(border=True):
            c1, c2, c3, c4 = st.columns([4, 1, 1, 1], vertical_alignment="center")
            c1.markdown(f"**{ln['qty']}× {ln['name']}**  \n{money(ln['price'] * ln['qty'])}")
            c2.button("−", key=f"dec_{uid}", on_click=change_qty, args=(uid, -1))
            c3.button("+", key=f"inc_{uid}", on_click=change_qty, args=(uid, 1))
            c4.button("🗑", key=f"del_{uid}", on_click=remove_line, args=(uid,))
            if ln["ingredients"]:
                st.pills("Tap to remove (NO):", ln["ingredients"], selection_mode="multi",
                         key=f"rm_{uid}")
            st.text_input("Note", key=f"nt_{uid}", placeholder="Note for this item (optional)",
                          label_visibility="collapsed")

    st.text_input("Customer name (required)", key="cliente",
                  placeholder="We call this name when the order is ready")
    if st.session_state.get("need_name") and not clean_text(order_field("cliente")):
        st.error("Write the customer's name first: it's the name we call out at pickup.")
    st.text_area("Note for the kitchen", key="nota", height=80, placeholder="Optional")
    total = sum(ln["price"] * ln["qty"] for ln in lines)
    st.markdown(f"## Total: {money(total)}")
    st.button(f"💳 Charge {money(total)}", key="cobrar", type="primary", disabled=not lines,
              on_click=start_payment)
    st.button("Clear order", key="vaciar", disabled=not lines, on_click=clear_cart)


# ---------- Cocina ----------

def mark(oid, status):
    get_store().set_status(oid, status)


def card_html(o, pr):
    lv = LEVELS[pr["level"]]
    today = now().strftime("%Y-%m-%d")
    when = o["hora"][:5] if o["fecha"] == today else f"{o['fecha'][5:]} {o['hora'][:5]}"
    items = ""
    for it in o["items"]:
        sin = "".join(f'<span class="k-sin">NO {esc(w)}</span>' for w in it.get("without", []))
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
            f'<div class="k-meta">In at {esc(when)} · target {pr["target"]} min{pizzas}</div></div>'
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
                    st.toast(f"New order #{o['num']}", icon="🍕")
                except Exception:  # noqa: BLE001
                    st.info(f"🍕 New order #{o['num']}")
        ids |= seen
    st.session_state.seen_ids = ids

    # Aviso cuando la caja cancela un pedido que estaba en preparación
    by_id = {o["id"]: o for o in orders}
    for oid in st.session_state.get("k_pending", set()):
        o = by_id.get(oid)
        if o and o["status"] == CANCELLED:
            try:
                st.toast(f"Order #{o['num']} CANCELLED: don't make it", icon="❌")
            except Exception:  # noqa: BLE001
                st.error(f"❌ Order #{o['num']} CANCELLED: don't make it")
    st.session_state.k_pending = {o["id"] for o in pending}

    sync_banner(store)
    counts = {lv: sum(1 for pr in prios.values() if pr["level"] == lv) for lv in LEVELS}
    st.markdown(f"### 🔥 In progress ({len(pending)})")
    st.markdown(f"🔴 **{counts['red']}** delayed · 🟡 **{counts['yellow']}** waiting · "
                f"🟢 **{counts['green']}** on time")
    if not pending:
        st.info("No pending orders.")
    for start in range(0, len(pending), KITCHEN_COLUMNS):
        cols = st.columns(KITCHEN_COLUMNS)
        for col, o in zip(cols, pending[start:start + KITCHEN_COLUMNS]):
            with col:
                st.markdown(card_html(o, prios[o["id"]]), unsafe_allow_html=True)
                st.button("✅ Ready", key=f"done_{o['id']}", type="primary",
                          on_click=mark, args=(o["id"], DONE))

    today = now().strftime("%Y-%m-%d")
    done = sorted((o for o in orders if o["status"] == DONE and o["fecha"] == today),
                  key=lambda o: o["done_at"] or 0, reverse=True)[:6]
    if done:
        st.markdown("#### ✔️ Recently ready")
        for o in done:
            c1, c2 = st.columns([4, 1], vertical_alignment="center")
            who = f" · {o['cliente']}" if o["cliente"] else ""
            c1.markdown(f'<div class="done-row"><b>#{o["num"]}</b>{esc(who)} — '
                        f'{esc(", ".join(item_text(it) for it in o["items"]))}</div>',
                        unsafe_allow_html=True)
            c2.button("↩ Back to kitchen", key=f"undo_{o['id']}", on_click=mark, args=(o["id"], PENDING))

    cancelled = sorted((o for o in orders if o["status"] == CANCELLED and o["fecha"] == today),
                       key=lambda o: o["cancel_at"] or 0, reverse=True)[:4]
    if cancelled:
        st.markdown("#### ❌ Cancelled at the register")
        for o in cancelled:
            who = f" · {o['cliente']}" if o["cliente"] else ""
            st.markdown(f'<div class="done-row cancel-row"><b>#{o["num"]}</b>{esc(who)} — '
                        f'{esc(", ".join(item_text(it) for it in o["items"]))} '
                        f'<span class="k-meta">(cancelled at {esc(o["hora_cancelado"][:5])})</span></div>',
                        unsafe_allow_html=True)


def view_cocina(store):
    kitchen_live()


# ---------- Entrega (la persona que llama al cliente y le da el pedido) ----------

def pickup_name(o):
    return o["cliente"] or f"Order #{o['num']}"


def pickup_card_html(o, at=None):
    level, waited = pickup_level(o, at)
    lv = PICKUP_LEVELS[level]
    items = ""
    for it in o["items"]:
        sin = "".join(f'<span class="k-sin">NO {esc(w)}</span>' for w in it.get("without", []))
        inote = f'<div class="k-inote">✎ {esc(it["note"])}</div>' if it.get("note") else ""
        extra = f"<br>{sin}" if sin else ""
        items += f'<div class="p-item"><b>{it["qty"]}×</b> {esc(it["name"])}{extra}{inote}</div>'
    note = f'<div class="k-note">📝 {esc(o["nota"])}</div>' if o["nota"] else ""
    ago = "just now" if waited < 1 else f"{waited} min ago"
    return (f'<div class="k-card p-card" style="border-color:{lv["color"]}">'
            f'<div class="k-band" style="background:{lv["color"]};color:{lv["text"]}">'
            f'{lv["emoji"]} {lv["label"]} · ready {esc(ago)}</div>'
            f'<div class="p-name">{esc(pickup_name(o))}</div>'
            f'<div class="p-num">#{o["num"]}</div>{items}{note}</div>')


@st.fragment(run_every=PICKUP_REFRESH_SECONDS)
def pickup_live():
    store = get_store()
    store.maybe_flush()
    orders = store.orders_snapshot()
    at = time.time()
    ready = sorted((o for o in orders if waiting_pickup(o, at)),
                   key=lambda o: (o.get("done_at") or o["created"], o["num"]))

    # Aviso cuando la cocina termina un pedido
    seen = st.session_state.get("pickup_seen")
    if seen is not None:
        for o in ready:
            if o["id"] not in seen:
                try:
                    st.toast(f"#{o['num']} {pickup_name(o)} is ready: call them!", icon="🔔")
                except Exception:  # noqa: BLE001
                    st.info(f"🔔 #{o['num']} {pickup_name(o)} is ready")
    st.session_state.pickup_seen = (seen or set()) | {o["id"] for o in ready}

    sync_banner(store)
    st.markdown(f"### 🛍️ Ready to hand over ({len(ready)})")
    st.caption("Call the customer by name, check the order number and tap **Handed over**.")
    if not ready:
        st.info("Nothing to hand over yet. Orders appear here as soon as the kitchen marks them ready.")
    for start in range(0, len(ready), PICKUP_COLUMNS):
        cols = st.columns(PICKUP_COLUMNS)
        for col, o in zip(cols, ready[start:start + PICKUP_COLUMNS]):
            with col:
                st.markdown(pickup_card_html(o, at), unsafe_allow_html=True)
                st.button("🤝 Handed over", key=f"give_{o['id']}", type="primary",
                          on_click=mark, args=(o["id"], DELIVERED))

    cooking = sorted((o for o in orders if o["status"] == PENDING), key=order_key)
    if cooking:
        names = " · ".join(f"#{o['num']} {esc(pickup_name(o)) if o['cliente'] else ''}".strip()
                           for o in cooking)
        st.markdown(f'<div class="done-row">👨‍🍳 <b>Still in the kitchen ({len(cooking)}):</b> {names}</div>',
                    unsafe_allow_html=True)

    today = now().strftime("%Y-%m-%d")
    given = sorted((o for o in orders if o["status"] == DELIVERED and o["fecha"] == today),
                   key=lambda o: o.get("delivered_at") or 0, reverse=True)[:6]
    if given:
        st.markdown("#### ✔️ Recently handed over")
        for o in given:
            c1, c2 = st.columns([4, 1], vertical_alignment="center")
            c1.markdown(f'<div class="done-row"><b>#{o["num"]}</b> · {esc(pickup_name(o))} — '
                        f'{esc(", ".join(item_text(it) for it in o["items"]))} '
                        f'<span class="k-meta">({esc(o.get("hora_entregado", "")[:5])})</span></div>',
                        unsafe_allow_html=True)
            c2.button("↩ Not picked up", key=f"ungive_{o['id']}", on_click=mark, args=(o["id"], DONE))


def view_pickup(store):
    pickup_live()


# ---------- Pantalla del cliente ----------

def effective_stage(d):
    stage = d["stage"]
    if stage == "thanks" and time.time() - d["updated"] >= THANKS_SECONDS:
        return "idle"
    if stage in ("building", "pay") and not d["items"]:
        return "idle"
    return stage


def cash_line(d):
    if d.get("cash") is None:
        return ""
    return (f'<div class="cx-cash">Cash {money(d["cash"])} · Your change '
            f'<b>{money(d.get("change") or 0)}</b></div>')


def customer_html(d, brand=True):
    """brand=False cuando el logo ya se muestra como imagen arriba."""
    stage = effective_stage(d)
    if stage == "idle":
        if not brand:
            return '<div class="cx cx-idle cx-after-logo"><div class="cx-hello">Welcome! Please order at the counter</div></div>'
        return (f'<div class="cx cx-idle cx-center"><div class="cx-brand">{esc(BRAND)}</div>'
                f'<div class="cx-tag">{esc(TAGLINE)}</div>'
                f'<div class="cx-hello">Welcome! Please order at the counter</div></div>')
    if stage == "thanks":
        size = "cx-center" if brand else "cx-center cx-short"
        thanks = f"Thank you, {esc(d['cliente'])}!" if d.get("cliente") else "Thank you!"
        later = "We’ll call your name when it’s ready 🍕" if d.get("cliente") else "We’re making it now 🍕"
        return (f'<div class="cx cx-done {size}"><div class="cx-thanks">{thanks}</div>'
                f'<div class="cx-sub">Your order number is</div><div class="cx-num">#{d["num"]}</div>'
                f'{cash_line(d)}<div class="cx-sub">{later}</div></div>')
    rows = ""
    for it in d["items"]:
        sin = "".join(f'<span class="cx-sin">NO {esc(w)}</span>' for w in it.get("without", []))
        note = f'<div class="cx-note">✎ {esc(it["note"])}</div>' if it.get("note") else ""
        extra = f"<div>{sin}</div>" if sin else ""
        rows += (f'<div class="cx-row"><div class="cx-qty">{it["qty"]}×</div>'
                 f'<div class="cx-name">{esc(it["name"])}{extra}{note}</div>'
                 f'<div class="cx-price">{money(it["price"] * it["qty"])}</div></div>')
    compact = " cx-compact" if len(d["items"]) > 6 else ""
    who = f" · {esc(d['cliente'])}" if d.get("cliente") else ""
    brand_sm = f'<span class="cx-brand-sm">{esc(BRAND)}</span>' if brand else "<span></span>"
    short = "" if brand else " cx-short"
    html_ = (f'<div class="cx cx-order{short}"><div class="cx-top">{brand_sm}'
             f'<span class="cx-title">Your order{who}</span></div>'
             f'<div class="cx-list{compact}">{rows}</div>')
    if stage == "pay":
        if d.get("cash") is not None:
            html_ += (f'<div class="cx-pay"><div class="cx-pay-msg">Amount to pay {money(d["total"])}</div>'
                      f'<div class="cx-pay-msg">Cash received {money(d["cash"])}</div>'
                      f'<div class="cx-pay-amount">Your change {money(d["change"])}</div></div></div>')
        else:
            html_ += (f'<div class="cx-pay"><div class="cx-pay-msg">Amount to pay</div>'
                      f'<div class="cx-pay-amount">{money(d["total"])}</div>'
                      f'<div class="cx-pay-msg">💳 {esc(PAY_MESSAGE)}</div></div></div>')
    else:
        html_ += f'<div class="cx-total"><span>Total</span><span>{money(d["total"])}</span></div></div>'
    return html_


@st.fragment(run_every=CUSTOMER_REFRESH_SECONDS)
def customer_live():
    d = get_store().display()
    st.markdown(customer_html(d, brand=not logo_file()), unsafe_allow_html=True)


def view_cliente(store):
    st.markdown(CUSTOMER_CSS, unsafe_allow_html=True)
    logo = customer_logo_html()
    if logo:    # grande en la bienvenida y chico arriba del pedido (lo decide CUSTOMER_CSS)
        st.markdown(logo, unsafe_allow_html=True)
    badge = kosher_badge_html()
    if badge:   # fuera del fragmento: la imagen se manda una sola vez, no cada segundo
        st.markdown(badge, unsafe_allow_html=True)
    customer_live()


# ---------- candado de las pantallas fijas (cocina y cliente) ----------

def toggle_unlock():
    st.session_state.unlock_open = not st.session_state.get("unlock_open", False)


def go_to(view):
    st.session_state.vista = view
    st.session_state.nav = view
    st.query_params["view"] = view


def lock_corner():
    """Botón chico abajo a la derecha. Con el PIN se sale de la pantalla fija."""
    _, corner = st.columns([16, 1])
    corner.button("🔒", key="lock_btn", on_click=toggle_unlock)
    if not st.session_state.get("unlock_open"):
        return
    pin = clean_text(secret("PIN"))
    with st.form("unlock_form"):
        value = st.text_input("PIN to leave this screen", type="password")
        c1, c2 = st.columns(2)
        ok = c1.form_submit_button("Leave", type="primary")
        cancel = c2.form_submit_button("Cancel")
    if cancel:
        st.session_state.unlock_open = False
        st.rerun()
    if ok:
        if not pin or hmac.compare_digest(clean_text(value).encode(), pin.encode()):
            st.session_state.unlock_open = False
            go_to("register")
            st.rerun()
        else:
            st.error("Wrong PIN.")


# ---------- Menú ----------

def view_menu(store):
    import pandas as pd

    st.markdown("### 📋 Menu")
    st.caption("Edit straight in the table. To add a product, use the empty row at the bottom; "
               "to delete one, select the row and tap the bin icon. "
               "Separate ingredients with commas. When you're done, tap **Save menu**.")
    df = pd.DataFrame(
        [{"Category": p["cat"], "Name": p["name"], "Price": p["price"],
          "Ingredients": ", ".join(p["ingredients"])} for p in store.menu],
        columns=MENU_HEADER,
    )
    edited = st.data_editor(
        df, num_rows="dynamic", hide_index=True, key=f"menu_editor_{store.menu_version}",
        column_config={
            "Category": st.column_config.TextColumn("Category", help="Pizzas, Sides, Drinks…"),
            "Name": st.column_config.TextColumn("Name", required=True),
            "Price": st.column_config.NumberColumn("Price", min_value=0.0, step=0.5, format="$%.2f"),
            "Ingredients": st.column_config.TextColumn("Ingredients", help="Separated by commas"),
        },
    )
    c1, c2, _ = st.columns([1, 1, 2])
    if c1.button("💾 Save menu", type="primary"):
        menu, errors = normalize_menu(edited.to_dict("records"))
        if errors:
            st.error("Please fix this before saving:\n\n- " + "\n- ".join(errors))
        else:
            saved = False
            try:
                store.save_menu(menu)
                saved = True
            except Exception as e:  # noqa: BLE001
                st.error(f"Couldn't save the menu: {friendly_error(e)}")
            if saved:
                st.session_state.flash = ("ok", f"Menu saved ({len(menu)} products).")
                st.rerun()
    if c2.button("🔄 Reload from Sheet"):
        if store.queue_len:
            st.warning("Some orders are still waiting to be saved to Google Sheets. Try again in a moment.")
        else:
            reloaded = False
            try:
                store.reload()
                reloaded = True
            except Exception as e:  # noqa: BLE001
                st.error(f"Couldn't reload: {friendly_error(e)}")
            if reloaded:
                st.session_state.flash = ("ok", "Data reloaded from Google Sheets.")
                st.rerun()
    if store.backend.url:
        st.link_button("Open the Google Sheet", store.backend.url)

    st.divider()
    st.markdown("#### 🍕 Crust n KO menu")
    st.caption("Replaces the whole menu above with the Crust n KO menu (pizzas Small/Large, sides, "
               "extras and drinks). Use it if the menu still shows old or test products.")
    if st.session_state.get("confirm_official_menu"):
        st.warning("This replaces every product in the menu. Are you sure?")
        y, n, _ = st.columns([1, 1, 2])
        if y.button("Yes, replace the menu", key="official_yes", type="primary"):
            st.session_state.confirm_official_menu = False
            done = False
            try:
                store.save_menu(copy.deepcopy(SAMPLE_MENU))
                done = True
            except Exception as e:  # noqa: BLE001
                st.error(f"Couldn't save the menu: {friendly_error(e)}")
            if done:
                st.session_state.flash = ("ok", f"Crust n KO menu loaded ({len(SAMPLE_MENU)} products).")
                st.rerun()
        if n.button("No", key="official_no"):
            st.session_state.confirm_official_menu = False
            st.rerun()
    elif st.button("Load the Crust n KO menu", key="official_menu"):
        st.session_state.confirm_official_menu = True
        st.rerun()

    st.divider()
    view_settings(store)
    st.caption(f"App version {APP_VERSION}")


def view_settings(store):
    s = store.settings
    st.markdown("### ⏱ Prep times and priority colours")
    st.caption("The kitchen sorts orders by urgency: the ones closest to running over their time come "
               "first. Products whose category contains “Pizza” count as pizzas.")
    with st.form("settings_form"):
        c1, c2, c3 = st.columns(3)
        base = c1.number_input(SETTINGS_LABELS["base"], min_value=1, max_value=120, value=s["base"], step=1)
        extra = c2.number_input(SETTINGS_LABELS["extra"], min_value=0, max_value=60, value=s["extra"], step=1)
        margin = c3.number_input(SETTINGS_LABELS["margin"], min_value=1, max_value=120, value=s["margin"],
                                 step=1)
        submitted = st.form_submit_button("💾 Save times", type="primary")
    st.markdown(f"- **1 pizza:** {settings_ranges(s, 1)}\n"
                f"- **2 pizzas:** {settings_ranges(s, 2)}\n"
                f"- **3 pizzas:** {settings_ranges(s, 3)}")
    if submitted:
        saved = False
        try:
            store.save_settings({**s, "base": base, "extra": extra, "margin": margin})
            saved = True
        except Exception as e:  # noqa: BLE001
            st.error(f"Couldn't save the times: {friendly_error(e)}")
        if saved:
            st.session_state.flash = ("ok", "Times saved. All tablets use them straight away.")
            st.rerun()
    view_printer_settings(store)


def save_printer():
    on = bool(st.session_state.get("printer_on"))
    store = get_store()
    try:
        store.save_settings({**store.settings, "printer": 1 if on else 0})
    except Exception as e:  # noqa: BLE001
        st.session_state.flash = ("error", f"Couldn't save the printer setting: {friendly_error(e)}")
        return
    st.session_state.flash = ("ok", "Kitchen printer turned on." if on else "Kitchen printer turned off.")


def view_printer_settings(store):
    st.markdown("### 🖨 Kitchen printer")
    st.caption("After each payment the register shows a button that prints the order ticket "
               "(big order number, items, NO ingredients and notes) and cuts it.")
    st.session_state.printer_on = bool(store.settings.get("printer"))
    st.toggle("Use the kitchen printer", key="printer_on", on_change=save_printer)
    with st.expander("How to set it up on the register tablet"):
        st.markdown(
            "1. Turn the printer on and load 80 mm paper.\n"
            "2. On the register tablet: **Settings → Bluetooth** → pair the printer.\n"
            "3. Install **RawBT** from Google Play, open it and choose the printer "
            "(Bluetooth, ESC/POS, 80 mm). Print its test page.\n"
            "4. Turn on the switch above, take an order and tap **🖨 Send to kitchen printer**.")
        sample = {"num": 23, "hora": "19:42:00", "cliente": "Sam", "nota": "Extra crispy", "pago": PAY_CARD,
                  "total": 47.0, "items": [
                      {"qty": 1, "name": "Margarita Pizza (Large)", "without": ["Fresh basil"], "note": ""},
                      {"qty": 2, "name": "Truffle Mushroom (Small)", "without": [], "note": ""},
                      {"qty": 1, "name": "Coca-Cola", "without": [], "note": ""}]}
        st.link_button("🖨 Print a test ticket", print_url(sample))


# ---------- navegación ----------

VIEWS = {"register": "🧾 Register", "kitchen": "👨‍🍳 Kitchen", "pickup": "🛍️ Pickup",
         "customer": "🖥️ Customer screen", "menu": "📋 Menu"}


def on_nav():
    value = st.session_state.get("nav")
    if value is None:                     # se tocó la opción ya elegida: no cambiar
        st.session_state.nav = st.session_state.get("vista", "register")
    else:
        st.session_state.vista = value
        st.query_params["view"] = value


def main():
    st.set_page_config(page_title=APP_NAME, page_icon="🍕", layout="wide",
                       initial_sidebar_state="collapsed")
    st.markdown(CSS, unsafe_allow_html=True)
    pin_gate()

    try:
        store = get_store()
    except Exception as e:  # noqa: BLE001
        st.markdown(f'<p class="app-title">🍕 {APP_NAME}</p>', unsafe_allow_html=True)
        st.error(f"Couldn't connect to Google Sheets. {friendly_error(e)}")
        email = service_account_email()
        if email and (_status_code(e) in (403, 404) or type(e).__name__ == "SpreadsheetNotFound"):
            st.markdown("Share the Sheet as **Editor** with this email (tap it to copy):")
            st.code(email, language=None)
        st.button("Retry")
        st.stop()

    if "vista" not in st.session_state:
        v = clean_text(st.query_params.get("view") or st.query_params.get("vista") or "register")
        v = LEGACY_VIEWS.get(v, v)            # enlaces guardados con la versión en español
        st.session_state.vista = v if v in VIEWS else "register"
    if "nav" not in st.session_state:
        st.session_state.nav = st.session_state.vista
    sync_cart_from_widgets()
    vista = st.session_state.vista

    if vista not in FIXED_VIEWS:          # cocina y cliente no muestran el menú de arriba
        t1, t2 = st.columns([2, 3], vertical_alignment="center")
        with t1:
            show_logo(210)
        with t2:
            st.segmented_control("View", list(VIEWS), format_func=VIEWS.get, key="nav",
                                 on_change=on_nav, label_visibility="collapsed")

    flash = st.session_state.pop("flash", None)
    if flash:
        kind, msg = flash
        if kind == "ok":
            st.toast(msg, icon="✅")
        else:
            st.error(msg)

    if vista == "kitchen":
        view_cocina(store)
        lock_corner()
    elif vista == "pickup":
        view_pickup(store)
        lock_corner()
    elif vista == "customer":
        view_cliente(store)
        lock_corner()
    elif vista == "menu":
        sync_banner(store)
        view_menu(store)
    else:
        view_caja(store)


main()
