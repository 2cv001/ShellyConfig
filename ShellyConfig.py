# -*- coding: utf-8 -*-
# Copyright 2026 2cv001 - Licence Apache-2.0 (voir LICENSE)
#
# Programme expérimental, testé surtout sur mon installation. Avant de l'essayer, pensez à
# sauvegarder Jeedom et à noter les configurations des Shelly. Fourni sans garantie.
"""Configuration des appareils Shelly Gen2, Gen3 et Gen4 (prévu pour les Plug M Gen3),
et pilotage des Shelly de 1re génération (Shelly 1, 2.5 en relais ou en volet, Plug S).

Prise neuve : le script rejoint le Wi-Fi propre de la prise, la configure,
puis revient sur ton Wi-Fi.  Prise déjà installée : il la retrouve sur ton
réseau et permet de relire ou de modifier sa configuration.
Il faut Windows et Python 3.10 ou plus récent, sans aucune bibliothèque à ajouter.
"""
import base64
import calendar
import http.cookiejar
import functools
import hashlib
import hmac
import json
import os
import queue
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from xml.sax.saxutils import escape

import tkinter as tk
from tkinter import filedialog, font as tkfont, messagebox, simpledialog, ttk

IP_USINE = "192.168.33.1"


def ouvrir_navigateur(ip):
    """Ouvre la page de l'appareil dans le navigateur : https si le port 443 répond, sinon
    http (port par défaut). Le test se fait en tâche de fond (au plus 1 s)."""
    def ouvrir():
        try:
            socket.create_connection((ip, 443), timeout=1).close()
            url = f"https://{ip}/"
        except OSError:
            url = f"http://{ip}/"
        webbrowser.open(url)

    threading.Thread(target=ouvrir, daemon=True).start()


def lier_adresses(arbre, colonne):
    """Clic sur une adresse IP de la colonne (sans Ctrl ni Maj, qui servent à la sélection) :
    page de l'appareil dans le navigateur. Curseur en main au survol."""
    appui = {"cellule": None}

    def cellule(e):
        if arbre.identify_region(e.x, e.y) != "cell":
            return None
        ligne, col = arbre.identify_row(e.y), arbre.identify_column(e.x)
        if not ligne or arbre.column(col, "id") != colonne:
            return None
        ip = re.match(r"\d+\.\d+\.\d+\.\d+", arbre.set(ligne, colonne))
        return (ligne, ip.group(0)) if ip else None

    def survol(e):
        if getattr(arbre, "_glisse", None):  # titre de colonne en cours de déplacement
            return
        voulu = "hand2" if cellule(e) else ""
        if str(arbre.cget("cursor")) != voulu:
            arbre.configure(cursor=voulu)

    def appuyer(e):
        appui["cellule"] = cellule(e) if not e.state & 0x0005 else None

    def relacher(e):
        c, appui["cellule"] = appui["cellule"], None
        if c and c == cellule(e):
            ouvrir_navigateur(c[1])

    arbre.bind("<Motion>", survol, add="+")
    arbre.bind("<Leave>", lambda e: arbre.configure(cursor=""), add="+")
    arbre.bind("<Button-1>", appuyer, add="+")
    arbre.bind("<ButtonRelease-1>", relacher, add="+")


def choisir(parent, titre, texte, boutons):
    """Fenêtre de question dont les boutons disent ce qu'ils font.
    boutons : [(libellé, valeur)] ; rend la valeur choisie, ou None (fermée / Échap)."""
    d = tk.Toplevel(parent)
    d.title(titre)
    d.transient(parent)
    d.resizable(False, False)
    rep = {"v": None}
    cadre = ttk.Frame(d, padding=14)
    cadre.pack(fill="both")
    ttk.Label(cadre, text=texte, justify="left", wraplength=520).pack(anchor="w")
    b = ttk.Frame(cadre)
    b.pack(anchor="e", pady=(14, 0))

    def fin(v):
        rep["v"] = v
        d.destroy()

    for libelle, valeur in boutons:
        ttk.Button(b, text=libelle, command=lambda v=valeur: fin(v)).pack(side="left", padx=4)
    d.bind("<Escape>", lambda e: fin(None))
    d.grab_set()
    d.wait_window()
    return rep["v"]


def demander_secret(parent, titre, texte, initial="", boutons=("OK", "Annuler"), masque="•"):
    """Saisie masquée (mot de passe, clé), toujours au premier plan. Rend le texte saisi,
    ou None si Annuler. boutons : libellés (valider, renoncer) ; masque "" : texte visible."""
    d = tk.Toplevel(parent)
    d.title(titre)
    d.resizable(False, False)
    d.transient(parent)
    d.attributes("-topmost", True)
    c = ttk.Frame(d, padding=12)
    c.pack(fill="both")
    ttk.Label(c, text=texte, justify="left").pack(anchor="w")
    v = tk.StringVar(value=initial)
    e = ttk.Entry(c, textvariable=v, show=masque, width=40)
    e.pack(fill="x", pady=(6, 10))
    res = {"val": None}

    def ok(*_):
        res["val"] = v.get()
        d.destroy()

    b = ttk.Frame(c)
    b.pack(anchor="e")
    ttk.Button(b, text=boutons[0], command=ok, default="active").pack(side="left", padx=4)
    ttk.Button(b, text=boutons[1], command=d.destroy).pack(side="left")
    d.bind("<Return>", ok)
    d.bind("<Escape>", lambda *_: d.destroy())
    d.update_idletasks()
    x = parent.winfo_rootx() + (parent.winfo_width() - d.winfo_reqwidth()) // 2
    y = parent.winfo_rooty() + (parent.winfo_height() - d.winfo_reqheight()) // 3
    d.geometry(f"+{max(0, x)}+{max(0, y)}")
    d.lift()
    e.focus_force()
    e.select_range(0, "end")
    d.grab_set()
    parent.wait_window(d)
    return res["val"]


def selection_clavier(arbre):
    """Sélection de plusieurs lignes au clavier dans un tableau :
    Ctrl+↑/↓ ajoute la ligne voisine, Maj+↑/↓ étend depuis la ligne de départ,
    Ctrl+Espace ajoute ou retire la ligne courante, Ctrl+A sélectionne tout."""
    depart = {"ligne": None}

    def voisine(sens):
        lignes = arbre.get_children()
        if not lignes:
            return None
        courante = arbre.focus() or (arbre.selection() or (None,))[0]
        if courante not in lignes:
            return lignes[0]
        i = lignes.index(courante) + sens
        return lignes[i] if 0 <= i < len(lignes) else None

    def aller(ligne):
        arbre.focus(ligne)
        arbre.see(ligne)

    def ajouter(sens):
        ligne = voisine(sens)
        if ligne:
            if not arbre.selection() and arbre.focus():
                arbre.selection_add(arbre.focus())
            arbre.selection_add(ligne)
            aller(ligne)
        return "break"

    def etendre(sens):
        ligne = voisine(sens)
        if ligne:
            lignes = arbre.get_children()
            if depart["ligne"] not in lignes:
                depart["ligne"] = arbre.focus() or ligne
            a, b = sorted((lignes.index(depart["ligne"]), lignes.index(ligne)))
            arbre.selection_set(lignes[a:b + 1])
            aller(ligne)
        return "break"

    def basculer(_):
        ligne = arbre.focus()
        if ligne:
            arbre.selection_toggle(ligne)
        return "break"

    def simple(e):
        # flèche ou clic SANS Maj ni Ctrl : nouvelle ligne de départ pour Maj+flèches
        if not (e.state & 0x0005):
            depart["ligne"] = arbre.focus()

    arbre.bind("<Control-Up>", lambda e: ajouter(-1))
    arbre.bind("<Control-Down>", lambda e: ajouter(1))
    arbre.bind("<Shift-Up>", lambda e: etendre(-1))
    arbre.bind("<Shift-Down>", lambda e: etendre(1))
    arbre.bind("<Control-space>", basculer)
    arbre.bind("<Control-a>", lambda e: (arbre.selection_set(arbre.get_children()), "break")[1])
    for touche in ("<KeyRelease-Up>", "<KeyRelease-Down>", "<ButtonRelease-1>"):
        arbre.bind(touche, simple, add="+")
# Dossier des fichiers locaux : celui du programme, ou de l'exe s'il est compilé
# (__file__ y désigne un dossier temporaire, effacé à la fermeture)
DOSSIER = os.path.dirname(os.path.abspath(
    sys.executable if getattr(sys, "frozen", False) else __file__))
FICHIER_REGLAGES = os.path.join(DOSSIER, "shelly_reglages.json")
FICHIER_MODELE = os.path.join(DOSSIER, "shelly_modele.json")
PREFIXE_DEFAUT = "shellies/{nom}"  # {nom} est remplacé par le nom de la prise
# Sauvegardes des configurations (sans mots de passe), une par appareil, clé = adresse MAC
FICHIER_SAUVEGARDES = os.path.join(DOSSIER, "shelly_sauvegardes.json")
VERROU_SAUVEGARDES = threading.Lock()
# Réseaux mémorisés (« Mémoriser le réseau… »), du plus ancien au plus récent
FICHIER_RESEAUX = os.path.join(DOSSIER, "shelly_reseaux.json")
# Fabricants des cartes réseau (début de l'adresse MAC), liste publique de Wireshark,
# copiée en local et rafraîchie au plus une fois par mois
FICHIER_FABRICANTS = os.path.join(DOSSIER, "shelly_fabricants.txt")
URL_FABRICANTS = "https://www.wireshark.org/download/automated/data/manuf"


# --------------------------------------------------------------------------
# Bouton vers un autre programme (utilisé aussi par Chauffage)
# --------------------------------------------------------------------------
TITRE = "Configuration des appareils Shelly"  # de la fenêtre : Chauffage la cherche par ce titre
TITRE_CHAUFFAGE = "Chauffage"


def commande_pour(chemin):
    """Commande qui lance ce fichier ; un .py passe par Python, sans fenêtre noire."""
    if not chemin.lower().endswith((".py", ".pyw")):
        return f'"{chemin}"'
    python = "" if getattr(sys, "frozen", False) else os.path.join(
        os.path.dirname(sys.executable), "pythonw.exe")
    if not os.path.isfile(python):
        python = shutil.which("pyw") or shutil.which("pythonw") or "pythonw"
    return f'"{python}" "{chemin}"'


def autre_programme(memo, libelle):
    """{"libelle", "commande"} du réglage. La commande est vide tant qu'elle n'est pas choisie."""
    memo = memo if isinstance(memo, dict) else {}
    return {"libelle": memo.get("libelle") or libelle, "commande": memo.get("commande") or ""}


def montrer_fenetre(titre):
    """Met au premier plan la fenêtre Tkinter qui porte ce titre ; False s'il n'y en a pas."""
    import ctypes
    u = ctypes.windll.user32
    u.FindWindowW.argtypes, u.FindWindowW.restype = [ctypes.c_wchar_p] * 2, ctypes.c_void_p
    h = ctypes.c_void_p(u.FindWindowW("TkTopLevel", titre))
    if not h:
        return False
    if u.IsIconic(h):
        u.ShowWindow(h, 9)  # SW_RESTORE
    u.SetForegroundWindow(h)
    return True


def lancer_commande(commande):
    """Lance la commande sans l'attendre. Rend le processus ; OSError si elle est introuvable.
    Coffre ouvert : sa clé est donnée au programme par un tuyau (voir recevoir_cles)."""
    commande = os.path.expandvars(commande.strip())
    seul = commande.strip('"')
    if os.path.isfile(seul):  # un chemin sans rien d'autre, guillemets oubliés ou non
        commande = commande_pour(seul)
    fichiers = [x for x in re.findall(r'"([^"]+)"|(\S+)', commande) for x in x
                if x and os.path.isfile(x)]
    env = dict(os.environ)
    if getattr(sys, "frozen", False):  # ne pas passer les bibliothèques de l'exe à l'autre
        import ctypes
        ctypes.windll.kernel32.SetDllDirectoryW(None)
        for k in ("TCL_LIBRARY", "TK_LIBRARY"):
            env.pop(k, None)
        env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    env.pop(TUYAU, None)
    if coffre_ouvert():
        env[TUYAU] = "1"  # prévient seulement que la clé attend : elle n'est pas ici
    p = subprocess.Popen(
        commande, env=env, cwd=os.path.dirname(os.path.abspath(fichiers[-1])) if fichiers else None,
        stdin=subprocess.PIPE if coffre_ouvert() else subprocess.DEVNULL,
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        creationflags=subprocess.CREATE_NO_WINDOW | subprocess.CREATE_NEW_PROCESS_GROUP)
    if p.stdin:
        try:
            p.stdin.write(b"".join(_MAITRE["cles"]))
            p.stdin.close()
        except OSError:
            pass  # déjà arrêté : signalé par ouvrir_programme
    return p


class BoutonEntree:
    """Bouton de la barre, grisé comme une entrée de menu : entryconfigure(i, state=…),
    voir Appli._maj_actions."""
    def __init__(self, bouton):
        self.bouton = bouton

    def entryconfigure(self, _i, state):
        self.bouton.state(["disabled" if state == "disabled" else "!disabled"])


def ouvrir_programme(fenetre, bouton, autre, titre):
    """Clic sur le bouton : montre l'autre programme s'il est ouvert, sinon le lance."""
    if montrer_fenetre(titre):
        return

    def echec(texte):
        messagebox.showwarning(autre["libelle"], f"{autre['libelle']} ne s'est pas ouvert : "
                               f"{texte}\n\nCommande : {autre['commande']}\n\nElle se change "
                               "dans le menu Configuration.", parent=fenetre)
    try:
        p = lancer_commande(autre["commande"])
    except (OSError, ValueError) as e:
        echec(str(e))
        return
    bouton.state(["disabled"])  # le temps qu'il s'ouvre : pas deux fois

    def suite():
        bouton.state(["!disabled"])
        if p.poll():  # arrêté aussitôt, avec une erreur
            echec(f"il s'est arrêté aussitôt (code {p.returncode}).")
    fenetre.after(4000, suite)


def regler_programme(parent, autre, libelle, exemple):
    """Fenêtre de réglage du bouton ; exemple : nom d'un .py, montré dans l'aide. Rend {"libelle", "commande"}, ou None si on renonce."""
    f, res = tk.Toplevel(parent), []
    f.title("Bouton vers l'autre programme")
    f.transient(parent)
    f.resizable(False, False)
    v_libelle = tk.StringVar(master=f, value=autre["libelle"])
    v_commande = tk.StringVar(master=f, value=autre["commande"])
    corps = ttk.Frame(f, padding=16)
    corps.pack(fill="both")
    ttk.Label(corps, text="Texte du bouton :").grid(row=0, column=0, sticky="w", pady=4)
    e = ttk.Entry(corps, textvariable=v_libelle, width=30)
    e.grid(row=0, column=1, sticky="w", padx=8)
    ttk.Label(corps, text="Commande :").grid(row=1, column=0, sticky="w", pady=4)
    ttk.Entry(corps, textvariable=v_commande, width=95).grid(row=1, column=1, padx=8)

    def parcourir():
        x = filedialog.askopenfilename(
            parent=f, title="Programme à ouvrir",
            filetypes=[("Programmes", "*.py *.pyw *.exe *.bat"), ("Tous les fichiers", "*.*")])
        if x:
            v_commande.set(commande_pour(os.path.normpath(x)))

    ttk.Button(corps, text="Choisir un fichier…", command=parcourir).grid(row=1, column=2)
    ttk.Label(corps, foreground="gray", wraplength=640, justify="left", text=(
        f"Exemples :  pythonw \"C:\\Programmes\\{exemple}.py\"\n"
        f"ou  \"C:\\Programmes\\{exemple}.exe\"\n\n"
        "« Choisir un fichier » écrit la commande pour un .py comme pour un .exe. Tu peux aussi "
        "la taper en entier ; mets entre guillemets un chemin qui contient des espaces.\n"
        "Si l'autre programme est déjà ouvert, le bouton ramène sa fenêtre devant.\n\n"
        "⚠ Le programme lancé reçoit l'accès au coffre des mots de passe, pour ne pas redemander "
        "le mot de passe maître : n'indique ici que Chauffage ou ShellyConfig.")).grid(
        row=2, column=1, sticky="w", padx=8, pady=(6, 0))
    bas = ttk.Frame(corps)
    bas.grid(row=3, column=0, columnspan=3, sticky="ew", pady=(16, 0))

    def garder():
        res.append({"libelle": v_libelle.get().strip() or libelle,
                    "commande": v_commande.get().strip()})
        f.destroy()
    ttk.Button(bas, text="Enregistrer", command=garder).pack(side="left")
    ttk.Button(bas, text="Annuler", command=f.destroy).pack(side="right")
    f.bind("<Return>", lambda _: garder())
    f.bind("<Escape>", lambda _: f.destroy())
    f.geometry(f"+{parent.winfo_rootx() + 60}+{parent.winfo_rooty() + 60}")
    e.focus_set()
    f.grab_set()
    parent.wait_window(f)
    return res[0] if res else None


def nom_topic(nom):
    """Nom utilisable dans un topic MQTT : sans espaces, accents ni caractères spéciaux
    (« prise de test » → « prisedetest »)."""
    import unicodedata
    sans_accent = unicodedata.normalize("NFKD", nom or "").encode("ascii", "ignore").decode()
    return re.sub(r"[^A-Za-z0-9_.-]", "", sans_accent)


def blancs_en_trop(valeur):
    """« au début », « à la fin », « au début et à la fin » ; "" s'il n'y a pas de blanc en trop."""
    v = valeur if isinstance(valeur, str) else ""
    return " et ".join(x for x, oui in (("au début", v != v.lstrip()), ("à la fin", v != v.rstrip()))
                       if oui)


def prefixe_reel(prefixe, nom):
    return prefixe.replace("{nom}", nom_topic(nom))
ETATS_DEMARRAGE = {"Éteinte": "off", "Allumée": "on", "Comme avant la coupure": "restore_last",
                   "Selon l'interrupteur": "match_input"}
ETATS_GEN1 = {"off": "off", "on": "on", "restore_last": "last", "match_input": "switch"}
# Mode du bouton ou de l'interrupteur relié à l'entrée : texte → (Gen1 btn_type, Gen2 in_mode)
INCHANGE = "(ne pas changer)"
MODES_BOUTON = {
    INCHANGE: None,
    "Bouton-poussoir": ("momentary", "momentary"),
    "Interrupteur (chaque bascule inverse)": ("edge", "flip"),
    "Interrupteur (suit sa position)": ("toggle", "follow"),
    "Détaché (n'agit pas sur la sortie)": ("detached", "detached"),
}


def texte_bouton(valeur, gen):
    """Texte du formulaire pour un btn_type (Gen1) ou in_mode (Gen2), INCHANGE si inconnu."""
    for texte, modes in MODES_BOUTON.items():
        if modes and modes[0 if gen == 1 else 1] == valeur:
            return texte
    return INCHANGE


def texte_secondes(s):
    """1.0 → "1", 0.5 → "0.5" ; None → "" (inchangé)."""
    if s is None:
        return ""
    return f"{float(s):g}"


def lire_secondes(texte):
    """Champ « arrêt automatique » : "" → None (inchangé), sinon secondes (0 = jamais).
    ValueError si ce n'est pas un nombre positif."""
    texte = (texte or "").strip().replace(",", ".")
    if not texte:
        return None
    s = float(texte)
    if s < 0 or s != s:
        raise ValueError(texte)
    return s


DESACTIVE = "désactivé"
SEUILS_ROAMING = ("", "-65", "-70", "-75", "-80", DESACTIVE)


def lire_seuil(texte):
    """Champ « changer de point d'accès sous » : "" → None (inchangé), « désactivé » → False,
    sinon un seuil en dBm entre -90 et -50. ValueError sinon."""
    texte = (texte or "").strip().lower().replace("dbm", "").strip()
    if not texte:
        return None
    if texte in (DESACTIVE, "desactive", "non", "0"):
        return False
    n = int(float(texte.replace(",", ".")))
    if n > 0:
        n = -n  # « 70 » compris comme -70
    if not -90 <= n <= -50:
        raise ValueError(texte)
    return n


def regler_roaming_gen1(dev, active, seuil):
    """Gen1 : changement de point d'accès. Paramètres de /settings (ap_roaming_enabled,
    ap_roaming_threshold) ; surtout PAS /settings/ap_roaming, que le firmware comprend comme
    /settings/ap (Wi-Fi propre) et qui coupe le mode client. Vérifie la réponse."""
    rep = dev.get(requete("/settings", {"ap_roaming_enabled": "true" if active else "false",
                                        "ap_roaming_threshold": seuil}))
    roam, sta = rep.get("ap_roaming") or {}, rep.get("wifi_sta") or {}
    if bool(roam.get("enabled")) != bool(active) or (active and roam.get("threshold") != seuil):
        raise ErreurShelly(f"changement de point d'accès non pris en compte ({roam})")
    if sta and not sta.get("enabled"):
        raise ErreurShelly("ATTENTION : le mode client Wi-Fi est désactivé, l'appareil va "
                           "quitter la box")


def texte_seuil(active, seuil):
    return str(seuil) if active and seuil is not None else DESACTIVE


def a_garder(actuels, voulu):
    """Réglages différents d'une sortie à l'autre et champ resté sur la valeur de la 1re :
    on n'y touche pas."""
    return len(set(actuels)) > 1 and voulu == actuels[0]

# Prise modèle : parties de la configuration recopiées telles quelles.
# Le reste (Wi-Fi, cloud, nom, mots de passe) passe par le formulaire.
COMPOSANTS_MODELE = {
    "sys": "fuseau horaire, position, serveur d'heure, mode éco",
    "switch": "protections (puissance, tension, courant), arrêt/rallumage auto",
    "mqtt": "options MQTT (notifications, commandes, SSL)",
    "plugs_ui": "LED de la prise",
    "ble": "Bluetooth",
    "ws": "websocket sortant",
}
# libellés courts (récapitulatif, journal)
COMPOSANTS_COURTS = {"sys": "système", "switch": "sortie", "mqtt": "MQTT",
                     "plugs_ui": "LED", "ble": "Bluetooth", "ws": "websocket",
                     "input": "entrée", "cover": "volet", "wifi": "Wi-Fi", "knx": "KNX",
                     "matter": "Matter", "ui": "écran"}
NOMS_RPC = {"sys": "Sys", "switch": "Switch", "mqtt": "MQTT", "plugs_ui": "PLUGS_UI",
            "ble": "BLE", "ws": "WS"}
# Champs propres à chaque prise, ou déjà gérés par le formulaire
CHAMPS_EXCLUS = {
    "sys": {"device", "debug", "rpc_udp", "cfg_rev"},
    "switch": {"id", "name", "initial_state"},
    "mqtt": {"enable", "server", "user", "pass", "client_id", "topic_prefix"},
}


# --------------------------------------------------------------------------
# Sauvegardes des configurations
# --------------------------------------------------------------------------
SECRETS = re.compile(r"pass|^key$|token|secret", re.I)


def sans_secrets(x):
    """Copie sans aucun champ qui pourrait contenir un mot de passe ou une clé."""
    if isinstance(x, dict):
        return {k: sans_secrets(v) for k, v in x.items() if not SECRETS.search(str(k))}
    if isinstance(x, list):
        return [sans_secrets(v) for v in x]
    return x


MASQUE = "***"
SECRET_URL = re.compile(r"(://[^:/@\s\"']+:)[^@/\s\"']+(@)")
SECRET_PARAM = re.compile(r"((?:api_?key|token|password|passwd|pwd|pass|secret)\s*[=:]\s*"
                          r"[\"']?)[^&\s\"'#,;)]+", re.I)


def masquer_secrets(x):
    """Remplace par *** les mots de passe et clés écrits DANS des textes : utilisateur:mdp@
    d'une URL, apikey=…, token=…, password: … (actions, webhooks, scripts, KVS)."""
    if isinstance(x, dict):
        return {k: masquer_secrets(v) for k, v in x.items()}
    if isinstance(x, list):
        return [masquer_secrets(v) for v in x]
    if isinstance(x, str):
        return SECRET_PARAM.sub(r"\1" + MASQUE, SECRET_URL.sub(r"\1" + MASQUE + r"\2", x))
    return x


def contient_masque(x):
    return MASQUE in json.dumps(x, ensure_ascii=False)


def mac_de(texte):
    """Adresse MAC (12 chiffres hexadécimaux, majuscules) au bout d'un identifiant ou d'un
    nom de Wi-Fi Shelly, ou None."""
    m = re.search(r"([0-9A-Fa-f]{12})$", texte or "")
    return m.group(1).upper() if m else None


def lire_sauvegardes():
    with VERROU_SAUVEGARDES:
        try:
            with open(FICHIER_SAUVEGARDES, encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return {}


def ecrire_sauvegarde(mac, sauvegarde):
    with VERROU_SAUVEGARDES:
        try:
            with open(FICHIER_SAUVEGARDES, encoding="utf-8") as f:
                tout = json.load(f)
        except (OSError, ValueError):
            tout = {}
        tout[mac] = masquer_secrets(sans_secrets(sauvegarde))
        tmp = FICHIER_SAUVEGARDES + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(tout, f, ensure_ascii=False, indent=2)
        os.replace(tmp, FICHIER_SAUVEGARDES)


# --------------------------------------------------------------------------
# Réseaux mémorisés : {"date", "nom", "box" (équipements de la Livebox compris),
# "appareils": {MAC: {"nom", "nom_box", "modele", "ip", "reservee", "ap", "fw", "present",
# "shelly", "cols" (textes des colonnes de la liste principale ; pas dans les anciens)}}}
# --------------------------------------------------------------------------
def lire_reseaux():
    """Réseaux mémorisés ; ValueError si le fichier est abîmé (ne pas l'écraser alors)."""
    try:
        with open(FICHIER_RESEAUX, encoding="utf-8") as f:
            tout = json.load(f)
    except OSError:
        if os.path.exists(FICHIER_RESEAUX):
            raise
        return []
    if not isinstance(tout, list):
        raise ValueError("contenu inattendu")
    return tout


def ecrire_reseaux(tout):
    tmp = FICHIER_RESEAUX + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(tout, f, ensure_ascii=False, indent=1)
    os.replace(tmp, FICHIER_RESEAUX)


CHANGEMENTS_RESEAU = ("Nouveau", "Plus dans la liste", "Devenu absent", "Revenu", "Modifié",
                      "Inchangé")


def comparer_reseaux(avant, apres):
    """[(changement, MAC, état avant ou None, état après ou None, détail)], dans l'ordre de
    CHANGEMENTS_RESEAU. Si l'un des deux n'a pas les équipements de la Livebox, seuls les
    Shelly sont comparés."""
    a, b, res = avant["appareils"], apres["appareils"], []
    complets = avant.get("box") and apres.get("box")
    for mac in a.keys() | b.keys():
        x, y = a.get(mac), b.get(mac)
        if not complets and not any(z and z.get("shelly") for z in (x, y)):
            continue
        details = []
        if x is None or y is None:
            quoi = "Nouveau" if x is None else "Plus dans la liste"
            if not (x or y).get("present"):
                details.append("absent à ce moment-là")
        else:
            # un Shelly éteint n'est plus connu que par la box, sous un autre nom et un autre
            # modèle : ce n'est pas un changement
            meme = x.get("shelly") == y.get("shelly")
            champs = [("nom", "nom" if meme else "nom_box"), ("adresse", "ip"),
                      ("adresse réservée", "reservee"), ("point d'accès", "ap")]
            if meme:
                champs += [("modèle", "modele"), ("firmware", "fw")]
            for titre, k in champs:
                u, v = x.get(k) or "", y.get(k) or ""
                if k == "reservee":
                    if complets and u != v:
                        details.append(f"{titre} : {u or 'aucune'} → {v or 'aucune'}")
                elif u and v and u != v:
                    details.append(f"{titre} : {u} → {v}")
            quoi = ("Devenu absent" if x.get("present") and not y.get("present") else
                    "Revenu" if y.get("present") and not x.get("present") else
                    "Modifié" if details else "Inchangé")
        res.append((quoi, mac, x, y, " ; ".join(details)))
    return sorted(res, key=lambda r: (CHANGEMENTS_RESEAU.index(r[0]),
                                      ((r[3] or r[2]).get("nom") or "").casefold(), r[1]))


# --------------------------------------------------------------------------
# Dialogue avec une prise (API RPC des Gen2 et suivantes)
# --------------------------------------------------------------------------
class ErreurShelly(Exception):
    pass


def lire_shelly(ip, timeout=2.0):
    """Infos publiques de l'appareil (sans mot de passe)."""
    with urllib.request.urlopen(f"http://{ip}/shelly", timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))


class Shelly:
    def __init__(self, ip, mot_de_passe=""):
        self.ip = ip
        self.mdp = mot_de_passe
        self._n = 0

    def _post(self, corps, auth, timeout):
        req = urllib.request.Request(f"http://{self.ip}/rpc", data=corps,
                                     headers={"Content-Type": "application/json"})
        if auth:
            req.add_header("Authorization", auth)
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return json.loads(r.read().decode("utf-8"))

    @staticmethod
    def _erreur_http(methode, e):
        try:
            msg = json.loads(e.read().decode("utf-8"))["error"]["message"]
        except Exception:
            msg = f"HTTP {e.code}"
        return ErreurShelly(f"{methode} : {msg}")

    def rpc(self, methode, params=None, timeout=8):
        self._n += 1
        corps = json.dumps({"id": self._n, "method": methode,
                            "params": params or {}}).encode("utf-8")
        try:
            rep = self._post(corps, None, timeout)
        except urllib.error.HTTPError as e:
            if e.code != 401:
                raise self._erreur_http(methode, e)
            if not self.mdp:
                raise ErreurShelly("L'appareil est protégé : indique son mot de passe.")
            try:
                rep = self._post(corps, self._digest(e.headers.get("WWW-Authenticate", "")), timeout)
            except urllib.error.HTTPError as e2:
                if e2.code == 401:
                    raise ErreurShelly("Mot de passe refusé par l'appareil.")
                raise self._erreur_http(methode, e2)
        if "error" in rep:
            raise ErreurShelly(f"{methode} : {rep['error'].get('message', rep['error'])}")
        return rep.get("result") or {}

    def _digest(self, defi):
        champs = dict(re.findall(r'(\w+)="?([^",]*)"?', defi))
        realm, nonce = champs.get("realm", ""), champs.get("nonce", "")

        def h(s):
            return hashlib.sha256(s.encode("utf-8")).hexdigest()

        ha1, ha2 = h(f"admin:{realm}:{self.mdp}"), h("POST:/rpc")
        cnonce, nc = secrets.token_hex(8), "00000001"
        rep = h(f"{ha1}:{nonce}:{nc}:{cnonce}:auth:{ha2}")
        return (f'Digest username="admin", realm="{realm}", nonce="{nonce}", uri="/rpc", '
                f'algorithm=SHA-256, response="{rep}", qop=auth, nc={nc}, cnonce="{cnonce}"')

    def definir_mot_de_passe(self, nouveau, id_appareil):
        ha1 = hashlib.sha256(f"admin:{id_appareil}:{nouveau}".encode("utf-8")).hexdigest()
        self.rpc("Shelly.SetAuth", {"user": "admin", "realm": id_appareil, "ha1": ha1})
        self.mdp = nouveau


def attendre_prise(ip, delai):
    fin = time.time() + delai
    while time.time() < fin:
        try:
            return lire_shelly(ip, 2)
        except Exception:
            time.sleep(1.5)
    return None


# --------------------------------------------------------------------------
# Wi-Fi du PC (Windows, netsh)
# --------------------------------------------------------------------------
PROFIL_OUVERT = """<?xml version="1.0"?>
<WLANProfile xmlns="http://www.microsoft.com/networking/WLAN/profile/v1">
  <name>{nom}</name>
  <SSIDConfig><SSID><name>{nom}</name></SSID></SSIDConfig>
  <connectionType>ESS</connectionType>
  <connectionMode>manual</connectionMode>
  <MSM><security><authEncryption>
    <authentication>open</authentication><encryption>none</encryption><useOneX>false</useOneX>
  </authEncryption></security></MSM>
</WLANProfile>
"""


def mdp_wifi_windows(ssid):
    """Mot de passe que Windows utilise pour ce Wi-Fi (profil enregistré), ou None."""
    if not ssid:
        return None
    code, out = netsh("show", "profile", f"name={ssid}", "key=clear")
    m = re.search(r"^\s*(?:Contenu de la cl\S*|Key Content)\s*:\s*(.*?)\s*$", out, re.M)
    return m.group(1) if code == 0 and m else None


def netsh(*args):
    r = subprocess.run(["netsh", "wlan", *args], capture_output=True,
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    brut = (r.stdout or b"") + (r.stderr or b"")
    try:
        texte = brut.decode("utf-8")  # netsh répond en UTF-8 sur les Windows récents
    except UnicodeDecodeError:
        texte = brut.decode("oem", errors="replace")
    return r.returncode, texte


def wifi_actuel():
    _, out = netsh("show", "interfaces")
    m = re.search(r"^\s*SSID\s*:\s*(.+?)\s*$", out, re.M)
    return m.group(1) if m else None


def balayer_wifi():
    """Demande à la carte Wi-Fi un balayage frais (netsh ne rend que la liste en mémoire)."""
    import ctypes
    from ctypes import wintypes

    class GUID(ctypes.Structure):
        _fields_ = [("d1", wintypes.DWORD), ("d2", wintypes.WORD), ("d3", wintypes.WORD),
                    ("d4", ctypes.c_ubyte * 8)]

    class INFO(ctypes.Structure):
        _fields_ = [("guid", GUID), ("desc", wintypes.WCHAR * 256), ("etat", ctypes.c_int)]

    class LISTE(ctypes.Structure):
        _fields_ = [("n", wintypes.DWORD), ("i", wintypes.DWORD), ("info", INFO * 1)]

    try:
        api = ctypes.windll.wlanapi
        h, ver = wintypes.HANDLE(), wintypes.DWORD()
        if api.WlanOpenHandle(2, None, ctypes.byref(ver), ctypes.byref(h)):
            return
        pl = ctypes.POINTER(LISTE)()
        if not api.WlanEnumInterfaces(h, None, ctypes.byref(pl)):
            infos = ctypes.cast(ctypes.byref(pl.contents.info),
                                ctypes.POINTER(INFO * pl.contents.n)).contents
            for inf in infos:
                api.WlanScan(h, ctypes.byref(inf.guid), None, None, None)
            api.WlanFreeMemory(pl)
        api.WlanCloseHandle(h, None)
        time.sleep(4)
    except Exception:
        pass


def reseaux_shelly():
    balayer_wifi()
    fin = time.time() + 20  # pendant le balayage, Windows rend une liste vide
    while True:
        code, out = netsh("show", "networks")
        noms = re.findall(r"^\s*SSID\s+\d+\s*:\s*(.+?)\s*$", out, re.M)
        if noms or code != 0 or time.time() > fin:
            break
        time.sleep(2)
    return code, out, sorted({n for n in noms if n.lower().startswith("shelly")})


def connecter_reseau_ouvert(ssid):
    chemin = os.path.join(tempfile.gettempdir(), "shelly_profil_wifi.xml")
    with open(chemin, "w", encoding="utf-8") as f:
        f.write(PROFIL_OUVERT.format(nom=escape(ssid)))
    netsh("add", "profile", f"filename={chemin}", "user=current")
    os.remove(chemin)
    return netsh("connect", f"name={ssid}", f"ssid={ssid}")


def rejoindre_reseau_ouvert(ssid, log, essais=2, delai=20):
    """Connecte le PC au Wi-Fi ouvert d'un appareil neuf et vérifie qu'il y est vraiment
    (netsh rend la main avant la connexion, et échoue si le réseau n'est pas dans la liste
    en mémoire de Windows : balayage frais avant chaque essai). Rend le message de netsh
    du dernier essai, ou None si le PC est bien sur ce réseau."""
    texte = ""
    for n in range(essais):
        if n:
            log(f"  … nouvel essai de connexion à {ssid}")
        balayer_wifi()
        _, texte = connecter_reseau_ouvert(ssid)
        fin = time.time() + delai
        while time.time() < fin:
            if wifi_actuel() == ssid:
                return None
            time.sleep(1)
    return " ".join(texte.split()) or "pas de réponse"


def ip_locale():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))  # aucun paquet envoyé
        return s.getsockname()[0]
    finally:
        s.close()


def scanner_reseau():
    base = ip_locale().rsplit(".", 1)[0]

    def essai(i):
        ip = f"{base}.{i}"
        try:
            d = lire_shelly(ip, 0.8)
            return ip, d
        except Exception:
            return None

    with ThreadPoolExecutor(64) as ex:
        return base, [r for r in ex.map(essai, range(1, 255)) if r]


# --------------------------------------------------------------------------
# Appareils de 1re génération (Gen1 : Shelly 1, 2.5, Plug S…) : autre API
# --------------------------------------------------------------------------
NOMS_GEN1 = {"SHSW-1": "Shelly 1", "SHSW-PM": "Shelly 1PM", "SHSW-25": "Shelly 2.5",
             "SHSW-L": "Shelly 1L", "SHPLG-S": "Plug S (Gen1)", "SHPLG-1": "Plug (Gen1)",
             "SHPLG2-1": "Plug (Gen1)", "SHIX3-1": "Shelly i3", "SHDM-2": "Dimmer 2"}
SANS_MESURE_GEN1 = {"SHSW-1", "SHSW-L", "SHIX3-1"}  # pas de mesure de puissance


def version_courte(fw):
    """« 20230913-112234/v1.14.0-gcb84623 » (Gen1) → « 1.14.0 » ; « 2.2.0 » ne change pas."""
    m = re.search(r"/v?([0-9][^-/]*)", fw or "")
    return m.group(1) if m else (fw or "")


class EssaiGen1:
    """Gen1 « à blanc » (aperçu de « Envoyer vers ») : les lectures vont à l'appareil, les
    écritures (adresse avec « ? », redémarrage) sont seulement notées."""

    def __init__(self, dev):
        self.dev, self.ecrits = dev, []

    def __getattr__(self, nom):
        return getattr(self.dev, nom)

    def get(self, chemin, timeout=5):
        if "?" not in chemin and chemin not in ("/reboot", "/ota"):
            return self.dev.get(chemin, timeout=timeout)
        self.ecrits.append(chemin)
        if chemin.startswith("/settings?"):
            # réponse simulée : ce que l'appareil répondrait (vérifiée par certains réglages)
            se = dict(self.dev.get("/settings", timeout=timeout))
            q = urllib.parse.parse_qs(chemin.split("?", 1)[1])
            if "ap_roaming_enabled" in q:
                ancien = se.get("ap_roaming") or {}
                se["ap_roaming"] = {"enabled": q["ap_roaming_enabled"][0] == "true",
                                    "threshold": int(q.get("ap_roaming_threshold",
                                                           [ancien.get("threshold", -70)])[0])}
            return se
        return {}


class EssaiGen2:
    """Gen2+ « à blanc » : méthodes de lecture (Get…, List) envoyées, les autres notées."""

    def __init__(self, dev):
        self.dev, self.ecrits = dev, []

    def __getattr__(self, nom):
        return getattr(self.dev, nom)

    def rpc(self, methode, params=None, timeout=8):
        fin = methode.rsplit(".", 1)[-1]
        if fin.startswith("Get") or fin in ("List", "CheckForUpdate"):
            return self.dev.rpc(methode, params, timeout=timeout)
        self.ecrits.append(cle_envoi_gen2(methode, params))
        return {}


def cle_envoi_gen2(methode, params):
    return methode + " " + json.dumps(params, sort_keys=True, ensure_ascii=False)


class FiltreEnvoi:
    """Envoi réel limité aux réglages cochés dans le récapitulatif. carte : envoi -> libellé
    de sa ligne (calculée par la répétition à blanc) ; choix : libellés cochés. Un envoi
    absent de la carte (appareil changé depuis l'aperçu) n'est pas fait."""

    def _init_filtre(self, carte, choix, log):
        self.carte, self.choix, self.log_, self.envoyes = carte, choix, log, set()

    def permis(self, cle, montre):
        if cle not in self.carte:
            self.log_(f"  ! envoi imprévu (pas dans le récapitulatif), non fait : {montre}")
            return False
        libelle = self.carte[cle]
        if libelle is None or libelle in self.choix:
            self.envoyes.add(libelle)
            return True
        return False


class FiltreGen1(FiltreEnvoi, EssaiGen1):
    def __init__(self, dev, carte, choix, log):
        EssaiGen1.__init__(self, dev)
        self._init_filtre(carte, choix, log)

    def get(self, chemin, timeout=5):
        if "?" in chemin and self.permis(chemin, chemin.split("?")[0]):
            return self.dev.get(chemin, timeout=timeout)
        return EssaiGen1.get(self, chemin, timeout)


class FiltreGen2(FiltreEnvoi, EssaiGen2):
    def __init__(self, dev, carte, choix, log):
        EssaiGen2.__init__(self, dev)
        self._init_filtre(carte, choix, log)

    def rpc(self, methode, params=None, timeout=8):
        fin = methode.rsplit(".", 1)[-1]
        lecture = fin.startswith("Get") or fin in ("List", "CheckForUpdate")
        if not lecture and self.permis(cle_envoi_gen2(methode, params), methode):
            return self.dev.rpc(methode, params, timeout=timeout)
        return EssaiGen2.rpc(self, methode, params, timeout)


class Shelly1:
    """API HTTP des Gen1 (/status, /settings…), avec une authentification simple."""

    def __init__(self, ip, mot_de_passe="", user="admin"):
        self.ip, self.mdp, self.user = ip, mot_de_passe, user

    def get(self, chemin, timeout=5):
        req = urllib.request.Request(f"http://{self.ip}{chemin}")
        for essai in (1, 2):
            if essai == 2:
                if not self.mdp:
                    raise ErreurShelly("L'appareil est protégé : indique son mot de passe.")
                jeton = base64.b64encode(f"{self.user}:{self.mdp}".encode("utf-8")).decode()
                req.add_header("Authorization", "Basic " + jeton)
            try:
                with urllib.request.urlopen(req, timeout=timeout) as r:
                    return json.loads(r.read().decode("utf-8"))
            except urllib.error.HTTPError as e:
                if e.code != 401:
                    raise ErreurShelly(f"{chemin} : HTTP {e.code}")
        raise ErreurShelly("Mot de passe refusé par l'appareil.")


def forcer_maj_gen1(ip, mdp, genre, version, log):
    """Mise à jour forcée d'un Gen1 depuis archive.shelly-tools.de, quand la mise à jour
    normale échoue (les vieux firmwares n'arrivent pas à télécharger sur le serveur
    officiel). Le fichier n'est utilisé que s'il est identique au fichier officiel."""
    archive = f"http://archive.shelly-tools.de/version/v{version}/{genre}.zip"
    try:
        with urllib.request.urlopen("https://api.shelly.cloud/files/firmware", timeout=15) as r:
            officiel = (json.loads(r.read().decode("utf-8")).get("data") or {}).get(genre) or {}
        if version_courte(officiel.get("version")) != version:
            log(f"  ! la version officielle n'est pas {version} : mise à jour forcée annulée")
            return False
        empreintes = []
        for url in (officiel["url"], archive):
            with urllib.request.urlopen(url, timeout=60) as r:
                empreintes.append(hashlib.md5(r.read()).hexdigest())
    except Exception as e:
        log(f"  ! fichier de l'archive introuvable ou illisible ({e})")
        return False
    if empreintes[0] != empreintes[1]:
        log("  ✗ le fichier de l'archive diffère du fichier officiel : mise à jour forcée annulée")
        return False
    log(f"  … fichier de l'archive identique au fichier officiel : mise à jour forcée ({archive})")
    Shelly1(ip, mdp).get("/ota?url=" + archive)
    return True


# Formulaire : lignes à cocher -> champs du formulaire qu'elles envoient
LIGNES_VALEURS = {
    "nom": ("nom",), "mdp": ("mdp", "ancien_mdp"),
    "wifi": ("wifi_ssid", "wifi_mdp"), "roam": ("roam",),
    "demarrage": ("demarrage",), "bouton": ("bouton",), "auto_off": ("auto_off",),
    "mqtt_on": ("mqtt_on",), "mqtt_serveur": ("mqtt_hote", "mqtt_port"),
    "mqtt_user": ("mqtt_user",), "mqtt_mdp": ("mqtt_mdp",), "mqtt_prefixe": ("mqtt_prefixe",),
    "cloud": ("cloud_off",)}
LIGNES_MQTT = {"mqtt_on", "mqtt_serveur", "mqtt_user", "mqtt_mdp", "mqtt_prefixe"}
# lignes « actions » : la case est elle-même le réglage (pas de valeur à côté)
LIGNES_ACTIONS = ("couper_ap", "maj", "nom_livebox", "jeedom")
LIB_LIVEBOX, LIB_JEEDOM = "nom dans la Livebox", "équipement Jeedom"
LIB_DNS = "nom DNS (Livebox)"
AVIS_DNS = ("l'ancien nom DNS « {} » ne marchera plus : vérifie que rien ne l'utilise (Jeedom, "
            "scripts, MQTT, raccourcis…)")
DNS_INVALIDE = ("Nom DNS : seulement des lettres sans accent, des chiffres et des tirets (pas au "
                "début ni à la fin), 63 au plus, sans espace ni point.")
# lignes de l'équipement jMQTT -> libellé du récapitulatif ; écrites dans Jeedom, pas dans l'appareil
LIGNES_JEEDOM = {"jeedom_nom": "nom dans Jeedom", "jeedom_piece": "pièce dans Jeedom",
                 "jeedom_categorie": "catégorie dans Jeedom",
                 "jeedom_visible": "visible dans Jeedom"}
CATEGORIES_JEEDOM = {"light": "Lumière", "energy": "Énergie", "opening": "Ouvrant",
                     "heating": "Chauffage", "automatism": "Automatisme",
                     "multimedia": "Multimédia", "security": "Sécurité", "default": "Autre"}


# Tous les autres réglages d'un appareil : une ligne chacun, d'après l'appareil relu ou copié.
# Familles du formulaire (dans l'ordre d'affichage)
FAMILLES = ("Appareil", "Wi-Fi", "Sortie (relais)", "Protections", "Volet", "Entrées et boutons",
            "LED", "MQTT", "Bluetooth", "Autres protocoles", "Cloud", "Système", "Plannings",
            "Firmware", "Livebox", "Jeedom")
FAMILLES_GEN2 = {"sys": "Système", "switch": "Sortie (relais)", "cover": "Volet",
                 "input": "Entrées et boutons", "mqtt": "MQTT", "plugs_ui": "LED", "ui": "LED",
                 "ble": "Bluetooth", "ws": "Autres protocoles", "knx": "Autres protocoles",
                 "matter": "Autres protocoles", "wifi": "Wi-Fi"}
# champs jamais proposés : identité, lecture seule, ou déjà une ligne du formulaire
CHAMPS_CACHES = {
    "sys": {("device", "name"), ("device", "mac"), ("device", "fw_id"), ("device", "profile"),
            ("device", "addon_type"), ("ui_data",), ("cfg_rev",)},
    "switch": {("id",), ("initial_state",), ("in_mode",), ("auto_off",), ("auto_off_delay",)},
    "mqtt": {(c,) for c in CHAMPS_EXCLUS["mqtt"]},
}
LIBELLES_GEN2 = {
    "sys.device.eco_mode": "mode éco", "sys.device.discoverable": "visible sur le réseau",
    "sys.device.tls_check_cert_validity_time": "vérifier la date des certificats",
    "sys.device.enhanced_security": "sécurité renforcée",
    "sys.location.tz": "fuseau horaire", "sys.location.lat": "latitude",
    "sys.location.lon": "longitude", "sys.sntp.server": "serveur d'heure",
    "sys.debug.level": "débogage, niveau", "sys.debug.file_level": "débogage, niveau fichier",
    "sys.debug.mqtt.enable": "débogage par MQTT",
    "sys.debug.websocket.enable": "débogage par websocket",
    "sys.debug.udp.addr": "débogage par UDP, adresse",
    "sys.debug.file_log.enable": "débogage dans un fichier",
    "sys.rpc_udp.dst_addr": "RPC par UDP, destination",
    "sys.rpc_udp.listen_port": "RPC par UDP, port",
    "switch.name": "nom de la sortie", "switch.in_locked": "entrée verrouillée",
    "switch.auto_on": "rallumage automatique", "switch.auto_on_delay": "rallumage après (s)",
    "switch.power_limit": "puissance maximale (W)",
    "switch.voltage_limit": "tension maximale (V)",
    "switch.undervoltage_limit": "tension minimale (V)",
    "switch.current_limit": "courant maximal (A)",
    "switch.autorecover_voltage_errors": "rallumer après défaut de tension",
    "switch.reverse": "mesure inversée",
    "switch.power_restore_delay_enable": "retour du courant retardé",
    "switch.power_restore_delay": "retard au retour du courant (s)",
    "switch.counts.enable": "compteur de cycles",
    "switch.counts.power_thr": "compteur, seuil (W)",
    "input.name": "nom de l'entrée", "input.type": "type d'entrée", "input.enable": "active",
    "input.invert": "inversée", "input.factory_reset": "remise à zéro par l'entrée",
    "cover.name": "nom du volet", "cover.in_mode": "mode des entrées",
    "cover.initial_state": "au retour du courant", "cover.maxtime_open": "durée d'ouverture (s)",
    "cover.maxtime_close": "durée de fermeture (s)", "cover.swap_inputs": "entrées échangées",
    "cover.invert_directions": "sens inversé", "cover.power_limit": "puissance maximale (W)",
    "cover.voltage_limit": "tension maximale (V)",
    "cover.undervoltage_limit": "tension minimale (V)",
    "cover.current_limit": "courant maximal (A)",
    "mqtt.ssl_ca": "chiffrement (mqtts)", "mqtt.rpc_ntf": "notifications RPC",
    "mqtt.status_ntf": "état publié à chaque changement",
    "mqtt.use_client_cert": "certificat client", "mqtt.enable_rpc": "commandes RPC",
    "mqtt.enable_control": "commandes simples (command)",
    "plugs_ui.leds.mode": "LED, mode",
    "plugs_ui.leds.colors.switch.on.rgb": "LED allumée, couleur",
    "plugs_ui.leds.colors.switch.on.brightness": "LED allumée, luminosité",
    "plugs_ui.leds.colors.switch.off.rgb": "LED éteinte, couleur",
    "plugs_ui.leds.colors.switch.off.brightness": "LED éteinte, luminosité",
    "plugs_ui.leds.colors.power.brightness": "LED puissance, luminosité",
    "plugs_ui.leds.night_mode.enable": "mode nuit",
    "plugs_ui.leds.night_mode.brightness": "mode nuit, luminosité",
    "plugs_ui.leds.night_mode.active_between": "mode nuit, heures",
    "plugs_ui.controls.switch.in_mode": "bouton de la prise",
    "ble.enable": "Bluetooth actif", "ble.rpc.enable": "commandes RPC par Bluetooth",
    "ws.enable": "websocket sortant", "ws.server": "websocket, serveur",
    "ws.ssl_ca": "websocket, certificat",
    "knx.enable": "KNX", "knx.ia": "KNX, adresse", "knx.routing.addr": "KNX, routage",
    "matter.enable": "Matter",
    "wifi.ap.enable": "Wi-Fi propre de l'appareil",
    "wifi.ap.range_extender.enable": "répéteur Wi-Fi",
    "wifi.roam.interval": "recherche d'accès toutes les (s)",
}
# valeurs proposées (la liste reste modifiable à la main)
CHOIX_GEN2 = {"plugs_ui.leds.mode": ("switch", "power", "off"),
              "plugs_ui.controls.switch.in_mode": ("momentary", "detached"),
              "input.type": ("switch", "button"),
              "mqtt.ssl_ca": ("", "*", "ca.pem", "user_ca.pem"),
              "cover.initial_state": ("open", "closed", "stopped")}
PROTECTIONS = re.compile(r"_limit$|^max_power$|^autorecover_")


# Explications montrées au survol d'une ligne du formulaire, d'après la documentation Shelly
# (shelly-api-docs.shelly.cloud). Lignes fixes :
AIDES_LIGNES = {
    "nom": "Nom de l'appareil, montré dans son interface web. Avec le préfixe « {nom} », il sert "
           "aussi aux topics MQTT.",
    "mdp": "Protège la page web et les commandes de l'appareil. L'utilisateur est toujours "
           "« admin ». Un Shelly ne laisse jamais relire son mot de passe.",
    "ancien_mdp": "Seulement si l'appareil a déjà un mot de passe différent de celui-ci.",
    "wifi": "Réseau Wi-Fi auquel l'appareil se connecte. En cas d'erreur, il devient injoignable "
            "par le réseau.",
    "wifi_mdp": "Mot de passe du réseau de la maison (pas celui de l'appareil).",
    "roam": "Quand le signal descend sous ce seuil, l'appareil cherche un point d'accès plus "
            "proche (box ou répéteur). -80 par défaut chez Shelly ; plus le chiffre est proche "
            "de 0, plus il change tôt.",
    "couper_ap": "Un Shelly neuf diffuse son propre réseau Wi-Fi, ouvert à tous. À couper une "
                 "fois qu'il est sur le réseau de la maison.",
    "demarrage": "État de la sortie quand le courant revient après une coupure.\n"
                 "• Comme avant la coupure : reprend son dernier état\n"
                 "• Selon l'interrupteur : suit la position de l'interrupteur câblé",
    "bouton": "Ce qui est câblé sur l'entrée.\n"
              "• Bouton-poussoir : chaque appui inverse la sortie\n"
              "• Chaque bascule inverse : interrupteur ordinaire, va-et-vient\n"
              "• Suit sa position : interrupteur fermé = allumé\n"
              "• Détaché : l'entrée n'agit pas sur la sortie",
    "auto_off": "Éteint la sortie ce nombre de secondes après chaque allumage, quelle que soit "
                "la façon dont elle a été allumée.",
    "mqtt_on": "Lien avec le broker MQTT, dont Jeedom (jMQTT) a besoin. Sur un Gen1, activer "
               "MQTT coupe le cloud Shelly.",
    "mqtt_serveur": "Adresse du broker MQTT (la machine qui relie les appareils à Jeedom).",
    "mqtt_port": "1883 d'habitude (sans chiffrement), 8883 avec chiffrement (pas sur un Gen1).",
    "mqtt_user": "Compte du broker MQTT, pas celui de l'appareil.",
    "mqtt_mdp": "Mot de passe du compte du broker MQTT. Un Shelly ne le laisse jamais relire.",
    "mqtt_prefixe": "Début des topics de l'appareil. « {nom} » est remplacé par son nom. Deux "
                    "appareils ne doivent jamais avoir le même. Le changer oblige à corriger "
                    "les équipements Jeedom.",
    "cloud": "Accès par l'application et les serveurs de Shelly, hors de la maison. Pas utile à "
             "Jeedom.",
    "maj": "Installe la dernière version stable du firmware, téléchargée chez Shelly. "
           "L'appareil redémarre.",
    "nom_livebox": "Nom sous lequel la Livebox montre l'appareil dans la liste du réseau.",
    "dns": "Nom qui remplace l'adresse IP sur le réseau de la maison (avec ou sans .home). Il est "
           "retenu par la Livebox : l'appareil lui-même ne reçoit rien.",
    "jeedom_nom": "Nom de l'équipement jMQTT de cet appareil. Par défaut, celui du Shelly. Les "
                  "scénarios suivent : Jeedom retient ses commandes par leur numéro.",
    "jeedom_piece": "Objet parent de l'équipement dans Jeedom (la colonne « Pièce »).",
    "jeedom_categorie": "Catégorie de l'équipement dans Jeedom : couleur et filtre du Dashboard.",
    "jeedom_visible": "Équipement montré ou non sur le Dashboard de Jeedom. Caché, il marche "
                      "toujours.",
    "jeedom": "Ouvre la fenêtre qui crée ou complète l'équipement jMQTT de cet appareil. Rien "
              "n'est écrit dans Jeedom sans confirmation.",
    "plannings": "Allumages et extinctions programmés dans l'appareil lui-même : ils marchent "
                 "sans Jeedom ni réseau, tant que l'appareil a l'heure.",
}
_COULEUR = ("Rouge, vert, bleu, chacun de 0 à 100. Exemples : [0, 100, 0] vert, [100, 0, 0] "
            "rouge, [100, 100, 100] blanc. Sert quand « LED, mode » est sur switch.")
_CERTIFICAT = ("Chiffrement de la connexion.\n• vide : sans chiffrement\n• * : chiffré, sans "
               "vérifier le certificat\n• ca.pem : vérifié avec les autorités connues de "
               "l'appareil\n• user_ca.pem : vérifié avec ton propre certificat")
_PUISSANCE = "Au-delà de cette puissance, l'appareil se coupe par sécurité."
_COURANT = "Au-delà de ce courant, l'appareil se coupe par sécurité."
_TENSION_MAX = "Au-delà de cette tension du secteur, l'appareil se coupe par sécurité."
_TENSION_MIN = "Sous cette tension du secteur, l'appareil se coupe par sécurité. 0 = jamais."
_DUREE_VOLET = ("Durée maximale du mouvement : le moteur est coupé au bout de ce temps. Prévoir un "
                "peu plus que la course complète.")
AIDES_GEN2 = {
    "sys.device.eco_mode": "Consomme un peu moins, mais répond plus lentement. Réglage encore "
                           "expérimental d'après Shelly.",
    "sys.device.discoverable": "Non : l'appareil n'apparaît plus dans les « appareils "
                               "découverts » de l'application Shelly.",
    "sys.device.tls_check_cert_validity_time":
        "Vérifie la date des certificats des serveurs contactés. À laisser sur oui, sauf si "
        "l'appareil n'arrive pas à se mettre à l'heure.",
    "sys.device.enhanced_security":
        "ATTENTION, sans retour : une fois activé, seule une remise à zéro d'usine le désactive. "
        "Impose des protections en plus, dont les connexions HTTPS.",
    "sys.location.tz": "Sert à l'heure des plannings. Exemple : Europe/Paris.",
    "sys.location.lat": "Position de la maison, en degrés : sert au lever et au coucher du "
                        "soleil dans les plannings.",
    "sys.location.lon": "Position de la maison, en degrés : sert au lever et au coucher du "
                        "soleil dans les plannings.",
    "sys.sntp.server": "Serveur qui donne l'heure à l'appareil. Sans heure, les plannings ne "
                       "marchent pas.",
    "sys.debug.level": "Quantité de détails dans le journal technique de l'appareil.",
    "sys.debug.file_level": "Quantité de détails dans le journal gardé en fichier.",
    "sys.debug.mqtt.enable": "Envoie le journal technique de l'appareil au broker MQTT. "
                             "Seulement pour chercher une panne.",
    "sys.debug.websocket.enable": "Permet de suivre le journal technique dans la page web de "
                                  "l'appareil. Seulement pour chercher une panne.",
    "sys.debug.udp.addr": "Adresse (ip:port) qui reçoit le journal technique. Vide = désactivé.",
    "sys.debug.file_log.enable": "Garde le journal technique dans la mémoire de l'appareil. "
                                 "Seulement pour chercher une panne.",
    "sys.rpc_udp.dst_addr": "Adresse (ip:port) à laquelle l'appareil envoie ses notifications "
                            "par UDP. Pas utile à Jeedom.",
    "sys.rpc_udp.listen_port": "Port UDP sur lequel l'appareil écoute des commandes. Vide = "
                               "désactivé. Pris en compte après redémarrage.",
    "sys.device.sys_btn_toggle": "Le bouton de l'appareil allume et éteint les sorties.",
    "switch.name": "Nom de cette sortie, montré dans l'interface web.",
    "switch.in_locked": "Oui : les interrupteurs et boutons câblés ne font plus rien.",
    "switch.auto_on": "Rallume la sortie un moment après chaque extinction (délai à la ligne "
                      "suivante). Attention aux appareils qui doivent rester éteints.",
    "switch.auto_on_delay": "Secondes entre l'extinction et le rallumage automatique.",
    "switch.power_limit": _PUISSANCE, "switch.current_limit": _COURANT,
    "switch.voltage_limit": _TENSION_MAX, "switch.undervoltage_limit": _TENSION_MIN,
    "switch.autorecover_voltage_errors":
        "Oui : la sortie reprend son état quand la tension du secteur redevient normale. Non : "
        "elle reste éteinte.",
    "switch.reverse": "Inverse le sens de mesure de l'énergie (consommée / produite), par "
                      "exemple pour des panneaux solaires. Pris en compte après redémarrage.",
    "switch.power_restore_delay_enable":
        "Après une vraie coupure de courant, attend avant de rallumer : évite que tous les "
        "appareils démarrent ensemble. Un ordre (bouton, Jeedom…) annule l'attente.",
    "switch.power_restore_delay": "Durée de cette attente, de 1 à 600 secondes (60 par défaut).",
    "switch.counts.enable": "Compte les allumages de la sortie.",
    "switch.counts.power_thr": "Compte aussi les fois où la puissance dépasse ce seuil "
                               "(100 W par défaut).",
    "input.name": "Nom de cette entrée, montré dans l'interface web.",
    "input.type": "Ce qui est câblé sur l'entrée.\n• switch : interrupteur, garde sa position\n"
                  "• button : bouton-poussoir\nÀ accorder avec « Bouton / interrupteur ».",
    "input.enable": "Non : l'entrée est ignorée, l'interrupteur câblé ne fait plus rien.",
    "input.invert": "Inverse ouvert et fermé. Il faut ensuite basculer une fois l'interrupteur.",
    "input.factory_reset": "Permet de remettre l'appareil à zéro avec l'interrupteur câblé. "
                           "Utile pour un module encastré, dont le bouton est inaccessible.",
    "cover.name": "Nom du volet, montré dans l'interface web.",
    "cover.in_mode": "• single : un seul bouton (ouvrir, arrêt, fermer, arrêt…)\n• dual : un "
                     "bouton pour ouvrir, un pour fermer\n• detached : les boutons câblés ne "
                     "commandent pas le volet",
    "cover.in_locked": "Oui : les boutons câblés ne font plus rien.",
    "cover.initial_state": "Ce que fait le volet quand le courant revient.\n• open : s'ouvre\n"
                           "• closed : se ferme\n• stopped : ne bouge pas",
    "cover.maxtime_open": _DUREE_VOLET, "cover.maxtime_close": _DUREE_VOLET,
    "cover.swap_inputs": "Échange le rôle des deux boutons câblés (ouvrir / fermer).",
    "cover.invert_directions": "À changer si le volet descend quand on demande de l'ouvrir. Pris "
                               "en compte après redémarrage.",
    "cover.maintenance_mode": "Oui : le volet ne répond plus à aucun ordre, le temps de "
                              "travailler dessus.",
    "cover.power_limit": _PUISSANCE, "cover.current_limit": _COURANT,
    "cover.voltage_limit": _TENSION_MAX, "cover.undervoltage_limit": _TENSION_MIN,
    "cover.motor.idle_power_thr": "Sous cette puissance (W), le moteur est considéré comme "
                                  "arrêté (fin de course).",
    "cover.motor.idle_confirm_period": "Secondes d'attente avant de confirmer que le moteur est "
                                       "arrêté.",
    "cover.obstruction_detection.enable": "Arrête le volet s'il force contre un obstacle.",
    "cover.obstruction_detection.direction": "Sens surveillé : open (ouverture), close "
                                             "(fermeture), both (les deux).",
    "cover.obstruction_detection.action": "Devant un obstacle : stop (s'arrête) ou reverse "
                                          "(s'arrête puis repart dans l'autre sens).",
    "cover.obstruction_detection.power_thr": "Puissance (W) au-delà de laquelle le volet est "
                                             "considéré comme bloqué. Le calibrage la règle "
                                             "tout seul.",
    "cover.obstruction_detection.holdoff": "Secondes après le départ avant de surveiller : le "
                                           "moteur force toujours un peu au démarrage.",
    "cover.safety_switch.enable": "Utilise la deuxième entrée comme contact de sécurité "
                                  "(seulement avec le mode single).",
    "mqtt.ssl_ca": _CERTIFICAT,
    "mqtt.rpc_ntf": "Publie chaque changement sur « préfixe/events/rpc ». À laisser sur oui : "
                    "les équipements Jeedom s'en servent.",
    "mqtt.status_ntf": "Publie aussi l'état complet sur « préfixe/status/… » à chaque changement "
                       "important. Non par défaut.",
    "mqtt.use_client_cert": "Connexion chiffrée avec un certificat propre à l'appareil. Non par "
                            "défaut.",
    "mqtt.enable_rpc": "Permet d'envoyer des ordres complets à l'appareil par MQTT "
                       "(« préfixe/rpc »).",
    "mqtt.enable_control": "Permet de commander l'appareil par MQTT (« préfixe/command/… »). Sur "
                           "non, les boutons Jeedom n'ont plus d'effet. Oui par défaut.",
    "plugs_ui.leds.mode": "Ce que montre l'anneau lumineux.\n• power : couleur selon la "
                          "consommation\n• switch : une couleur allumée, une autre éteinte\n"
                          "• off : éteint",
    "plugs_ui.leds.colors.switch.on.rgb": _COULEUR,
    "plugs_ui.leds.colors.switch.off.rgb": _COULEUR,
    "plugs_ui.leds.colors.switch.on.brightness": "De 0 à 100, quand la prise est allumée.",
    "plugs_ui.leds.colors.switch.off.brightness": "De 0 à 100, quand la prise est éteinte.",
    "plugs_ui.leds.colors.power.brightness": "De 0 à 100, quand « LED, mode » est sur power.",
    "plugs_ui.leds.night_mode.enable": "Baisse la lumière de l'anneau aux heures indiquées plus "
                                       "bas.",
    "plugs_ui.leds.night_mode.brightness": "De 0 à 100, pendant le mode nuit. 0 = éteint.",
    "plugs_ui.leds.night_mode.active_between":
        "Début et fin du mode nuit. Exemple : [\"22:00\", \"06:00\"]",
    "plugs_ui.controls.switch.in_mode": "• momentary : le bouton de la prise l'allume et "
                                        "l'éteint\n• detached : le bouton n'agit plus sur la "
                                        "prise",
    "ble.enable": "Bluetooth de l'appareil : sert à l'application Shelly et aux capteurs "
                  "Shelly BLU. N'existe plus à partir du firmware 2.0.",
    "ble.rpc.enable": "Permet de commander et régler l'appareil par Bluetooth. Pas utile à "
                      "Jeedom.",
    "ws.enable": "L'appareil se connecte de lui-même à un serveur websocket (Home Assistant par "
                 "exemple). Pas utile à Jeedom.",
    "ws.server": "Adresse de ce serveur : ws://… ou wss://… (chiffré).",
    "ws.ssl_ca": _CERTIFICAT,
    "knx.enable": "Lien avec une installation domotique KNX. À laisser sur non sans KNX.",
    "knx.ia": "Adresse de l'appareil dans l'installation KNX.",
    "knx.routing.addr": "Adresse réseau utilisée pour KNX.",
    "matter.enable": "Standard Matter, pour Apple Maison, Google Home, Alexa… Pas utile à "
                     "Jeedom.",
    "wifi.ap.enable": "Réseau Wi-Fi diffusé par l'appareil lui-même. Utile seulement pour le "
                      "configurer ; à laisser coupé ensuite.",
    "wifi.ap.range_extender.enable": "D'autres appareils peuvent se connecter au réseau de la "
                                     "maison en passant par celui-ci.",
    "wifi.roam.interval": "Secondes entre deux recherches d'un meilleur point d'accès (60 par "
                          "défaut). 0 = ne cherche jamais.",
}
_QUAND = ("\n• disabled : jamais\n• while_opening : pendant l'ouverture\n• while_closing : pendant "
          "la fermeture\n• while_moving : dans les deux sens")
AIDES_GEN1 = {
    "led_status_disable": "Oui : éteint la LED qui montre l'état du réseau.",
    "led_power_disable": "Oui : éteint la LED qui montre si la prise est allumée.",
    "max_power": _PUISSANCE,
    "longpush_time": "Durée d'appui, de 1 à 5000 ms, à partir de laquelle un appui est « long ».",
    "factory_reset_from_switch":
        "Remet l'appareil à zéro en basculant 5 fois l'interrupteur câblé dans la minute qui "
        "suit la mise sous tension. À garder sur oui pour un module encastré.",
    "discoverable": "Non : l'appareil n'apparaît plus dans les « appareils découverts » de "
                    "l'application Shelly.",
    "eco_mode_enabled": "Consomme un peu moins, mais répond un peu plus lentement.",
    "tzautodetect": "L'appareil trouve seul son fuseau horaire et sa position. Mettre non pour "
                    "les choisir soi-même.",
    "timezone": "Sert à l'heure des plannings. Exemple : Europe/Paris. Demande « fuseau horaire "
                "automatique » sur non.",
    "lat": "Position de la maison, en degrés : sert au lever et au coucher du soleil. Demande "
           "« fuseau horaire automatique » sur non.",
    "lng": "Position de la maison, en degrés : sert au lever et au coucher du soleil. Demande "
           "« fuseau horaire automatique » sur non.",
    "tz_utc_offset": "Décalage avec l'heure universelle. 3600 = une heure (France en hiver).",
    "tz_dst": "Oui pendant l'heure d'été.",
    "tz_dst_auto": "Passe seul à l'heure d'été et à l'heure d'hiver.",
    "pon_wifi_reset": "Oui : des coupures de courant rapprochées remettent l'appareil sur son "
                      "propre Wi-Fi (utile s'il est injoignable). Ce n'est pas une remise à zéro. "
                      "Risque : des microcoupures peuvent le déclencher.",
    "debug_enable": "Garde un journal technique dans l'appareil. Seulement pour chercher une "
                    "panne.",
    "allow_cross_origin": "Permet à d'autres pages web de commander l'appareil depuis le "
                          "navigateur (CORS). À laisser sur non.",
    "sntp.server": "Serveur qui donne l'heure à l'appareil. Vide = plus d'heure, donc plus de "
                   "plannings. Pris en compte après redémarrage.",
    "mqtt.clean_session": "Oui (conseillé) : le broker oublie les commandes envoyées pendant que "
                          "l'appareil était coupé.\nNon : elles peuvent s'exécuter à son "
                          "retour, parfois bien plus tard.",
    "mqtt.retain": "Le broker garde le dernier message de chaque topic et le donne à ceux qui se "
                   "connectent ensuite. Shelly déconseille de l'activer.",
    "mqtt.qos": "Garantie d'arrivée des messages : 0 = envoyé une fois, 1 = au moins une fois, "
                "2 = exactement une fois.",
    "mqtt.max_qos": "Garantie d'arrivée la plus haute utilisée : 0 = envoyé une fois, 1 = au "
                    "moins une fois, 2 = exactement une fois.",
    "mqtt.keep_alive": "Secondes sans nouvelles au bout desquelles le broker considère "
                       "l'appareil comme déconnecté.",
    "mqtt.update_period": "L'appareil republie tout son état toutes les … secondes (30 par "
                          "défaut). 0 = seulement quand quelque chose change.",
    "mqtt.reconnect_timeout_max": "Attente la plus longue entre deux essais de reconnexion au "
                                  "broker.",
    "mqtt.reconnect_timeout_min": "Attente la plus courte entre deux essais de reconnexion au "
                                  "broker.",
    "coiot.enabled": "Protocole local de Shelly, utilisé par exemple par Home Assistant. Pas "
                     "utile à Jeedom avec MQTT.",
    "coiot.update_period": "Secondes entre deux envois d'état par CoIoT (15 au minimum).",
    "coiot.peer": "Adresse (ip:port) qui reçoit ces messages. Vide = tout le réseau.",
    "name": "Nom de cette sortie, montré dans l'interface web.",
    "appliance_type": "Texte libre qui dit ce qui est branché (lampe, chauffe-eau…). Ne change "
                      "rien au fonctionnement.",
    "btn_reverse": "Inverse ouvert et fermé sur l'entrée câblée.",
    "auto_on": "Rallume la sortie ce nombre de secondes après chaque extinction. 0 = jamais. "
               "Attention aux appareils qui doivent rester éteints.",
    "schedule": "Active les plannings enregistrés dans l'appareil.",
    "schedule_rules": "Liste des plannings : heure, jours (de 0 à 6), action. Exemple : "
                      "[\"0730-0123456-on\"] allume à 7 h 30 tous les jours.",
    "maxtime": _DUREE_VOLET, "maxtime_open": _DUREE_VOLET, "maxtime_close": _DUREE_VOLET,
    "default_state": "Ce que fait le volet quand le courant revient.\n• stop : ne bouge pas\n"
                     "• open : s'ouvre\n• close : se ferme",
    "swap": "Échange ouverture et fermeture : à changer si le volet descend quand on demande de "
            "l'ouvrir.",
    "swap_inputs": "Échange le rôle des deux boutons câblés.",
    "input_mode": "• openclose : un bouton pour ouvrir, un pour fermer\n• onebutton : un seul "
                  "bouton (ouvrir, arrêt, fermer, arrêt…)",
    "button_type": "Ce qui est câblé.\n• momentary : bouton-poussoir\n• toggle : interrupteur\n"
                   "• detached : les boutons ne commandent pas le volet",
    "safety_switch": "Contact de sécurité câblé sur la deuxième entrée. Seulement avec un seul "
                     "bouton (onebutton).",
    "safety_mode": "Quand le contact de sécurité est surveillé." + _QUAND,
    "safety_action": "Quand le contact de sécurité se déclenche.\n• stop : s'arrête\n• pause : "
                     "s'arrête, puis reprend\n• reverse : repart dans l'autre sens",
    "safety_allowed_on_trigger": "Ordres encore acceptés tant que le contact de sécurité est "
                                 "déclenché : none (aucun), open, close, all (tous).",
    "off_power": "Sous cette puissance (W), le moteur est considéré comme arrêté par sa fin de "
                 "course.",
    "obstacle_mode": "Quand l'appareil surveille si le volet force contre un obstacle." + _QUAND,
    "obstacle_action": "Devant un obstacle : stop (s'arrête) ou reverse (repart dans l'autre "
                       "sens).",
    "obstacle_power": "Puissance (W) au-delà de laquelle le volet est considéré comme bloqué. "
                      "Trop bas : il s'arrête sans raison.",
    "obstacle_delay": "Secondes après le départ avant de surveiller : le moteur force toujours "
                      "un peu au démarrage.",
}


# Réglages qui peuvent couper l'accès à l'appareil : jamais cochés par « Tout cocher », et un
# avertissement si on les active (valeur non vide / oui)
_AVIS_MQTTS = ("Le broker doit déjà accepter les connexions chiffrées (port 8883 d'habitude) et le "
               "port du serveur doit être changé aussi. Sinon l'appareil ne se connecte plus au "
               "broker et disparaît de Jeedom.")
SENSIBLES = {
    "sys.device.enhanced_security":
        "Sans retour : seule une remise à zéro d'usine, sur place, permet de la désactiver. "
        "L'appareil peut ensuite exiger HTTPS, que ce programme ne sait pas encore parler.",
    "mqtt.ssl_ca": _AVIS_MQTTS,
    "mqtt.use_client_cert": _AVIS_MQTTS + " Le certificat doit aussi être déjà dans l'appareil.",
}


def alertes_sensibles(modele):
    """[(avertissement, libellé de l'envoi)] pour les réglages sensibles qu'un modèle active."""
    res = []
    for cle, val in (modele or {}).get("composants", {}).items():
        genre = cle.partition(":")[0]
        for generique, avis in SENSIBLES.items():
            g, *chemin = generique.split(".")
            v = val if g == genre else None
            for c in chemin:
                v = v.get(c) if isinstance(v, dict) else None
            if v:
                lib = libelle_gen2(genre, chemin)
                res.append((f"{lib} : {avis}", f"{COMPOSANTS_COURTS.get(genre, genre)}, {lib}"))
    return res


def aide_reglage(cle, gen1):
    """Explication d'un réglage relu (voir reglages_modele), avec son nom chez Shelly."""
    if cle == ("plannings",):
        return AIDES_LIGNES["plannings"]
    if gen1:
        nom = ".".join(x for x in cle if isinstance(x, str) and x not in ("relays", "rollers"))
        texte, shelly = AIDES_GEN1.get(nom, ""), nom
    else:
        texte = AIDES_GEN2.get(cle_generique(cle[0], cle[1:]), "")
        if cle_generique(cle[0], cle[1:]) in SENSIBLES:
            texte += "\n⚠ « Tout cocher » ne coche pas cette ligne."
        shelly = ".".join(cle)
    return (texte + "\n" if texte else "") + f"Nom chez Shelly : {shelly}"


def cle_generique(genre, chemin):
    """« plugs_ui.leds.colors.switch.on.rgb » : sans numéro de sortie."""
    return re.sub(r":\d+", "", ".".join((genre,) + tuple(chemin)))


def libelle_gen2(genre, chemin):
    return LIBELLES_GEN2.get(cle_generique(genre, chemin), ".".join(chemin))


def reglages_modele(m):
    """Lignes du formulaire pour les réglages d'un modèle (extraire_modele…) : liste de
    {"cle": chemin, "famille", "libelle", "valeur", "choix", "defaut", "propre"}.
    defaut : coché par « Prendre comme modèle » ; propre : nom, jamais sur plusieurs."""
    if not m:
        return []
    lignes = []

    def ajoute(cle, famille, libelle, valeur, choix=(), defaut=True, propre=False):
        if not contient_masque(valeur):
            lignes.append({"cle": cle, "famille": famille, "libelle": libelle[0].upper()
                           + libelle[1:], "valeur": valeur, "choix": choix,
                           "defaut": defaut and not propre, "propre": propre})

    if m.get("gen") == 1:
        _reglages_gen1(m.get("brut") or {}, ajoute)
        return lignes
    nombres = {}
    for cle in m["composants"]:
        nombres[cle.split(":")[0]] = nombres.get(cle.split(":")[0], 0) + 1

    def feuilles(x, chemin):
        for k, v in x.items():
            if isinstance(v, dict) and v:
                yield from feuilles(v, chemin + (k,))
            elif not isinstance(v, dict):
                yield chemin + (k,), v

    for cle, val in m["composants"].items():
        genre, _, n = cle.partition(":")
        if genre not in FAMILLES_GEN2:
            continue
        for chemin, v in feuilles(val, ()):
            if any(chemin[:len(x)] == x for x in CHAMPS_CACHES.get(genre, ())):
                continue
            propre = chemin == ("name",)
            if propre and genre == "switch" and nombres[genre] == 1:
                continue  # une seule sortie : elle porte le nom de l'appareil
            famille = ("Protections" if PROTECTIONS.search(chemin[-1])
                       else "Entrées et boutons" if chemin[0] in ("controls", "in_locked")
                       else FAMILLES_GEN2[genre])
            numero = f"{int(n) + 1} · " if n and nombres[genre] > 1 else ""
            # recopiés d'office d'une prise à l'autre : comme l'ancien « reste du modèle »
            defaut = genre in COMPOSANTS_MODELE and (
                genre != "sys" or chemin[0] in ("location", "sntp")
                or chemin[-1] in ("eco_mode", "discoverable"))
            ajoute((cle,) + chemin, famille, numero + libelle_gen2(genre, chemin), v,
                   CHOIX_GEN2.get(cle_generique(genre, chemin), ()), defaut, propre)
    if m.get("plannings"):
        ajoute(("plannings",), "Plannings",
               f"{len(m['plannings'])} planning(s) : remplacent ceux de l'appareil", None)
    return lignes


def _reglages_gen1(brut, ajoute):
    def nom(k, prefixe=""):
        return LIBELLES_GEN1.get(prefixe + k, k)

    for k in GEN1_GENERAUX + GEN1_EN_PLUS:
        if k in brut:
            ajoute((k,), "LED" if k.startswith("led_") else "Protections" if k == "max_power"
                   else "Entrées et boutons" if k in ("longpush_time", "factory_reset_from_switch")
                   else "Système", nom(k), brut[k], defaut=k in GEN1_GENERAUX)
    if "server" in (brut.get("sntp") or {}):
        ajoute(("sntp", "server"), "Système", nom("sntp_server"), brut["sntp"]["server"])
    for k in GEN1_MQTT:
        if k in (brut.get("mqtt") or {}):
            ajoute(("mqtt", k), "MQTT", nom(k, "mqtt_"), brut["mqtt"][k])
    for k in ("enabled", "update_period", "peer"):
        if k in (brut.get("coiot") or {}):
            ajoute(("coiot", k), "Autres protocoles", "CoIoT, " + {
                "enabled": "actif", "update_period": "période (s)",
                "peer": "destinataire"}[k], brut["coiot"][k])
    volet = brut.get("mode") == "roller"
    genre, champs, famille = (("rollers", GEN1_VOLETS, "Volet") if volet
                              else ("relays", GEN1_RELAIS, "Sortie (relais)"))
    entrees = brut.get(genre) or []
    for i, e in enumerate(entrees):
        numero = f"{i + 1} · " if len(entrees) > 1 else ""
        for k in champs:
            if k in e:
                ajoute((genre, i, k), "Plannings" if k.startswith("schedule")
                       else "Protections" if k == "max_power"
                       else "Entrées et boutons" if k == "btn_reverse" else famille,
                       numero + nom(k), e[k], propre=k == "name")


def texte_valeur(v):
    """Valeur d'un réglage dans un champ du formulaire."""
    if v is None:
        return ""
    if isinstance(v, (list, dict)):
        return json.dumps(v, ensure_ascii=False)
    if isinstance(v, float) and v.is_integer():
        return str(int(v))
    return str(v)


def lire_valeur(texte, origine):
    """Inverse de texte_valeur, du même genre que la valeur d'origine (ValueError sinon)."""
    if texte == texte_valeur(origine):
        return origine
    if isinstance(origine, str):
        return texte
    if isinstance(origine, (int, float)):
        x = float(texte.replace(",", "."))
        return int(x) if x.is_integer() else x
    if isinstance(origine, (list, dict)):
        x = json.loads(texte)
        if not isinstance(x, type(origine)):
            raise ValueError(texte)
        return x
    return int(texte) if texte.isdigit() else (texte or None)


def modele_reduit(m, choisis):
    """Modèle limité à quelques réglages (chemin -> valeur), pour appliquer_modele… ; « id »
    vide : il peut aussi s'appliquer à l'appareil d'où il vient (valeur modifiée)."""
    r = {"id": "", "nom": m.get("nom", ""), "app": m.get("app", ""), "ignores": [],
         "composants": {}, "plannings": [], "sorties": m.get("sorties") or sum(
             c.startswith("switch:") for c in m.get("composants") or {})}
    if m.get("gen") == 1:
        brut = m.get("brut") or {}
        b = {"relays": [{} for _ in brut.get("relays") or []],
             "rollers": [{} for _ in brut.get("rollers") or []]}
        r.update(gen=1, mode=m.get("mode"), brut=b, actions={})
        for chemin, v in choisis.items():
            x = b
            for k in chemin[:-1]:
                x = x[k] if isinstance(x, list) else x.setdefault(k, {})
            x[chemin[-1]] = v
        return r
    for chemin, v in choisis.items():
        if chemin == ("plannings",):
            r["plannings"] = m["plannings"]
            continue
        x = r["composants"]
        for k in chemin[:-1]:
            x = x.setdefault(k, {})
        x[chemin[-1]] = v
    return r


def seulement_coches(r, coches, actuel=None):
    """Formulaire réduit à ses lignes cochées : un réglage décoché est laissé tel quel sur
    l'appareil (actuel : sa configuration lue ; None : appareil neuf). Les réglages MQTT
    partent en un seul envoi : ceux décochés y gardent la valeur de l'appareil.
    Rend (formulaire, avertissements)."""
    a, r, notes = actuel or {}, dict(r), []
    if "nom" not in coches:
        r["nom"] = ""
    if "wifi" not in coches:
        r["wifi_ssid"] = r["wifi_mdp"] = ""
    for ligne, champ, vide in (("roam", "roam_dbm", None), ("demarrage", "demarrage", None),
                               ("bouton", "bouton", INCHANGE), ("auto_off", "auto_off_s", None),
                               ("cloud", "cloud_off", None)):
        if ligne not in coches:
            r[champ] = vide
    # le mot de passe du formulaire sert toujours à se connecter : seulement pas envoyé
    r["sans_mdp"] = bool(r.get("sans_mdp")) or "mdp" not in coches
    r["mqtt_mdp_envoyer"] = "mqtt_mdp" in coches
    if "mqtt_mdp" not in coches:
        r["mqtt_mdp"] = ""
    if not LIGNES_MQTT & set(coches):
        r["mqtt_on"] = None
    elif "mqtt_on" not in coches and not a.get("mqtt_on"):
        r["mqtt_on"] = None
        notes.append("MQTT est désactivé sur l'appareil et la ligne « Activation » est "
                     "décochée : réglages MQTT non envoyés")
    elif "mqtt_on" not in coches or r["mqtt_on"]:
        r["mqtt_on"] = True
        if "mqtt_serveur" not in coches:
            r["mqtt_hote"], r["mqtt_port"] = a.get("mqtt_hote", ""), a.get("mqtt_port", "")
        if "mqtt_user" not in coches:
            r["mqtt_user"] = a.get("mqtt_user", "")
        if "mqtt_prefixe" not in coches:
            # topics exacts de l'appareil : ils ne suivent pas un nouveau nom
            r["mqtt_prefixe"] = prefixe_reel(a.get("mqtt_prefixe", ""), a.get("nom", ""))
        if not r["mqtt_hote"]:
            r["mqtt_on"] = None
            notes.append("aucun serveur MQTT (ni coché, ni sur l'appareil) : réglages MQTT "
                         "non envoyés")
        elif r["mqtt_user"] and not r["mqtt_mdp"] and any(
                str(r[k] or "") != str(a.get(k) or "")
                for k in ("mqtt_hote", "mqtt_port", "mqtt_user")):
            notes.append("serveur ou utilisateur MQTT changé sans envoyer le mot de passe MQTT "
                         "(décoché ou vide) : coche-le si l'appareil ne l'a pas déjà")
    return r, notes


def lire_config_gen1(dev):
    """Formulaire rempli d'après la configuration d'un Gen1 (mêmes clés que lire_config)."""
    se = dev.get("/settings")
    m = se.get("mqtt") or {}
    nom = se.get("name") or ""
    # sans les blancs en trop (le diagnostic les signale) : un envoi les retire
    mqid = (m.get("id") or "").strip() or (se.get("device") or {}).get("hostname", "")
    serveur = m.get("server") or ""
    hote, _, port = serveur.rpartition(":") if ":" in serveur else (serveur, "", "1883")
    cfg = {"nom": nom, "cloud_off": not (se.get("cloud") or {}).get("enabled", False),
           "mqtt_on": bool(m.get("enable")), "mqtt_hote": hote, "mqtt_port": port or "1883",
           "mqtt_user": m.get("user") or "",
           # Gen1 : les topics sont toujours shellies/<identifiant MQTT>
           "mqtt_prefixe": "shellies/{nom}" if nom and mqid == nom_topic(nom) else f"shellies/{mqid}",
           "wifi_ssid": (se.get("wifi_sta") or {}).get("ssid") or ""}
    relais = se.get("relays") or []
    if relais and se.get("mode") != "roller":
        inverse = {v: k for k, v in ETATS_GEN1.items()}
        if relais[0].get("default_state") in inverse:
            cfg["demarrage"] = inverse[relais[0]["default_state"]]
        if "btn_type" in relais[0]:
            cfg["bouton"] = texte_bouton(relais[0]["btn_type"], 1)
        if "auto_off" in relais[0]:
            cfg["auto_off"] = texte_secondes(relais[0]["auto_off"])
    roam = se.get("ap_roaming")
    if isinstance(roam, dict):
        cfg["roam"] = texte_seuil(roam.get("enabled"), roam.get("threshold"))
    return cfg


def mqtt_id_gen1(prefixe, nom, hote_id):
    """Identifiant MQTT d'un Gen1 d'après le préfixe voulu (topics toujours shellies/<id>).
    Rend None si le préfixe n'est pas possible pour un Gen1."""
    voulu = prefixe_reel(prefixe, nom or hote_id).strip()
    if not voulu:
        return hote_id
    reste = voulu[len("shellies/"):].strip() if voulu.startswith("shellies/") else None
    return reste if reste and "/" not in reste else None


def appliquer_config_gen1(dev, r, log, avec_wifi, neuf=False):
    """Configure un Gen1 (sauf mot de passe et Wi-Fi) ; rend True s'il faut redémarrer."""
    s = r.get("sauvegarde")
    if s and s.get("gen") == 1:
        appliquer_sauvegarde_gen1(dev, s, log)  # d'abord la sauvegarde, puis le formulaire
    if r.get("modele"):
        appliquer_modele_gen1(dev, r["modele"], log)  # puis le modèle, puis le formulaire
    se = dev.get("/settings")
    hote_id = (se.get("device") or {}).get("hostname", "")

    def regle(chemin, params, texte):
        dev.get(requete(chemin, params))
        log("  ✓ " + texte)

    pareils = []  # déjà en place : rien d'envoyé
    nom = r["nom"]
    if nom and nom != se.get("name"):
        regle("/settings", {"name": nom}, f"nom : {nom}")
    elif nom:
        pareils.append("nom")
    if se.get("mode") == "roller":
        if r["demarrage"] is not None:
            log("  · volet : le réglage « retour du courant » ne s'applique pas")
    else:
        relais = se.get("relays") or []
        actuels = [x.get("default_state") for x in relais]
        voulu = ETATS_GEN1.get(r["demarrage"])
        if voulu is None:
            pass  # décoché dans le formulaire
        elif len(set(actuels)) > 1 and voulu == actuels[0]:
            # réglages différents d'une sortie à l'autre, champ non modifié : on n'y touche pas
            log("  · sorties : réglages « retour du courant » différents, conservés")
        else:
            for i in range(len(relais)):
                if relais[i].get("default_state") == voulu:
                    pareils.append(f"sortie {i + 1} au retour du courant")
                    continue
                regle(f"/settings/relay/{i}", {"default_state": voulu},
                      f"sortie {i + 1}, après coupure de courant : {r['demarrage_texte']}")
        modes = MODES_BOUTON.get(r.get("bouton") or INCHANGE)
        if modes and relais and "btn_type" in relais[0]:
            if a_garder([x.get("btn_type") for x in relais], modes[0]):
                log("  · sorties : modes du bouton différents, conservés")
            else:
                for i in range(len(relais)):
                    if relais[i].get("btn_type") == modes[0]:
                        pareils.append(f"sortie {i + 1} bouton")
                        continue
                    regle(f"/settings/relay/{i}", {"btn_type": modes[0]},
                          f"sortie {i + 1}, bouton : {r['bouton']}")
        delai = r.get("auto_off_s")
        if delai is not None and relais and "auto_off" in relais[0]:
            if a_garder([float(x.get("auto_off") or 0) for x in relais], delai):
                log("  · sorties : arrêts automatiques différents, conservés")
            else:
                for i in range(len(relais)):
                    if float(relais[i].get("auto_off") or 0) == float(delai):
                        pareils.append(f"sortie {i + 1} arrêt automatique")
                        continue
                    regle(f"/settings/relay/{i}", {"auto_off": texte_secondes(delai)},
                          f"sortie {i + 1}, arrêt automatique : "
                          + (f"après {texte_secondes(delai)} s" if delai else "jamais"))
    if r["cloud_off"] is None:
        pass  # décoché dans le formulaire
    elif bool((se.get("cloud") or {}).get("enabled")) == (not r["cloud_off"]):
        pareils.append("cloud")
    else:
        regle("/settings/cloud", {"enabled": "false" if r["cloud_off"] else "true"},
              "cloud désactivé" if r["cloud_off"] else "cloud activé")
    m = se.get("mqtt") or {}
    redemarrer = False
    if r["mqtt_on"] is None:
        pass  # décoché dans le formulaire
    elif r["mqtt_on"]:
        params = {"mqtt_enable": "true", "mqtt_user": r["mqtt_user"],
                  "mqtt_server": f"{r['mqtt_hote']}:{r['mqtt_port'] or 1883}"}
        avant = m.get("id") or hote_id
        mqid = mqtt_id_gen1(r["mqtt_prefixe"], nom or se.get("name") or "", hote_id)
        if mqid is None:
            log(f"  ! préfixe « {r['mqtt_prefixe']} » impossible pour un Gen1 (topics toujours "
                f"shellies/<identifiant>) : identifiant MQTT inchangé ({avant})")
            mqid = avant
        params["mqtt_id"] = mqid
        change = (neuf or not m.get("enable") or m.get("server") != params["mqtt_server"]
                  or (m.get("user") or "") != params["mqtt_user"] or mqid != avant)
        # le mot de passe MQTT ne se relit pas : renvoyé seulement si on le demande, ou si
        # le serveur / l'utilisateur changent
        avec_mdp = bool(r["mqtt_mdp"]) and (change or r.get("mqtt_mdp_envoyer"))
        if avec_mdp:
            params["mqtt_pass"] = r["mqtt_mdp"]
        if change or avec_mdp:
            regle("/settings", params, f"MQTT : {params['mqtt_server']}, topics shellies/{mqid}"
                  + (" (mot de passe MQTT renvoyé)" if avec_mdp else ""))
            redemarrer = True  # un Gen1 n'applique ses réglages MQTT qu'au redémarrage
        else:
            pareils.append("MQTT")
        if mqid != avant and not neuf:
            log(f"  ! les topics changent : shellies/{avant}/… devient shellies/{mqid}/… : "
                "mets à jour les topics de cet appareil dans Jeedom")
    elif m.get("enable"):
        regle("/settings", {"mqtt_enable": "false"}, "MQTT désactivé")
        redemarrer = True
    else:
        pareils.append("MQTT désactivé")
    # blancs en trop déjà sur l'appareil (nom, noms des sorties, MQTT même désactivé) :
    # retirés à chaque envoi
    propres = {}
    if not nom and blancs_en_trop(se.get("name")):
        propres["name"] = se["name"].strip()
    if r["mqtt_on"] is not True:  # sinon déjà envoyés sans blancs, juste au-dessus
        for champ, val in (("mqtt_id", m.get("id")), ("mqtt_server", m.get("server")),
                           ("mqtt_user", m.get("user"))):
            if blancs_en_trop(val):
                propres[champ] = val.strip()
    if propres:
        regle("/settings", propres, "blanc en trop retiré : "
              + ", ".join(f"« {x} »" for x in propres.values()))
        redemarrer |= bool(m.get("enable")) and any(c.startswith("mqtt") for c in propres)
    for genre in ("relay", "roller"):
        for i, x in enumerate(se.get(genre + "s") or []):
            if blancs_en_trop(x.get("name")):
                regle(f"/settings/{genre}/{i}", {"name": x["name"].strip()},
                      f"blanc en trop retiré du nom de la sortie {i + 1} : "
                      f"« {x['name'].strip()} »")
    seuil = r.get("roam_dbm")
    roam = se.get("ap_roaming")
    if seuil is not None and isinstance(roam, dict):
        voulu = (seuil is not False, seuil if seuil is not False else roam.get("threshold"))
        if (bool(roam.get("enabled")), roam.get("threshold")) == voulu:
            pareils.append("point d'accès")
        else:
            regler_roaming_gen1(dev, *voulu)
            log("  ✓ changement de point d'accès : "
                + (f"sous {voulu[1]} dBm" if voulu[0] else DESACTIVE))
    if pareils:
        log("  · déjà en place, non renvoyé : " + ", ".join(pareils))
    if avec_wifi:
        regle("/settings/sta", {"enabled": "true", "ssid": r["wifi_ssid"], "key": r["wifi_mdp"],
                                "ipv4_method": "dhcp"}, f"Wi-Fi : {r['wifi_ssid']}")
    return redemarrer


def definir_mdp_gen1(dev, nouveau):
    dev.get(requete("/settings/login",
                    {"enabled": "true", "username": "admin", "password": nouveau}))
    dev.mdp = nouveau


def sauvegarde_complete_gen1(dev):
    """Tout ce qu'un Gen1 permet de relire (sauf mots de passe)."""
    s = {"brut": dev.get("/settings")}
    try:
        s["actions"] = dev.get("/settings/actions").get("actions") or {}
    except Exception:
        s["actions"] = {}
    return s


def sauvegarde_complete_gen2(dev):
    """Tout ce qu'un Gen2+ permet de relire (sauf mots de passe) : configuration de tous
    les composants, scripts (avec leur code), actions (webhooks), KVS, plannings."""
    s = {"config": dev.rpc("Shelly.GetConfig")}

    def essayer(f, defaut):
        try:
            return f()
        except Exception:
            return defaut

    scripts = []
    for sc in essayer(lambda: dev.rpc("Script.List").get("scripts") or [], []):
        code, pos = "", 0
        while True:
            morceau = essayer(lambda: dev.rpc("Script.GetCode", {"id": sc["id"], "offset": pos}),
                              None)
            if not morceau:
                break
            code += morceau.get("data") or ""
            pos = len(code.encode("utf-8"))
            if not morceau.get("left"):
                break
        scripts.append({"name": sc.get("name"), "enable": sc.get("enable", False),
                        "code": code})
    s["scripts"] = scripts
    s["webhooks"] = [{k: v for k, v in h.items() if k != "id"}
                     for h in essayer(lambda: dev.rpc("Webhook.List").get("hooks") or [], [])]
    items = essayer(lambda: dev.rpc("KVS.GetMany").get("items"), None) or {}
    if isinstance(items, list):
        items = {i.get("key"): i for i in items}
    s["kvs"] = {k: (v or {}).get("value") for k, v in items.items()}
    s["plannings"] = [{k: j[k] for k in ("enable", "timespec", "calls") if k in j}
                      for j in essayer(lambda: dev.rpc("Schedule.List").get("jobs") or [], [])]
    return s


# Gen1 : réglages réappliqués depuis une sauvegarde (le formulaire envoie ensuite le reste :
# nom, MQTT, cloud, retour du courant, bouton, arrêt automatique)
GEN1_GENERAUX = ("led_status_disable", "led_power_disable", "max_power", "longpush_time",
                 "factory_reset_from_switch", "discoverable", "eco_mode_enabled",
                 "tzautodetect", "timezone", "lat", "lng")
# proposés dans le formulaire, pas repris par une sauvegarde
GEN1_EN_PLUS = ("tz_utc_offset", "tz_dst", "tz_dst_auto", "pon_wifi_reset", "debug_enable",
                "allow_cross_origin")
GEN1_MQTT = ("clean_session", "retain", "qos", "keep_alive", "update_period", "max_qos",
             "reconnect_timeout_max", "reconnect_timeout_min")
GEN1_RELAIS = ("name", "appliance_type", "btn_reverse", "auto_on", "max_power", "schedule",
               "schedule_rules")
GEN1_VOLETS = ("maxtime", "maxtime_open", "maxtime_close", "default_state", "swap",
               "swap_inputs", "input_mode", "button_type", "btn_reverse", "safety_switch",
               "safety_mode", "safety_action", "safety_allowed_on_trigger", "off_power",
               "obstacle_mode", "obstacle_action", "obstacle_power", "obstacle_delay")


# libellés lisibles des réglages Gen1 recopiés par un modèle ou une sauvegarde
LIBELLES_GEN1 = {
    "led_status_disable": "LED d'état éteinte", "led_power_disable": "LED de marche éteinte",
    "max_power": "puissance maximale (W)", "longpush_time": "appui long (ms)",
    "factory_reset_from_switch": "remise à zéro par l'interrupteur",
    "discoverable": "visible sur le réseau", "eco_mode_enabled": "mode éco",
    "tzautodetect": "fuseau horaire automatique", "timezone": "fuseau horaire",
    "lat": "latitude", "lng": "longitude", "sntp_server": "serveur d'heure",
    "appliance_type": "type d'appareil branché", "btn_reverse": "bouton inversé",
    "auto_on": "allumage automatique (s)", "schedule": "plannings actifs",
    "schedule_rules": "plannings", "maxtime": "durée maximale (s)",
    "coiot_enable": "activé (protocole local Shelly, pas utile à Jeedom)",
    "coiot_update_period": "période d'envoi (s)", "coiot_peer": "destinataire",
    "mqtt_clean_session": "oublier les commandes manquées pendant une coupure",
    "mqtt_retain": "messages conservés",
    "mqtt_qos": "qualité de service (QoS)", "mqtt_keep_alive": "maintien de connexion (s)",
    "mqtt_update_period": "période d'envoi (s)", "mqtt_max_qos": "QoS maximale",
    "mqtt_reconnect_timeout_max": "reconnexion, délai max (s)",
    "mqtt_reconnect_timeout_min": "reconnexion, délai min (s)",
    "tz_utc_offset": "décalage horaire (s)", "tz_dst": "heure d'été",
    "tz_dst_auto": "heure d'été automatique", "pon_wifi_reset": "coupures répétées : mode Wi-Fi AP",
    "debug_enable": "débogage", "allow_cross_origin": "requêtes d'autres sites (CORS)",
    "name": "nom de la sortie",
    "maxtime_open": "durée d'ouverture (s)", "maxtime_close": "durée de fermeture (s)",
    "default_state": "au retour du courant", "swap": "sens inversé",
    "swap_inputs": "entrées échangées", "input_mode": "mode des entrées",
    "button_type": "type de bouton", "safety_switch": "interrupteur de sécurité",
    "safety_mode": "sécurité, quand", "safety_action": "sécurité, action",
    "safety_allowed_on_trigger": "sécurité, sens permis",
    "off_power": "puissance d'arrêt (W)", "obstacle_mode": "obstacle, quand",
    "obstacle_action": "obstacle, action", "obstacle_power": "obstacle, puissance (W)",
    "obstacle_delay": "obstacle, délai (s)",
}


def _valeur_gen1(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, list):
        return ",".join(str(x) for x in v)
    return str(v)


def extraire_modele_gen1(dev):
    """Modèle pris sur un Gen1 : ses réglages, sans ce qui est propre à l'appareil (nom,
    noms des sorties, identifiant MQTT, Wi-Fi, mots de passe) ni ses actions (URL)."""
    se = dev.get("/settings")
    d = se.get("device") or {}
    brut = {k: v for k, v in se.items() if k not in ("name", "wifi_sta", "wifi_sta1",
                                                      "wifi_ap", "login", "device", "pin_code",
                                                      "hwinfo", "build_info", "fw", "time",
                                                      "unixtime", "actions")}
    if len(brut.get("relays") or []) == 1:  # une seule sortie : nom de l'appareil
        brut["relays"] = [{k: v for k, v in x.items() if k != "name"} for x in brut["relays"]]
    return {"gen": 1, "id": d.get("hostname", ""), "nom": se.get("name") or d.get("hostname", ""),
            "app": d.get("type", ""), "mode": se.get("mode"),
            "brut": masquer_secrets(sans_secrets(brut)), "actions": {},
            "composants": {}, "plannings": [], "ignores": []}


def appliquer_modele_gen1(dev, modele, log):
    """Recopie un modèle Gen1 sur un Gen1 (rien si le modèle vient d'un Gen2+)."""
    if modele.get("gen") != 1:
        log("  · appareil modèle Gen2+ : ne s'applique pas à un Gen1, ignoré")
        return
    hote = (dev.get("/settings").get("device") or {}).get("hostname")
    if hote == modele["id"]:
        log("  (c'est l'appareil modèle lui-même : rien à recopier)")
        return
    appliquer_sauvegarde_gen1(dev, modele, log, quoi="modèle", avec_mode=False)


def appliquer_sauvegarde_gen1(dev, s, log, quoi="sauvegarde", avec_mode=True):
    """Réapplique à un Gen1 tout ce que sa sauvegarde contient (sauf mots de passe et Wi-Fi).
    Chaque réglage est envoyé seul : un réglage refusé n'empêche pas les autres.
    Sert aussi au modèle Gen1 (quoi="modèle", sans changer le mode relais/volet)."""
    brut = s.get("brut") or {}
    ok, refus, pareils, sans_objet = [0], [], [0], [0]

    def envoyer(chemin, cle, valeur, quoi, avant=None):
        """Envoie un réglage seulement s'il diffère de la valeur actuelle de l'appareil."""
        if valeur is None or isinstance(valeur, dict) or contient_masque(valeur):
            return
        if avant is None:
            sans_objet[0] += 1  # cet appareil n'a pas ce réglage (autre modèle) : rien à faire
            return
        nouveau = _valeur_gen1(valeur)
        ancien = _valeur_gen1(avant)
        if ancien == nouveau:
            pareils[0] += 1
            return
        cible = (quoi + " " if quoi else "") + LIBELLES_GEN1.get(cle, cle)
        try:
            dev.get(requete(chemin, {cle: nouveau}))
            ok[0] += 1
            log(f"  ✓ {cible} : {nouveau or '(vide)'} (avant : {ancien or '(vide)'})")
        except Exception:
            refus.append(cible)

    actuel = dev.get("/settings")
    if (avec_mode and brut.get("mode") and actuel.get("mode")
            and brut["mode"] != actuel["mode"]):
        envoyer("/settings", "mode", brut["mode"], "", actuel["mode"])
        actuel = dev.get("/settings")
    for k in GEN1_GENERAUX + (GEN1_EN_PLUS if quoi == "modèle" else ()):
        envoyer("/settings", k, brut.get(k), "", actuel.get(k))
    envoyer("/settings", "sntp_server", (brut.get("sntp") or {}).get("server"), "",
            (actuel.get("sntp") or {}).get("server"))
    m, ma = brut.get("mqtt") or {}, actuel.get("mqtt") or {}
    for k in GEN1_MQTT:
        envoyer("/settings", "mqtt_" + k, m.get(k), "MQTT", ma.get(k))
    c, ca = brut.get("coiot") or {}, actuel.get("coiot") or {}
    for k, cible in (("enabled", "coiot_enable"), ("update_period", "coiot_update_period"),
                     ("peer", "coiot_peer")):
        envoyer("/settings", cible, c.get(k), "CoIoT", ca.get(k))
    relais_actuels = actuel.get("relays") or []
    for i, rel in enumerate((brut.get("relays") or [])[:len(relais_actuels)]):
        for k in GEN1_RELAIS:
            envoyer(f"/settings/relay/{i}", k, rel.get(k), f"sortie {i + 1},",
                    relais_actuels[i].get(k))
    volets_actuels = actuel.get("rollers") or []
    volets = (brut.get("rollers") or [])[:len(volets_actuels)]
    for i, vo in enumerate(volets):
        for k in GEN1_VOLETS:
            envoyer(f"/settings/roller/{i}", k, vo.get(k), f"volet {i + 1},",
                    volets_actuels[i].get(k))
    actions, masquees = 0, 0
    try:
        actions_actuelles = dev.get("/settings/actions").get("actions") or {}
    except Exception:
        actions_actuelles = {}

    def urls_de(e):
        return [u if isinstance(u, str) else u.get("url", "") for u in e.get("urls") or []]

    for nom, entrees in (s.get("actions") or {}).items():
        for e in entrees or []:
            if not e.get("enabled") and not any(e.get("urls") or []):
                continue  # action vide : rien à remettre
            if contient_masque(e):
                masquees += 1
                continue
            deja = [a for a in actions_actuelles.get(nom) or []
                    if a.get("index", 0) == e.get("index", 0)]
            if deja and bool(deja[0].get("enabled")) == bool(e.get("enabled")) \
                    and urls_de(deja[0]) == urls_de(e):
                pareils[0] += 1
                continue
            params = [("index", e.get("index", 0)), ("name", nom),
                      ("enabled", _valeur_gen1(bool(e.get("enabled"))))]
            params += [("urls[]", u if isinstance(u, str) else u.get("url", ""))
                       for u in e.get("urls") or []]
            try:
                dev.get("/settings/actions?" + urllib.parse.urlencode(
                    params, quote_via=urllib.parse.quote))
                actions += 1
                log(f"  ✓ action {nom} : {', '.join(urls_de(e)) or '(sans URL)'}"
                    + ("" if e.get("enabled") else " (désactivée)"))
            except Exception:
                refus.append(f"action {nom}")
    if sans_objet[0] and quoi == "modèle":
        log(f"  ! {sans_objet[0]} réglage(s) coché(s) n'existe(nt) pas sur cet appareil, ignoré(s)")
    log(f"  · {quoi} : {ok[0] + actions} réglage(s) changé(s), {pareils[0]} déjà identique(s)"
        + (f", {sans_objet[0]} sans objet sur cet appareil" if sans_objet[0] else ""))
    if refus:
        log(f"  ! refusés par cet appareil : {', '.join(refus[:8])}"
            + ("…" if len(refus) > 8 else ""))
    if masquees:
        log(f"  ! {masquees} action(s) contenant un mot de passe ou une clé (masqué dans la "
            "sauvegarde) : à ressaisir à la main")
    if volets and any(v.get("positioning") for v in brut.get("rollers") or []):
        log("  · volet : le calibrage ne se restaure pas ; si le volet a été remis à zéro, "
            "relance le calibrage (page web de l'appareil)")


# Gen2+ : composants jamais réappliqués depuis une sauvegarde (le formulaire s'en charge, ou
# ils sont propres au réseau / au matériel)
GEN2_IGNORES = {"wifi", "cloud", "eth", "matter", "zigbee"}
RPC_GEN2 = {**NOMS_RPC, "ui": "UI", "pm1": "PM1", "em": "EM", "em1": "EM1",
            "emdata": "EMData", "devicepower": "DevicePower", "ht_ui": "HT_UI", "knx": "KNX",
            "bthome": "BTHome", "input": "Input", "cover": "Cover", "light": "Light"}
GEN2_CHAMPS_IGNORES = {"id", "cfg_rev", "debug", "rpc_udp"}


def appliquer_sauvegarde_gen2(dev, s, log):
    """Réapplique à un Gen2+ tout ce que sa sauvegarde contient (sauf mots de passe et
    Wi-Fi) ; rend True s'il faut redémarrer."""
    redemarrer = False
    presents = dev.rpc("Shelly.GetConfig")
    ok, refus, absents = 0, [], []
    for cle, val in (s.get("config") or {}).items():
        genre, _, n = cle.partition(":")
        if genre in GEN2_IGNORES or not isinstance(val, dict):
            continue
        if cle not in presents:
            absents.append(cle)
            continue
        conf = {k: v for k, v in val.items()
                if k not in GEN2_CHAMPS_IGNORES and not contient_masque(v)}
        if genre == "sys":
            d = conf.pop("device", {}) or {}
            dev_conf = {k: d[k] for k in ("eco_mode", "discoverable") if k in d}
            if dev_conf:
                conf["device"] = dev_conf
        elif genre == "mqtt":
            conf = {k: v for k, v in conf.items() if k not in CHAMPS_EXCLUS["mqtt"]}
        if not conf:
            continue
        methode = RPC_GEN2.get(genre, genre.capitalize()) + ".SetConfig"

        def envoyer(config):
            params = {"config": config}
            if n:
                params["id"] = int(n)
            return dev.rpc(methode, params)

        try:
            redemarrer |= bool(envoyer(conf).get("restart_required"))
            ok += 1
        except Exception:
            # autre modèle ou autre firmware : on garde ce que l'appareil accepte
            for champ, valeur in conf.items():
                try:
                    redemarrer |= bool(envoyer({champ: valeur}).get("restart_required"))
                except Exception:
                    refus.append(f"{cle}.{champ}")
            ok += 1
    log(f"  ✓ sauvegarde : {ok} composant(s)"
        + (f" ; absents de cet appareil : {', '.join(absents)}" if absents else "")
        + (f" ; refusés : {', '.join(refus[:8])}" + ("…" if len(refus) > 8 else "")
           if refus else ""))
    # plannings
    if s.get("plannings") is not None:
        try:
            dev.rpc("Schedule.DeleteAll")
            for job in s["plannings"]:
                dev.rpc("Schedule.Create", job)
            log(f"  ✓ sauvegarde : {len(s['plannings'])} planning(s)")
        except ErreurShelly as e:
            log(f"  ! plannings non restaurés ({e})")
    # actions (webhooks)
    hooks = s.get("webhooks") or []
    if hooks:
        sures = [h for h in hooks if not contient_masque(h)]
        try:
            dev.rpc("Webhook.DeleteAll")
            for h in sures:
                dev.rpc("Webhook.Create", h)
            log(f"  ✓ sauvegarde : {len(sures)} action(s) (webhooks)")
        except ErreurShelly as e:
            log(f"  ! actions non restaurées ({e})")
        if len(sures) < len(hooks):
            log(f"  ! {len(hooks) - len(sures)} action(s) contenant un mot de passe ou une clé "
                "(masqué dans la sauvegarde) : à ressaisir à la main")
    # KVS
    kvs = {k: v for k, v in (s.get("kvs") or {}).items() if not contient_masque(v)}
    for k, v in kvs.items():
        try:
            dev.rpc("KVS.Set", {"key": k, "value": v})
        except ErreurShelly:
            refus.append(f"KVS {k}")
    if kvs:
        log(f"  ✓ sauvegarde : {len(kvs)} valeur(s) KVS")
    # scripts
    existants = {}
    try:
        existants = {x.get("name"): x["id"] for x in dev.rpc("Script.List").get("scripts") or []}
    except ErreurShelly:
        pass
    for sc in s.get("scripts") or []:
        if contient_masque(sc.get("code")):
            log(f"  ! script « {sc.get('name')} » : contient un mot de passe ou une clé "
                "(masqué dans la sauvegarde), non restauré : à recopier à la main")
            continue
        try:
            ident = existants.get(sc.get("name"))
            if ident is None:
                ident = dev.rpc("Script.Create", {"name": sc.get("name") or "script"})["id"]
            code = sc.get("code") or ""
            for i in range(0, max(len(code), 1), 1024):
                dev.rpc("Script.PutCode", {"id": ident, "code": code[i:i + 1024],
                                           "append": i > 0})
            dev.rpc("Script.SetConfig", {"id": ident, "config": {"enable": bool(sc.get("enable"))}})
            if sc.get("enable"):
                try:
                    dev.rpc("Script.Start", {"id": ident})
                except ErreurShelly:
                    pass
            log(f"  ✓ sauvegarde : script « {sc.get('name')} »"
                + (" (démarré)" if sc.get("enable") else ""))
        except Exception as e:
            log(f"  ! script « {sc.get('name')} » non restauré ({e})")
    return redemarrer


def requete(chemin, params):
    """URL d'un réglage Gen1 : chaque caractère spécial encodé en %XX."""
    return chemin + "?" + urllib.parse.urlencode(params, quote_via=urllib.parse.quote)


def decrire(ip, d):
    """D'après la page publique /shelly : (clé, nom, modèle, firmware, infos)."""
    if d.get("gen", 1) == 1:
        mode, genre = d.get("mode"), d.get("type", "?")
        modele = NOMS_GEN1.get(genre, genre) + (" volet" if mode == "roller" else "")
        return ("id:" + d.get("mac", ip), "", modele, version_courte(d.get("fw")),
                {"gen": 1, "mode": mode, "type": genre, "auth": d.get("auth")})
    return ("id:" + d.get("id", ip), d.get("name") or "", d.get("app", ""), d.get("ver", ""),
            {"gen": d.get("gen", 2), "app": d.get("app"), "profile": d.get("profile"),
             "auth": d.get("auth_en")})


def canaux_gen2(st):
    """Sorties d'un appareil Gen2+ (switch:N, cover:N), d'après Shelly.GetStatus."""
    canaux = []
    for cle, v in st.items():
        genre, _, n = cle.partition(":")
        if genre == "switch":
            canaux.append({"type": "switch", "id": int(n), "on": bool(v.get("output")),
                           "w": v.get("apower")})
        elif genre == "cover":
            canaux.append({"type": "cover", "id": int(n), "pos": v.get("current_pos"),
                           "mouv": {"opening": "monte", "closing": "descend"}.get(v.get("state")),
                           "w": v.get("apower")})
    return sorted(canaux, key=lambda c: (c["type"], c["id"]))


def canaux_gen1(st, mode, genre=None):
    """Sorties d'un appareil Gen1, d'après /status."""
    if mode == "roller":
        return [{"type": "cover", "id": i,
                 "pos": r.get("current_pos") if r.get("positioning", True) else None,
                 "mouv": {"open": "monte", "close": "descend"}.get(r.get("state")),
                 "w": r.get("power")}
                for i, r in enumerate(st.get("rollers") or [])]
    compteurs = [] if genre in SANS_MESURE_GEN1 else (st.get("meters") or [])
    return [{"type": "switch", "id": i, "on": bool(r.get("ison")),
             "w": compteurs[i].get("power") if i < len(compteurs) else None}
            for i, r in enumerate(st.get("relays") or [])]


def etat_appareil(p, mdp, timeout=3, avec_signal=False):
    """(sorties, version disponible, secondes depuis le démarrage) d'un appareil installé ;
    avec_signal : en plus, la force du signal Wi-Fi reçu (dBm) et l'adresse (BSSID) du
    point d'accès, "" si l'appareil ne la donne pas (Gen1)."""
    if p.get("gen") == 1:
        st = Shelly1(p["ip"], mdp).get("/status", timeout)
        u = st.get("update") or {}
        maj = version_courte(u.get("new_version")) if u.get("has_update") else None
        res = canaux_gen1(st, p.get("mode"), p.get("type")), maj, st.get("uptime")
        signal, bssid = (st.get("wifi_sta") or {}).get("rssi"), ""
    else:
        st = Shelly(p["ip"], mdp).rpc("Shelly.GetStatus", timeout=timeout)
        sys_ = st.get("sys") or {}
        maj = ((sys_.get("available_updates") or {}).get("stable") or {}).get("version")
        res = canaux_gen2(st), maj, sys_.get("uptime")
        wifi = st.get("wifi") or {}
        signal, bssid = wifi.get("rssi"), (wifi.get("bssid") or "").lower()
    return res + (signal, bssid) if avec_signal else res


def seuil_roaming(p, mdp, timeout=3):
    """Seuil de changement de point d'accès Wi-Fi (dBm), ou None s'il est désactivé."""
    if p.get("gen") == 1:
        roam = Shelly1(p["ip"], mdp).get("/settings", timeout).get("ap_roaming") or {}
        return roam.get("threshold") if roam.get("enabled") else None
    roam = Shelly(p["ip"], mdp).rpc("WiFi.GetConfig", timeout=timeout).get("roam") or {}
    return roam.get("rssi_thr") if (roam.get("interval") or 0) > 0 else None


def duree_courte(s):
    """Durée lisible : « 217 j », « 5 h 12 », « 3 min »."""
    if s is None:
        return ""
    s = int(s)
    if s >= 86400:
        return f"{s // 86400} j {s % 86400 // 3600} h" if s < 10 * 86400 else f"{s // 86400} j"
    if s >= 3600:
        return f"{s // 3600} h {s % 3600 // 60:02d}"
    return f"{s // 60} min"


def texte_sortie(c, court=False):
    if c["type"] == "switch":
        t = "allumée" if c["on"] else "éteinte"
    elif c["mouv"]:
        t = "▲ monte" if c["mouv"] == "monte" else "▼ descend"
    else:
        t = f"volet {c['pos']} %" if c["pos"] is not None else "volet arrêté"
    if not court and c.get("w") is not None and (c["type"] == "switch" or c["mouv"]):
        t += f" · {c['w']:.0f} W"
    return t


def texte_sorties(canaux):
    if not canaux:
        return "—"
    if len(canaux) == 1:
        return texte_sortie(canaux[0])
    return " · ".join(f"{i + 1}: {texte_sortie(c, court=True)}" for i, c in enumerate(canaux))


def commande_mqtt(gen, prefixe, canal, action):
    """Topic et message MQTT d'une commande (action : haut, bas ou stop)."""
    t, n = canal["type"], canal["id"]
    message = {("switch", "haut"): "on", ("switch", "bas"): "off", ("cover", "haut"): "open",
               ("cover", "bas"): "close", ("cover", "stop"): "stop"}[(t, action)]
    if gen == 1:
        return f"{prefixe}/{'relay' if t == 'switch' else 'roller'}/{n}/command", message
    return f"{prefixe}/command/{t}:{n}", message


def commandes_jeedom(gen, prefixe, canaux):
    """Commandes jMQTT : [(titre, [(nom, type, topic, valeur ou chemin JSON)])], notes."""
    sections, plusieurs = [], len(canaux) > 1
    for c in canaux:
        n, suf = c["id"], (f" {c['id'] + 1}" if plusieurs else "")
        volet = c["type"] == "cover"
        if gen == 1:
            base = f"{prefixe}/{'roller' if volet else 'relay'}/{n}"
            if volet:
                cmds = [("Etat" + suf, "info · Autre", base, ""),
                        ("Position" + suf, "info · Numérique", f"{base}/pos", ""),
                        ("Ouvrir" + suf, "action · Défaut", f"{base}/command", "open"),
                        ("Fermer" + suf, "action · Défaut", f"{base}/command", "close"),
                        ("Stop" + suf, "action · Défaut", f"{base}/command", "stop"),
                        ("Aller à" + suf, "action · Curseur", f"{base}/command/pos", "#slider#")]
            else:
                cmds = [("Etat" + suf, "info · Binaire", base, ""),
                        ("On" + suf, "action · Défaut", f"{base}/command", "on"),
                        ("Off" + suf, "action · Défaut", f"{base}/command", "off"),
                        ("Toggle" + suf, "action · Défaut", f"{base}/command", "toggle")]
            if c.get("w") is not None:
                cmds.insert(1, ("Puissance" + suf, "info · Numérique", f"{base}/power", ""))
        else:
            comp = f"{c['type']}:{n}"
            evt, cmd = f"{prefixe}/events/rpc", f"{prefixe}/command/{comp}"
            if volet:
                cmds = [("Etat" + suf, "info · Autre", evt, f"[params]['{comp}'][state]"),
                        ("Position" + suf, "info · Numérique", evt,
                         f"[params]['{comp}'][current_pos]"),
                        ("Ouvrir" + suf, "action · Défaut", cmd, "open"),
                        ("Fermer" + suf, "action · Défaut", cmd, "close"),
                        ("Stop" + suf, "action · Défaut", cmd, "stop"),
                        ("Aller à" + suf, "action · Curseur", f"{prefixe}/rpc",
                         '{"id":1,"src":"%s/jeedom","method":"Cover.GoToPosition",'
                         '"params":{"id":%d,"pos":#slider#}}' % (prefixe, n))]
            else:
                cmds = [("Etat" + suf, "info · Binaire", evt, f"[params]['{comp}'][output]"),
                        ("On" + suf, "action · Défaut", cmd, "on"),
                        ("Off" + suf, "action · Défaut", cmd, "off"),
                        ("Toggle" + suf, "action · Défaut", cmd, "toggle")]
            if c.get("w") is not None:
                cmds.insert(1, ("Puissance" + suf, "info · Numérique", evt,
                                f"[params]['{comp}'][apower]"))
        sections.append((("Volet" if volet else "Sortie") + suf, cmds))
    if gen == 1:
        sections.append(("Adresse IP", [
            ("Demander IP", "action · Défaut", f"{prefixe}/command", "announce"),
            ("IP", "info · Autre", f"{prefixe}/announce", "[ip]")]))
        notes = ("Gen1 : les valeurs sont simples (pas de JSON), laisse le chemin JSON vide.\n"
                 "Etat d'une sortie : on/off (Jeedom le convertit en 1/0). Etat d'un volet : "
                 "open (monte), close (descend) ou stop. Position : 0 = fermé, 100 = ouvert "
                 "(volet calibré).\n"
                 "IP : « Demander IP » fait republier à l'appareil son annonce, qui contient "
                 "son adresse IP.")
    else:
        sections.append(("Adresse IP", [
            ("Demander IP", "action · Défaut", f"{prefixe}/rpc",
             json.dumps({"id": 1, "src": f"{prefixe}/jeedom", "method": "WiFi.GetStatus"})),
            ("IP", "info · Autre", f"{prefixe}/jeedom/rpc", "[result][sta_ip]")]))
        notes = ("Etat : 1 = allumée, 0 = éteinte. L'appareil publie son état sur events/rpc à "
                 "chaque changement. Volet : opening, closing, stopped, open ou closed.\n"
                 "IP : lance « Demander IP » (par exemple depuis un scénario au démarrage de "
                 "Jeedom, puis une fois par jour) : l'appareil répond et l'info IP se remplit.")
    return sections, notes + ("\nAprès avoir sauvegardé dans Jeedom, rafraîchis la page du "
                              "navigateur (F5) pour voir les valeurs à jour.")


# --------------------------------------------------------------------------
# Lecture et écriture de la configuration
# --------------------------------------------------------------------------
def sorties_gen2(cfg):
    """Identifiants des sorties d'après Shelly.GetConfig : ([switch], [cover])."""
    def ids(genre):
        return sorted(int(k.split(":")[1]) for k in cfg if k.startswith(genre + ":"))
    return ids("switch"), ids("cover")


def lire_config(dev):
    sysc = dev.rpc("Sys.GetConfig")
    switchs, _ = sorties_gen2(dev.rpc("Shelly.GetConfig"))
    sw = dev.rpc("Switch.GetConfig", {"id": switchs[0]}) if switchs else {}
    mq = dev.rpc("MQTT.GetConfig")
    cl = dev.rpc("Cloud.GetConfig")
    wf = dev.rpc("WiFi.GetConfig")
    serveur = mq.get("server") or ""
    hote, _, port = serveur.rpartition(":") if ":" in serveur else (serveur, "", "1883")
    nom = ((sysc.get("device") or {}).get("name")
           or dev.rpc("Shelly.GetDeviceInfo").get("name") or "")
    prefixe = mq.get("topic_prefix") or ""
    nt = nom_topic(nom)
    if nt and (prefixe == nt or prefixe.endswith("/" + nt)):
        prefixe = prefixe[:len(prefixe) - len(nt)] + "{nom}"
    cfg = {
        "nom": nom,
        "cloud_off": not cl.get("enable", False),
        "mqtt_on": mq.get("enable", False),
        "mqtt_hote": hote, "mqtt_port": port or "1883",
        "mqtt_user": mq.get("user") or "",
        "mqtt_prefixe": prefixe,
        "wifi_ssid": (wf.get("sta") or {}).get("ssid") or "",
    }
    if sw.get("initial_state") in ETATS_DEMARRAGE.values():
        cfg["demarrage"] = sw["initial_state"]
    if "in_mode" in sw:
        cfg["bouton"] = texte_bouton(sw["in_mode"], 2)
    if "auto_off" in sw:
        cfg["auto_off"] = texte_secondes(sw.get("auto_off_delay") if sw["auto_off"] else 0)
    roam = wf.get("roam")
    if isinstance(roam, dict):
        cfg["roam"] = texte_seuil(roam.get("interval", 0) > 0, roam.get("rssi_thr"))
    return cfg


def extraire_modele(dev):
    """Relit tout ce qui peut être recopié d'une prise vers une autre."""
    info = dev.rpc("Shelly.GetDeviceInfo")
    cfg = dev.rpc("Shelly.GetConfig")
    composants, ignores = {}, []
    for cle, val in cfg.items():
        genre = cle.split(":")[0]
        if genre not in FAMILLES_GEN2 or not isinstance(val, dict):
            ignores.append(cle)
            continue
        if genre == "wifi":  # jamais les réseaux ni les adresses (propres à chacun)
            ap, roam = val.get("ap") or {}, val.get("roam") or {}
            val = {"ap": {k: ap[k] for k in ("enable", "range_extender") if k in ap},
                   "roam": {k: roam[k] for k in ("interval",) if k in roam}}
        composants[cle] = {k: v for k, v in sans_secrets(val).items() if k != "id"}
    try:
        jobs = dev.rpc("Schedule.List").get("jobs", [])
    except ErreurShelly:
        jobs = []
    plannings = [{k: j[k] for k in ("enable", "timespec", "calls") if k in j} for j in jobs]
    return {"id": info["id"], "nom": info.get("name") or info["id"], "app": info.get("app", ""),
            "composants": composants, "plannings": plannings, "ignores": ignores,
            "sorties": sum(c.startswith("switch:") for c in composants)}


def _court(v):
    """Valeur lisible et courte pour le journal et le récapitulatif."""
    if isinstance(v, bool):
        return "oui" if v else "non"
    if v is None:
        return "(aucun)"
    texte = v if isinstance(v, str) else json.dumps(v, ensure_ascii=False)
    return (texte[:70] + "…") if len(texte) > 70 else (texte or "(vide)")


def appliquer_modele(dev, modele, log):
    """Recopie la prise modèle (seulement ce qui diffère) ; rend True si la prise doit
    redémarrer."""
    redemarrer = False
    pareils = 0
    presents = dev.rpc("Shelly.GetConfig")
    composants = dict(modele["composants"])
    # une seule sortie sur le modèle : ses réglages valent pour toutes celles de l'appareil ;
    # plusieurs : chacune pour la sortie de même numéro
    modele_sortie = composants.pop("switch:0", None) if modele.get("sorties", 1) < 2 else None
    sans_objet = []
    switchs, covers = sorties_gen2(presents)
    if modele_sortie is not None:
        if switchs:
            # protections, rallumage… de la sortie du modèle : recopiés sur chaque sortie
            for n in switchs:
                composants[f"switch:{n}"] = modele_sortie
        elif covers:
            log("  ! réglages de sortie (protections…) non recopiés sur un volet")
    for cle, val in composants.items():
        genre, _, n = cle.partition(":")
        if cle not in presents:
            log(f"  ! modèle : {cle} n'existe pas sur cet appareil, ignoré")
            continue
        methode = {"wifi": "WiFi", "matter": "Matter"}.get(
            genre, RPC_GEN2.get(genre, genre.capitalize())) + ".SetConfig"

        def envoyer(config):
            params = {"config": config}
            if n:
                params["id"] = int(n)
            return dev.rpc(methode, params)

        ecarts = []

        def differences(voulu, actuel, chemin):
            """Garde seulement les champs qui diffèrent et que l'appareil possède."""
            garde = {}
            for c, v in voulu.items():
                if c not in actuel:
                    # champ absent de cet appareil (autre modèle)
                    sans_objet.append(COMPOSANTS_COURTS.get(genre, genre) + ", "
                                      + libelle_gen2(genre, chemin + [c]))
                    continue
                if isinstance(v, dict) and isinstance(actuel[c], dict):
                    sous = differences(v, actuel[c], chemin + [c])
                    if sous:
                        garde[c] = sous
                elif actuel[c] != v:
                    garde[c] = v
                    ecarts.append((".".join(chemin + [c]), v, actuel[c]))
            return garde

        def compter(d):
            return sum(compter(v) if isinstance(v, dict) else 1 for v in d.values())

        avant = presents.get(cle) or {}
        diff = differences(val, avant, [])
        pareils += max(0, compter({c: v for c, v in val.items() if c in avant}) - len(ecarts))
        if not diff:
            continue
        val = diff
        quoi = COMPOSANTS_COURTS.get(genre, genre) + (
            f" {int(n) + 1}" if n and sum(x.startswith(genre + ":") for x in presents) > 1
            else "")
        refuses = []
        for c, v, a_ in ecarts:
            # un envoi par réglage : chacun peut être coché ou non dans le récapitulatif,
            # et un réglage refusé n'empêche pas les autres
            conf = v
            for morceau in reversed(c.split(".")):
                conf = {morceau: conf}
            try:
                res = envoyer(conf)
                redemarrer |= bool(res.get("restart_required"))
                log(f"  ✓ {quoi}, {libelle_gen2(genre, c.split('.'))} : {_court(v)} "
                    f"(avant : {_court(a_)})")
            except ErreurShelly:
                refuses.append(libelle_gen2(genre, c.split(".")))
        if refuses:
            log(f"  ! modèle, {quoi} : refusé par cet appareil : {', '.join(refuses)}")
    def sans_id(jobs):
        return [{k: v for k, v in j.items() if k != "id"} for j in jobs or []]

    try:
        plannings_actuels = sans_id(dev.rpc("Schedule.List").get("jobs"))
    except ErreurShelly:
        plannings_actuels = None
    if modele["plannings"] and sans_id(modele["plannings"]) == plannings_actuels:
        pareils += 1
    elif modele["plannings"]:
        try:
            dev.rpc("Schedule.DeleteAll")
            for job in modele["plannings"]:
                dev.rpc("Schedule.Create", job)
            log(f"  ✓ modèle : {len(modele['plannings'])} planning(s) "
                "(ils remplacent ceux de l'appareil)")
        except ErreurShelly as e:
            log(f"  ! modèle : plannings non recopiés ({e})")
    if sans_objet:
        log("  ! n'existe pas sur cet appareil, ignoré : " + ", ".join(dict.fromkeys(sans_objet)))
    log(f"  · modèle : {pareils} réglage(s) déjà identique(s), non renvoyé(s)")
    return redemarrer


def appliquer_config(dev, r, log, avec_wifi, modele=None):
    """Envoie la configuration ; rend True si la prise doit redémarrer."""
    redemarrer = False
    info = dev.rpc("Shelly.GetDeviceInfo")
    if modele and modele.get("gen") == 1:
        log("  · appareil modèle Gen1 : ne s'applique pas à un Gen2+, ignoré "
            "(le formulaire, lui, s'applique)")
    elif modele:
        if info.get("id") == modele["id"]:
            log("  (c'est l'appareil modèle lui-même : rien à recopier)")
        else:
            redemarrer = appliquer_modele(dev, modele, log)
    s = r.get("sauvegarde")
    if s and s.get("gen") != 1 and s.get("config"):
        redemarrer |= appliquer_sauvegarde_gen2(dev, s, log)  # puis le formulaire

    def regle(methode, params, texte):
        nonlocal redemarrer
        res = dev.rpc(methode, params)
        redemarrer |= bool(res.get("restart_required"))
        log("  ✓ " + texte)

    pareils = []  # déjà en place : rien d'envoyé
    tout_avant = dev.rpc("Shelly.GetConfig")
    switchs, covers = sorties_gen2(tout_avant)
    if r["nom"]:
        if ((tout_avant.get("sys") or {}).get("device") or {}).get("name") != r["nom"]:
            regle("Sys.SetConfig", {"config": {"device": {"name": r["nom"]}}},
                  f"nom : {r['nom']}")
        else:
            pareils.append("nom")
        if len(switchs) == 1 and not covers:
            avant = (tout_avant.get(f"switch:{switchs[0]}") or {}).get("name")
            if avant != r["nom"]:
                regle("Switch.SetConfig", {"id": switchs[0], "config": {"name": r["nom"]}},
                      f"nom de la sortie : {r['nom']} (avant : {avant or 'aucun'})")
    if covers and r["demarrage"] is not None:
        log("  · volet : le réglage « retour du courant » ne s'applique pas")
    if switchs:
        actuels = [dev.rpc("Switch.GetConfig", {"id": n}).get("initial_state") for n in switchs]
        if r["demarrage"] is None:
            pass  # décoché dans le formulaire
        elif len(set(actuels)) > 1 and r["demarrage"] == actuels[0]:
            # réglages différents d'une sortie à l'autre, champ non modifié : on n'y touche pas
            log("  · sorties : réglages « retour du courant » différents, conservés")
        else:
            for n, act in zip(switchs, actuels):
                if act == r["demarrage"]:
                    pareils.append("retour du courant" if len(switchs) == 1
                                   else f"sortie {n + 1} au retour du courant")
                    continue
                regle("Switch.SetConfig", {"id": n, "config": {"initial_state": r["demarrage"]}},
                      ("après coupure de courant" if len(switchs) == 1
                       else f"sortie {n + 1}, après coupure de courant")
                      + f" : {r['demarrage_texte']}")
        sw_cfgs = [dev.rpc("Switch.GetConfig", {"id": n}) for n in switchs]
        tout = dev.rpc("Shelly.GetConfig")

        def quelle(n):
            return "" if len(switchs) == 1 else f"sortie {n + 1}, "

        modes = MODES_BOUTON.get(r.get("bouton") or INCHANGE)
        if modes and "in_mode" in sw_cfgs[0]:
            if a_garder([c.get("in_mode") for c in sw_cfgs], modes[1]):
                log("  · sorties : modes du bouton différents, conservés")
            else:
                genre = {"momentary": "button", "follow": "switch", "flip": "switch"}.get(modes[1])
                for n, c in zip(switchs, sw_cfgs):
                    entree = tout.get(f"input:{n}") or {}
                    if genre and entree and entree.get("type") != genre:
                        regle("Input.SetConfig", {"id": n, "config": {"type": genre}},
                              f"{quelle(n)}entrée : {'bouton' if genre == 'button' else 'interrupteur'}")
                    if c.get("in_mode") == modes[1]:
                        pareils.append(f"{quelle(n)}bouton")
                        continue
                    regle("Switch.SetConfig", {"id": n, "config": {"in_mode": modes[1]}},
                          f"{quelle(n)}bouton : {r['bouton']}")
        delai = r.get("auto_off_s")
        if delai is not None and "auto_off" in sw_cfgs[0]:
            actuels = [float(c.get("auto_off_delay") or 0) if c.get("auto_off") else 0.0
                       for c in sw_cfgs]
            if a_garder(actuels, delai):
                log("  · sorties : arrêts automatiques différents, conservés")
            else:
                conf = {"auto_off": True, "auto_off_delay": delai} if delai else {"auto_off": False}
                for n, act in zip(switchs, actuels):
                    if act == float(delai):
                        pareils.append(f"{quelle(n)}arrêt automatique")
                        continue
                    regle("Switch.SetConfig", {"id": n, "config": conf},
                          f"{quelle(n)}arrêt automatique : "
                          + (f"après {texte_secondes(delai)} s" if delai else "jamais"))
    if r["cloud_off"] is None:
        pass  # décoché dans le formulaire
    elif bool((tout_avant.get("cloud") or {}).get("enable")) == (not r["cloud_off"]):
        pareils.append("cloud")
    else:
        regle("Cloud.SetConfig", {"config": {"enable": not r["cloud_off"]}},
              "cloud désactivé" if r["cloud_off"] else "cloud activé")
    mq_avant = dev.rpc("MQTT.GetConfig")
    if r["mqtt_on"] is None:
        pass  # décoché dans le formulaire
    elif r["mqtt_on"]:
        nom = r["nom"] or info.get("name") or info.get("id", "")
        prefixe = prefixe_reel(r["mqtt_prefixe"], nom)
        cfg = {"enable": True, "server": f"{r['mqtt_hote']}:{r['mqtt_port'] or 1883}",
               "user": r["mqtt_user"] or None,
               "topic_prefix": prefixe or None}
        avant = mq_avant.get("topic_prefix") or ""
        change = (not mq_avant.get("enable") or mq_avant.get("server") != cfg["server"]
                  or (mq_avant.get("user") or None) != cfg["user"]
                  or (avant or info.get("id")) != (prefixe or info.get("id")))
        # le mot de passe MQTT ne se relit pas : renvoyé seulement si on le demande, ou si
        # le serveur / l'utilisateur changent
        avec_mdp = bool(r["mqtt_mdp"]) and (change or r.get("mqtt_mdp_envoyer"))
        if avec_mdp:
            cfg["pass"] = r["mqtt_mdp"]
        if change or avec_mdp:
            regle("MQTT.SetConfig", {"config": cfg},
                  f"MQTT : {cfg['server']}, topics " + (prefixe or "(identifiant de l'appareil)")
                  + (" (mot de passe MQTT renvoyé)" if avec_mdp else ""))
        else:
            pareils.append("MQTT")
        if avant and prefixe and avant != prefixe and avant != info.get("id"):
            log(f"  ! les topics changent : {avant}/… devient {prefixe}/… : "
                "mets à jour les topics de cet appareil dans Jeedom")
    elif mq_avant.get("enable"):
        regle("MQTT.SetConfig", {"config": {"enable": False}}, "MQTT désactivé")
    else:
        pareils.append("MQTT désactivé")
    # blancs en trop déjà sur l'appareil (noms, MQTT, même désactivé) : retirés à chaque envoi
    if not r["nom"]:
        n_ = ((tout_avant.get("sys") or {}).get("device") or {}).get("name")
        if blancs_en_trop(n_):
            regle("Sys.SetConfig", {"config": {"device": {"name": n_.strip()}}},
                  f"blanc en trop retiré du nom : « {n_.strip()} »")
    # (la sortie unique a déjà reçu le nouveau nom, s'il y en a un)
    deja = f"switch:{switchs[0]}" if r["nom"] and len(switchs) == 1 and not covers else None
    for k, v in tout_avant.items():
        genre, _, n = k.partition(":")
        if (genre in ("switch", "cover", "input") and n.isdigit() and isinstance(v, dict)
                and k != deja and blancs_en_trop(v.get("name"))):
            regle(f"{genre.capitalize()}.SetConfig",
                  {"id": int(n), "config": {"name": v["name"].strip()}},
                  f"blanc en trop retiré du nom de {k} : « {v['name'].strip()} »")
    if r["mqtt_on"] is not True:  # sinon déjà envoyés sans blancs, juste au-dessus
        propres = {c: mq_avant[c].strip() for c in ("topic_prefix", "server", "user")
                   if blancs_en_trop(mq_avant.get(c))}
        if propres:
            regle("MQTT.SetConfig", {"config": propres}, "blanc en trop retiré (MQTT) : "
                  + ", ".join(f"« {x} »" for x in propres.values()))
    seuil = r.get("roam_dbm")
    if seuil is not None:
        roam = dev.rpc("WiFi.GetConfig").get("roam")
        if isinstance(roam, dict):
            if seuil is False:
                voulu = {"interval": 0}
            else:
                voulu = {"rssi_thr": seuil, "interval": roam.get("interval") or 60}
            if all(roam.get(k) == v for k, v in voulu.items()):
                pareils.append("point d'accès")
            else:
                regle("WiFi.SetConfig", {"config": {"roam": voulu}},
                      "changement de point d'accès : "
                      + (f"sous {seuil} dBm" if seuil is not False else DESACTIVE))
    if pareils:
        log("  · déjà en place, non renvoyé : " + ", ".join(pareils))
    if avec_wifi:
        regle("WiFi.SetConfig", {"config": {"sta": {
            "ssid": r["wifi_ssid"], "pass": r["wifi_mdp"], "enable": True, "ipv4mode": "dhcp"}}},
            f"Wi-Fi : {r['wifi_ssid']}")
    return redemarrer


# --------------------------------------------------------------------------
# Petit client MQTT 3.1.1 (bibliothèque standard uniquement)
# --------------------------------------------------------------------------
class MQTTSimple:
    CODES = {1: "version de protocole refusée", 2: "identifiant refusé",
             3: "serveur indisponible", 4: "utilisateur ou mot de passe MQTT incorrect",
             5: "accès refusé par le serveur"}

    def __init__(self, hote, port, user="", mdp="", timeout=5):
        self.s = socket.create_connection((hote, int(port)), timeout=timeout)
        self.client_id = "shelly-config-" + secrets.token_hex(4)
        self._file = []  # messages arrivés pendant qu'on attendait la réponse à un abonnement
        drapeaux, charge = 0x02, self._chaine(self.client_id)
        if user:
            drapeaux |= 0x80
            charge += self._chaine(user)
            if mdp:
                drapeaux |= 0x40
                charge += self._chaine(mdp)
        entete = self._chaine("MQTT") + bytes([4, drapeaux]) + (30).to_bytes(2, "big")
        self._envoyer(0x10, entete + charge)
        genre, corps = self._lire()
        if genre != 0x20 or len(corps) < 2:
            raise ErreurShelly("réponse inattendue du serveur MQTT")
        if corps[1]:
            raise ErreurShelly("MQTT : " + self.CODES.get(corps[1], f"refus (code {corps[1]})"))

    @staticmethod
    def _chaine(texte):
        b = texte.encode("utf-8")
        return len(b).to_bytes(2, "big") + b

    def _envoyer(self, entete, corps):
        n, longueur = len(corps), bytearray()
        while True:
            octet, n = n % 128, n // 128
            longueur.append(octet | (0x80 if n else 0))
            if not n:
                break
        self.s.sendall(bytes([entete]) + bytes(longueur) + corps)
        self._dernier_envoi = time.time()

    def _signe_de_vie(self):
        """Le serveur coupe un client muet depuis 1,5 × 30 s (keep-alive) : PINGREQ."""
        if time.time() - getattr(self, "_dernier_envoi", 0) > 20:
            self._envoyer(0xC0, b"")

    def _recevoir(self, n):
        donnees = b""
        while len(donnees) < n:
            bloc = self.s.recv(n - len(donnees))
            if not bloc:
                raise ErreurShelly("le serveur MQTT a fermé la connexion")
            donnees += bloc
        return donnees

    def _lire(self):
        entete = self._recevoir(1)[0]
        n, facteur = 0, 1
        while True:
            octet = self._recevoir(1)[0]
            n += (octet & 0x7F) * facteur
            facteur *= 128
            if not octet & 0x80:
                break
        return entete & 0xF0, self._recevoir(n)

    def abonner(self, topic):
        self._envoyer(0x82, (1).to_bytes(2, "big") + self._chaine(topic) + b"\x00")
        fin = time.time() + 5
        while time.time() < fin:
            genre, corps = self._lire()
            if genre == 0x90:
                return
            if genre == 0x30:  # message retenu d'un abonnement précédent : gardé
                self._file.append(self._message(corps))
        raise ErreurShelly("abonnement MQTT sans réponse")

    @staticmethod
    def _message(corps):
        n = int.from_bytes(corps[:2], "big")
        return (corps[2:2 + n].decode("utf-8", "replace"),
                corps[2 + n:].decode("utf-8", "replace"))

    def publier(self, topic, message):
        self._envoyer(0x30, self._chaine(topic) + message.encode("utf-8"))

    def attendre(self, topic, delai):
        """Rend le premier message reçu sur ce topic, ou None."""
        for i, (t_, m) in enumerate(self._file):
            if t_ == topic:
                del self._file[i]
                return m
        fin = time.time() + delai
        while time.time() < fin:
            self._signe_de_vie()
            self.s.settimeout(max(0.1, min(10, fin - time.time())))
            try:
                genre, corps = self._lire()
            except socket.timeout:
                continue
            if genre == 0x30:
                n = int.from_bytes(corps[:2], "big")
                if corps[2:2 + n].decode("utf-8", "replace") == topic:
                    return corps[2 + n:].decode("utf-8", "replace")
        return None

    def messages(self, delai):
        """Rend (topic, message) pour tout ce qui arrive pendant `delai` secondes."""
        while self._file:
            yield self._file.pop(0)
        fin = time.time() + delai
        while time.time() < fin:
            self._signe_de_vie()
            self.s.settimeout(max(0.1, min(10, fin - time.time())))
            try:
                genre, corps = self._lire()
            except socket.timeout:
                continue
            if genre == 0x30:
                n = int.from_bytes(corps[:2], "big")
                yield (corps[2:2 + n].decode("utf-8", "replace"),
                       corps[2 + n:].decode("utf-8", "replace"))

    def fermer(self):
        try:
            self.s.sendall(b"\xe0\x00")
        finally:
            self.s.close()


# --------------------------------------------------------------------------
# Zigbee2MQTT (même serveur MQTT) : retrait d'un appareil remplacé par un Shelly
# --------------------------------------------------------------------------
def z2m_depuis_topic(topic):
    """(base, nom) pour un abonnement jMQTT « zigbee2mqtt/<nom>/# » ; None sinon."""
    t = (topic or "").strip()
    if t.endswith("/#"):
        t = t[:-2]
    base, _, nom = t.partition("/")
    return (base, nom) if base == "zigbee2mqtt" and nom and "/bridge" not in "/" + nom else None


def _mqtt_formulaire(r):
    return MQTTSimple(r["mqtt_hote"], r["mqtt_port"], r["mqtt_user"], r["mqtt_mdp"], timeout=10)


def z2m_appareil(r, base, nom):
    """Fiche de l'appareil dans Zigbee2MQTT (message retenu bridge/devices, lecture seule) ;
    None s'il n'y est plus."""
    mq = _mqtt_formulaire(r)
    try:
        mq.abonner(f"{base}/bridge/devices")
        msg = mq.attendre(f"{base}/bridge/devices", 8)
    finally:
        mq.fermer()
    if msg is None:
        raise ErreurShelly(f"Zigbee2MQTT ne répond pas ({base}/bridge/devices vide)")
    return next((d for d in json.loads(msg) if d.get("friendly_name") == nom), None)


def z2m_retirer(r, base, nom, force):
    """Demande à Zigbee2MQTT de retirer l'appareil. force : effacé de sa liste sans lui
    demander de quitter le réseau (appareil débranché). Rend (ok, message d'erreur)."""
    mq = _mqtt_formulaire(r)
    try:
        reponse = f"{base}/bridge/response/device/remove"
        mq.abonner(reponse)
        transaction = secrets.token_hex(4)
        mq.publier(f"{base}/bridge/request/device/remove",
                   json.dumps({"id": nom, "force": bool(force), "transaction": transaction}))
        fin = time.time() + 30
        while time.time() < fin:
            m = mq.attendre(reponse, fin - time.time())
            if m is None:
                break
            try:
                d = json.loads(m)
            except ValueError:
                continue
            if d.get("transaction") == transaction:
                return d.get("status") == "ok", d.get("error") or ""
        raise ErreurShelly("Zigbee2MQTT n'a pas répondu en 30 s")
    finally:
        mq.fermer()


def piloter_par_mqtt(acces, mdp, canal, action, log):
    """Envoie la commande par MQTT, puis attend que l'appareil confirme, par MQTT.
    Rend la réponse (texte Gen1 ou résultat JSON Gen2+), ou None sans réponse."""
    gen, prefixe = acces["gen"], acces["prefixe"]
    topic, message = commande_mqtt(gen, prefixe, canal, action)
    mq = MQTTSimple(acces["hote"], acces["port"], acces["user"], mdp)
    try:
        log(f"  ✓ connecté au serveur MQTT {acces['hote']}:{acces['port']}")
        if gen == 1:  # l'appareil publie son nouvel état sur ce topic
            ecoute = f"{prefixe}/{'relay' if canal['type'] == 'switch' else 'roller'}/{canal['id']}"
            mq.abonner(ecoute)
            for _ in mq.messages(0.5):  # écarte un éventuel ancien message retenu
                pass
        else:  # on lui demande son état par RPC sur MQTT
            ecoute = f"{mq.client_id}/rpc"
            mq.abonner(ecoute)
        mq.publier(topic, message)
        log(f"  ✓ envoyé « {message} » sur {topic}")
        if gen != 1:
            time.sleep(0.7)
            methode = "Switch.GetStatus" if canal["type"] == "switch" else "Cover.GetStatus"
            mq.publier(f"{prefixe}/rpc", json.dumps({
                "id": 1, "src": mq.client_id, "method": methode, "params": {"id": canal["id"]}}))
        rep = mq.attendre(ecoute, 5)
    finally:
        mq.fermer()
    if rep is None:
        log("  ! pas de confirmation de l'appareil par MQTT")
        return None
    return rep if gen == 1 else (json.loads(rep).get("result") or {})


# --------------------------------------------------------------------------
# Diagnostic : uniquement des LECTURES (aucune action possible)
# --------------------------------------------------------------------------
LECTURES_RPC_MQTT = {"Shelly.GetStatus", "Shelly.GetDeviceInfo", "Sys.GetStatus",
                     "WiFi.GetStatus", "MQTT.GetStatus"}
LECTURES_GEN1_MQTT = {"announce", "update"}  # l'appareil republie son état, rien d'autre
LECTURES_JEEDOM = {"eqLogic::byType", "eqLogic::fullById", "eqLogic::all", "jeeObject::all",
                   "scenario::all", "scenario::export", "cmd::all"}


def publier_lecture(mq, gen, prefixe, message):
    """Publie une demande de LECTURE à un appareil par MQTT ; refuse tout le reste.
    Gen1 : « announce » ou « update » sur <prefixe>/command (jamais relay/N/command).
    Gen2+ : une méthode RPC de lecture de la liste LECTURES_RPC_MQTT."""
    if gen == 1:
        if message not in LECTURES_GEN1_MQTT:
            raise ErreurShelly(f"diagnostic : « {message} » refusé (pas une lecture)")
        mq.publier(f"{prefixe}/command", message)
    else:
        methode = json.loads(message).get("method")
        if methode not in LECTURES_RPC_MQTT:
            raise ErreurShelly(f"diagnostic : {methode} refusé (pas une lecture)")
        mq.publier(f"{prefixe}/rpc", message)


# Réparations proposées par le diagnostic : ce qui sera fait, montré avant accord
REPARATIONS = {
    "cloud_off": "Désactiver le cloud Shelly (un seul réglage envoyé ; aucune sortie "
                 "actionnée).",
    "ap_off": "Couper le Wi-Fi propre de l'appareil (un seul réglage envoyé ; aucune "
              "sortie actionnée). Il reste joignable par le Wi-Fi de la maison.",
    "roam70": "Activer le changement de point d'accès sous -70 dBm (un seul réglage "
              "envoyé ; aucune sortie actionnée).",
    "mqtt_blancs": "Retirer le blanc de ce réglage MQTT (un seul réglage envoyé ; MQTT reste "
                   "activé ou désactivé comme il l'est ; aucune sortie actionnée). Si c'est "
                   "l'identifiant ou le préfixe et que MQTT est activé, les topics changent : "
                   "vérifie ensuite ceux de l'équipement dans Jeedom.",
    "rpc_ntf": "Activer les notifications RPC par MQTT (un seul réglage envoyé). "
               "L'appareil peut demander ensuite un redémarrage.",
    "redemarrer": "Redémarrer l'appareil pour appliquer les réglages en attente. Si une "
                  "sortie est allumée, une seconde confirmation sera demandée.",
    "redemarrer_mqtt": "Redémarrer l'appareil pour relancer sa connexion MQTT (aucun réglage "
                       "envoyé). Si une sortie est allumée, une seconde confirmation sera "
                       "demandée.",
    "box_nom": "Renommer l'appareil dans la Livebox en « {box} » (rien n'est changé sur "
               "l'appareil).",
}


def prefixe_sauvegarde(s):
    """Préfixe des topics d'après une sauvegarde."""
    if s.get("gen") == 1:
        b = s.get("brut") or {}
        return "shellies/" + ((b.get("mqtt") or {}).get("id")
                              or (b.get("device") or {}).get("hostname", ""))
    m = (s.get("config") or {}).get("mqtt") or {}
    return m.get("topic_prefix") or ""


def differences(a, b, chemin="", sortie=None, ignores=("time", "unixtime", "ts", "uptime")):
    """Chemins des valeurs différentes entre deux structures."""
    sortie = [] if sortie is None else sortie
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)):
            if k not in ignores:
                differences(a.get(k), b.get(k), f"{chemin}.{k}" if chemin else str(k),
                            sortie, ignores)
    elif a != b:
        sortie.append(chemin or "(tout)")
    return sortie


_MAC_PASSERELLE = []


def mac_passerelle(ip="192.168.1.1"):
    """Adresse MAC de la box (table ARP de Windows), en minuscules avec « : », ou None.
    Ses points d'accès Wi-Fi ont presque la même (seul le dernier octet change)."""
    if not _MAC_PASSERELLE:
        try:
            sortie = subprocess.run(["arp", "-a", ip], capture_output=True,
                                    creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
                                    timeout=5).stdout.decode("cp850", "replace")
            m = re.search(r"([0-9a-fA-F]{2}(?:[-:][0-9a-fA-F]{2}){5})", sortie)
            _MAC_PASSERELLE.append(m.group(1).replace("-", ":").lower() if m else None)
        except Exception:
            _MAC_PASSERELLE.append(None)
    return _MAC_PASSERELLE[0]


IP_EN_DUR = re.compile(r"(?<![\d.])((?:10|172\.(?:1[6-9]|2\d|3[01])|192\.168)"
                       r"(?:\.\d{1,3}){2,3})(?![\d.])")


def adresses_en_dur(s, gen1):
    """Adresses IP du réseau local écrites dans les actions (Gen1), webhooks, scripts
    ou KVS (Gen2+) : {ip: {où}}."""
    trouvees = {}

    def chercher(texte, ou):
        for ip in IP_EN_DUR.findall(texte or ""):
            if ip.count(".") == 3:
                trouvees.setdefault(ip, set()).add(ou)

    if gen1:
        for nom, entrees in (s.get("actions") or {}).items():
            for e in entrees or []:
                if e.get("enabled"):
                    for u in e.get("urls") or []:
                        chercher(u if isinstance(u, str) else (u or {}).get("url"),
                                 f"action {nom}")
    else:
        for h in s.get("webhooks") or []:
            if h.get("enable", True):
                chercher(json.dumps(h.get("urls") or []), f"webhook {h.get('name') or ''}")
        for sc in s.get("scripts") or []:
            chercher(sc.get("code"), f"script {sc.get('name')}"
                     + ("" if sc.get("enable") else " (arrêté)"))
        chercher(json.dumps(s.get("kvs") or {}), "KVS")
    return trouvees


# Noms d'appareils du réseau local : xxx.home / .lan / .local, nom d'usine d'un Shelly
NOM_LOCAL = re.compile(r"\b[a-z0-9][a-z0-9-]*\.(?:home|lan|local)\b"
                       r"|\bshelly[a-z0-9]*-[0-9a-f]{6,12}\b", re.I)
URL_HOTE = re.compile(r"\b(?:https?|wss?|mqtts?)://([^/:?#\s\"'\\]+)", re.I)


def _nom_local(hote):
    """True si hote est un nom du réseau local (pas une adresse IP ni un nom Internet)."""
    hote = (hote or "").strip().rstrip(".").lower()
    if not hote or re.fullmatch(r"[\d.]+", hote) or ":" in hote:
        return False
    return "." not in hote or hote.endswith((".home", ".lan", ".local"))


def noms_en_dur(s, gen1):
    """Noms d'appareils du réseau local écrits dans le serveur MQTT, les actions (Gen1),
    webhooks, scripts ou KVS (Gen2+) : {nom: {où}}. Un Shelly les fait résoudre par la
    box : si elle ne les connaît plus, l'appel échoue."""
    trouves = {}

    def chercher(texte, ou):
        texte = texte or ""
        noms = {h for h in URL_HOTE.findall(texte) if _nom_local(h)}
        noms |= set(NOM_LOCAL.findall(texte))
        for n in noms:
            trouves.setdefault(n.lower(), set()).add(ou)

    if gen1:
        mq = ((s.get("brut") or {}).get("mqtt") or {})
        for nom, entrees in (s.get("actions") or {}).items():
            for e in entrees or []:
                if e.get("enabled"):
                    for u in e.get("urls") or []:
                        chercher(u if isinstance(u, str) else (u or {}).get("url"),
                                 f"action {nom}")
    else:
        mq = ((s.get("config") or {}).get("mqtt") or {})
        for h in s.get("webhooks") or []:
            if h.get("enable", True):
                chercher(json.dumps(h.get("urls") or []), f"webhook {h.get('name') or ''}")
        for sc in s.get("scripts") or []:
            chercher(sc.get("code"), f"script {sc.get('name')}"
                     + ("" if sc.get("enable") else " (arrêté)"))
        chercher(json.dumps(s.get("kvs") or {}), "KVS")
    if mq.get("enable"):
        hote = (mq.get("server") or "").rsplit(":", 1)[0]
        if _nom_local(hote):
            trouves.setdefault(hote.lower(), set()).add("serveur MQTT")
    return trouves


_RESOLUS = {}


def _dns_box(nom, genre, serveur, timeout):
    """Question posée directement au DNS de la box. genre : 1 (nom → adresse IPv4) ou 12
    (adresse → nom). Rend la première réponse, "" si la box ne connaît pas, None si elle n'a
    pas répondu."""
    import random
    import struct
    ident = random.randint(0, 0xFFFF)
    try:
        question = b"".join(bytes([len(x)]) + x.encode("ascii") for x in nom.split(".") if x)
    except (UnicodeEncodeError, ValueError):
        return ""
    paquet = struct.pack(">HHHHHH", ident, 0x0100, 1, 0, 0, 0) + question + b"\0" \
        + struct.pack(">HH", genre, 1)

    def lire_nom(pos):
        """(nom, position après lui) ; un nom peut renvoyer plus haut dans la réponse."""
        morceaux, suite = [], None
        for _ in range(64):  # réponse abîmée : pas de boucle sans fin
            n = rep_[pos]
            if n == 0:
                return ".".join(morceaux), suite or pos + 1
            if n & 0xC0 == 0xC0:
                suite = suite or pos + 2
                pos = (n & 0x3F) << 8 | rep_[pos + 1]
            else:
                morceaux.append(rep_[pos + 1:pos + 1 + n].decode("utf-8", "replace"))
                pos += n + 1
        raise ValueError("nom DNS illisible")

    so = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        so.settimeout(timeout)
        so.sendto(paquet, (serveur, 53))
        rep_, _ = so.recvfrom(1500)
        rid, _, nq, nr = struct.unpack(">HHHH", rep_[:8])
        if rid != ident:
            return None
        pos = 12
        for _ in range(nq):
            pos = lire_nom(pos)[1] + 4
        for _ in range(nr):
            pos = lire_nom(pos)[1]
            typ, _, _, lg = struct.unpack(">HHIH", rep_[pos:pos + 10])
            pos += 10
            if typ == genre:
                return (".".join(str(b) for b in rep_[pos:pos + 4]) if genre == 1
                        else lire_nom(pos)[0])
            pos += lg
        return ""
    except Exception:
        return None
    finally:
        so.close()


def resoudre_par_box(nom, serveur="192.168.1.1", timeout=2):
    """Adresse IPv4 que donne le DNS de la box pour ce nom, tel quel (comme le demande un
    Shelly, sans ajouter .home), ou None. Résultat gardé pendant la session du diagnostic."""
    if (nom, serveur) not in _RESOLUS:
        _RESOLUS[(nom, serveur)] = _dns_box(nom, 1, serveur, timeout) or None
    return _RESOLUS[(nom, serveur)]


def nom_dns(ip, serveur="192.168.1.1", timeout=2):
    """Nom que le DNS de la box donne à cette adresse, sans « .home » (la box répond avec ou
    sans), "" si aucun, None si elle n'a pas répondu. Sans mot de passe."""
    if not re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip or ""):
        return ""
    nom = _dns_box(".".join(reversed(ip.split("."))) + ".in-addr.arpa", 12, serveur, timeout)
    return nom and nom.removesuffix(".home")


def nom_dns_valide(texte):
    """Nom DNS tapé, mis en forme : sans « .home », en minuscules (majuscules et minuscules
    sont équivalentes pour le DNS). None s'il contient autre chose que lettres sans accent,
    chiffres et tirets."""
    nom = texte.strip().lower().removesuffix(".home")
    return nom if re.fullmatch(r"[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?", nom) else None


def mise_a_jour_ou_redemarrage(dev, redemarrer, maj, log):
    if maj:
        try:
            dispo = dev.rpc("Shelly.CheckForUpdate", timeout=20)
        except ErreurShelly as e:
            log(f"  ! recherche de mise à jour impossible ({e})")
            dispo = {}
        if "stable" in dispo:
            version = dispo["stable"].get("version", "?")
            dev.rpc("Shelly.Update", {"stage": "stable"})
            log(f"  ✓ mise à jour vers {version} lancée : l'appareil redémarre seul (1 à 2 min)")
            return
        log("  ✓ firmware déjà à jour (version stable)")
    if redemarrer:
        dev.rpc("Shelly.Reboot")
        log("  ✓ redémarrage de l'appareil pour appliquer les réglages")


# --------------------------------------------------------------------------
# Coffre de Windows (Gestionnaire d'identification) pour les mots de passe
# --------------------------------------------------------------------------
NOMS_MDP = {"mdp": "Mot de passe", "ancien_mdp": "Ancien mot de passe",
            "mqtt_mdp": "Mot de passe MQTT", "wifi_mdp": "Mot de passe Wi-Fi"}
MDP_COFFRE = ("mdp", "mqtt_mdp", "wifi_mdp")  # jamais l'« ancien mot de passe »


def _api_coffre():
    import ctypes
    from ctypes import wintypes

    class CREDENTIAL(ctypes.Structure):
        _fields_ = [("Flags", wintypes.DWORD), ("Type", wintypes.DWORD),
                    ("TargetName", wintypes.LPWSTR), ("Comment", wintypes.LPWSTR),
                    ("LastWritten", wintypes.FILETIME), ("CredentialBlobSize", wintypes.DWORD),
                    ("CredentialBlob", ctypes.POINTER(ctypes.c_ubyte)),
                    ("Persist", wintypes.DWORD), ("AttributeCount", wintypes.DWORD),
                    ("Attributes", ctypes.c_void_p), ("TargetAlias", wintypes.LPWSTR),
                    ("UserName", wintypes.LPWSTR)]
    return ctypes, CREDENTIAL, ctypes.WinDLL("advapi32", use_last_error=True)


def _cible(cle):
    return f"Shelly config/{cle}"


def _brut_ecrire(cle, valeur):
    try:
        ctypes, CREDENTIAL, api = _api_coffre()
        donnees = valeur.encode("utf-16-le")
        tampon = (ctypes.c_ubyte * len(donnees)).from_buffer_copy(donnees)
        c = CREDENTIAL(Type=1, TargetName=_cible(cle), UserName="admin",
                       CredentialBlobSize=len(donnees), CredentialBlob=tampon,
                       Persist=2)  # 1 = générique, 2 = gardé sur ce PC pour ce compte
        api.CredWriteW(ctypes.byref(c), 0)
    except Exception:
        pass


def _brut_lire(cle):
    try:
        ctypes, CREDENTIAL, api = _api_coffre()
        p = ctypes.POINTER(CREDENTIAL)()
        if not api.CredReadW(_cible(cle), 1, 0, ctypes.byref(p)):
            return ""
        try:
            c = p.contents
            return bytes(c.CredentialBlob[:c.CredentialBlobSize]).decode("utf-16-le")
        finally:
            api.CredFree(p)
    except Exception:
        return ""


def _brut_lister(prefixe):
    """Entrées du coffre « Shelly config/<prefixe>… », telles qu'écrites : {suffixe: valeur}."""
    res = {}
    try:
        ctypes, CREDENTIAL, api = _api_coffre()
        from ctypes import wintypes
        n = wintypes.DWORD()
        tab = ctypes.POINTER(ctypes.POINTER(CREDENTIAL))()
        if not api.CredEnumerateW(_cible(prefixe) + "*", 0, ctypes.byref(n), ctypes.byref(tab)):
            return res
        try:
            debut = len(_cible(prefixe))
            for i in range(n.value):
                c = tab[i].contents
                res[c.TargetName[debut:]] = bytes(
                    c.CredentialBlob[:c.CredentialBlobSize]).decode("utf-16-le")
        finally:
            api.CredFree(tab)
    except Exception:
        pass
    return res


def coffre_effacer(cle):
    try:
        _, _, api = _api_coffre()
        api.CredDeleteW(_cible(cle), 1, 0)
    except Exception:
        pass


# --------------------------------------------------------------------------
# Chiffrement des secrets par un mot de passe maître
# Le coffre de Windows, seul, se lit en clair par tout programme lancé sous la session :
# chaque secret y est donc chiffré. La clé dérive du mot de passe maître (scrypt), qui
# n'est écrit nulle part ; le coffre ne garde que le sel et de quoi vérifier la saisie.
# Chiffrement : flux HMAC-SHA256 en mode compteur, puis HMAC-SHA256 du nom de l'entrée,
# du nonce et du texte chiffré (une valeur ne peut pas être déplacée sur une autre entrée).
# --------------------------------------------------------------------------
ENTREE_MAITRE = "maitre"
CHIFFRE = "v1:"
_MAITRE = {"cles": None}  # (clé de chiffrement, clé d'authentification) ; None : verrouillé


def _deriver(mdp, sel):
    k = hashlib.scrypt(mdp.encode("utf-8"), salt=sel, n=2 ** 15, r=8, p=1,
                       maxmem=64 * 1024 * 1024, dklen=64)
    return k[:32], k[32:]


def _flux(cle, nonce, n):
    blocs = bytearray()
    i = 0
    while len(blocs) < n:
        blocs += hmac.new(cle, nonce + i.to_bytes(8, "big"), hashlib.sha256).digest()
        i += 1
    return bytes(blocs[:n])


def chiffrer(cles, nom, texte):
    kc, ka = cles
    nonce = secrets.token_bytes(16)
    clair = texte.encode("utf-8")
    ct = bytes(x ^ y for x, y in zip(clair, _flux(kc, nonce, len(clair))))
    sceau = hmac.new(ka, nom.encode("utf-8") + b"\0" + nonce + ct, hashlib.sha256).digest()
    return CHIFFRE + base64.b64encode(nonce + ct + sceau).decode("ascii")


def dechiffrer(cles, nom, valeur):
    """Texte en clair ; ValueError si la valeur n'est pas chiffrée ou a été altérée."""
    if not valeur.startswith(CHIFFRE):
        raise ValueError("valeur non chiffrée")
    kc, ka = cles
    brut = base64.b64decode(valeur[len(CHIFFRE):])
    nonce, ct, sceau = brut[:16], brut[16:-32], brut[-32:]
    attendu = hmac.new(ka, nom.encode("utf-8") + b"\0" + nonce + ct, hashlib.sha256).digest()
    if len(brut) < 48 or not hmac.compare_digest(sceau, attendu):
        raise ValueError("valeur altérée ou autre mot de passe maître")
    return bytes(x ^ y for x, y in zip(ct, _flux(kc, nonce, len(ct)))).decode("utf-8")


def maitre_existe():
    return bool(_brut_lire(ENTREE_MAITRE))


def coffre_ouvert():
    return _MAITRE["cles"] is not None


def _verif(cles):
    return hmac.new(cles[1], b"Shelly config : mot de passe maitre", hashlib.sha256).digest()


def deverrouiller(mdp):
    """True si le mot de passe maître est le bon (le coffre est alors ouvert)."""
    try:
        _, sel, verif = _brut_lire(ENTREE_MAITRE).split(":")
        cles = _deriver(mdp, base64.b64decode(sel))
    except Exception:
        return False
    if not hmac.compare_digest(_verif(cles), base64.b64decode(verif)):
        return False
    _MAITRE["cles"] = cles
    return True


TUYAU = "SHELLYCONFIG_COFFRE"  # variable d'environnement : une clé attend sur l'entrée standard


def recevoir_cles():
    """Ouvre le coffre avec la clé donnée par le programme qui a lancé celui-ci, une seule fois.
    False s'il n'y en a pas ou si elle n'est pas la bonne."""
    if not os.environ.pop(TUYAU, ""):
        return False
    try:
        recu = b""
        while len(recu) < 64:
            morceau = os.read(0, 64 - len(recu))
            if not morceau:
                break
            recu += morceau
        cles = recu[:32], recu[32:]
        if not hmac.compare_digest(_verif(cles),
                                   base64.b64decode(_brut_lire(ENTREE_MAITRE).split(":")[2])):
            return False
    except (OSError, ValueError, IndexError):
        return False
    _MAITRE["cles"] = cles
    return True


def _poser_maitre(mdp):
    sel = secrets.token_bytes(16)
    cles = _deriver(mdp, sel)
    _brut_ecrire(ENTREE_MAITRE, "scrypt:" + base64.b64encode(sel).decode("ascii") + ":"
                 + base64.b64encode(_verif(cles)).decode("ascii"))
    _MAITRE["cles"] = cles


def creer_maitre(mdp):
    """Premier mot de passe maître : les secrets déjà dans le coffre, en clair, sont
    chiffrés. Rend leur nombre."""
    anciens = {k: v for k, v in _brut_lister("").items()
               if k != ENTREE_MAITRE and v and not v.startswith(CHIFFRE)}
    _poser_maitre(mdp)
    for k, v in anciens.items():
        coffre_ecrire(k, v)
    return len(anciens)


def changer_maitre(nouveau):
    """Rechiffre tous les secrets avec un nouveau mot de passe maître (coffre ouvert)."""
    tous = {k: coffre_lire(k) for k in _brut_lister("") if k != ENTREE_MAITRE}
    _poser_maitre(nouveau)
    for k, v in tous.items():
        if v:
            coffre_ecrire(k, v)
        else:
            coffre_effacer(k)


def oublier_tout():
    """Mot de passe maître oublié : tous les secrets du programme sont effacés."""
    for k in _brut_lister(""):
        coffre_effacer(k)
    _MAITRE["cles"] = None


def coffre_ecrire(cle, valeur):
    """Secret chiffré ; coffre verrouillé : rien n'est écrit (jamais en clair)."""
    if _MAITRE["cles"] is not None:
        _brut_ecrire(cle, chiffrer(_MAITRE["cles"], cle, valeur))


def coffre_lire(cle):
    """Secret déchiffré ; "" si absent, coffre verrouillé ou valeur non chiffrée."""
    if _MAITRE["cles"] is None:
        return ""
    try:
        return dechiffrer(_MAITRE["cles"], cle, _brut_lire(cle))
    except Exception:
        return ""


def coffre_lister(prefixe):
    """Secrets « Shelly config/<prefixe>… » déchiffrés : {suffixe: valeur}."""
    if _MAITRE["cles"] is None:
        return {}
    res = {}
    for k, v in _brut_lister(prefixe).items():
        try:
            res[k] = dechiffrer(_MAITRE["cles"], prefixe + k, v)
        except Exception:
            pass
    return res


# --------------------------------------------------------------------------
# Fenêtre
# --------------------------------------------------------------------------
# --------------------------------------------------------------------------
# Jeedom : équipements du plugin jMQTT, par l'API JSON-RPC de Jeedom
# La clé API (générale) n'est jamais écrite en clair (voir _garder_session).
# --------------------------------------------------------------------------
JEEDOM = {"hote": ""}  # adresse de Jeedom (réglage « jeedom_hote ») ; vide : pas encore donnée
# mot de passe de la box pour y mettre le nom : renoncer ne saute que cette étape
BOUTONS_NOM_BOX = ("Changer le nom dans la Livebox", "Ne pas changer le nom dans la Livebox")


def adresse_jeedom(texte):
    """Adresse tapée ou copiée du navigateur → « jeedom », « 192.168.1.20:8080 »,
    « https://jeedom.local »… ; None si ce n'en est pas une."""
    x = texte.strip()
    if x.lower().startswith("http://"):
        x = x[7:]
    x = re.split(r"/(?:index\.php|core/)|[?#]", x)[0].rstrip("/")
    return x if re.fullmatch(r"(?:https://)?[A-Za-z0-9][\w.-]*(?::\d{1,5})?(?:/[\w.~-]+)*", x) else None


class Jeedom:
    def __init__(self, cle, hote=None):
        hote = hote or JEEDOM["hote"]
        if not hote:
            raise ErreurShelly("adresse de Jeedom inconnue : menu Configuration")
        base = hote if hote.startswith("https://") else f"http://{hote}"
        self.url = f"{base}/core/api/jeeApi.php"
        self.cle, self.n = cle, 0

    def appel(self, methode, **params):
        self.n += 1
        corps = json.dumps({"jsonrpc": "2.0", "id": self.n, "method": methode,
                            "params": dict(params, apikey=self.cle)}).encode("utf-8")
        req = urllib.request.Request(self.url, data=corps,
                                     headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                rep = json.loads(r.read().decode("utf-8"))
        except urllib.error.URLError as e:
            raise ErreurShelly(f"Jeedom injoignable ({e}) ; son adresse se change dans le menu "
                               "Configuration")
        if "error" in rep:
            msg = (rep["error"] or {}).get("message", rep["error"])
            if "autoris" in str(msg):
                msg = (f"{msg} : vérifie la clé API générale (pas celle d'un plugin). "
                       "Attention : Jeedom bannit l'adresse après quelques échecs.")
            raise ErreurShelly(f"Jeedom ({methode}) : {msg}")
        return rep["result"]


class JeedomLecture(Jeedom):
    """Jeedom en lecture seule : toute autre méthode est refusée."""
    def appel(self, methode, **params):
        if methode not in LECTURES_JEEDOM:
            raise ErreurShelly(f"diagnostic : Jeedom {methode} refusé (pas une lecture)")
        return super().appel(methode, **params)


def usages_jeedom(jd, log):
    """Où les commandes sont citées : scénarios (par nom « #[objet][équipement][commande]# » ou
    par numéro « #id# ») et autres commandes (virtuels, calculs). Lecture seule.
    Rend {"humain": {nom: [où]}, "id": {id: [où]}}."""
    humain, par_id = {}, {}
    scenarios = jd.appel("scenario::all")
    log(f"  recherche des usages dans {len(scenarios)} scénario(s)…")
    for sc in scenarios:
        texte = json.dumps(jd.appel("scenario::export", id=sc["id"]), ensure_ascii=False)
        ou = f"scénario « {sc.get('name')} »"
        for h in set(re.findall(r"#\[[^\]#]+\]\[[^\]#]+\]\[[^\]#]+\]#", texte)):
            humain.setdefault(h, []).append(ou)
        for i in set(re.findall(r"#(\d+)#", texte)):
            par_id.setdefault(i, []).append(ou)
    try:
        noms_eq = {str(e["id"]): e.get("name") for e in jd.appel("eqLogic::all")}
    except ErreurShelly:
        noms_eq = {}
    ids = set()
    for c in jd.appel("cmd::all"):
        ids.add(str(c.get("id")))
        texte = json.dumps([c.get("configuration") or {}, c.get("value") or ""],
                           ensure_ascii=False)
        ou = (f"commande « {c.get('name')} » de "
              f"{noms_eq.get(str(c.get('eqLogic_id')), 'équipement n° ' + str(c.get('eqLogic_id')))}")
        for i in set(re.findall(r"#(\d+)#", texte)):
            if i != str(c.get("id")):
                par_id.setdefault(i, []).append(ou)
    return {"humain": humain, "id": par_id, "ids": ids}


def resume_equipement(e, objets):
    """Ce que le formulaire montre d'un équipement Jeedom. objets : {numéro: nom}."""
    cat = e.get("category") or {}
    if isinstance(cat, str):
        try:
            cat = json.loads(cat)
        except ValueError:
            cat = {}
    actives = [t for k, t in CATEGORIES_JEEDOM.items()
               if isinstance(cat, dict) and str(cat.get(k)) == "1"]
    return {"id": str(e["id"]), "jeedom_nom": e.get("name") or "",
            "jeedom_piece": objets.get(str(e.get("object_id")), ""),
            "jeedom_categorie": ", ".join(actives),
            "jeedom_visible": str(e.get("isVisible")) == "1"}


def abonnement(e):
    """Topic écouté par un équipement jMQTT."""
    return ((e.get("configuration") or {}).get("auto_add_topic") or "").strip()


def regler_equipement(jd, ident, voulu, objets):
    """Écrit nom, pièce, catégorie, visibilité (clés de LIGNES_JEEDOM) d'un équipement jMQTT,
    puis relit. La liste des commandes n'est pas envoyée : Jeedom n'y touche pas.
    Rend (résumé relu, commandes disparues)."""
    avant = jd.appel("eqLogic::fullById", id=ident)
    r0 = resume_equipement(avant, objets)
    nom = voulu.get("jeedom_nom", r0["jeedom_nom"])
    params = {"eqType_name": "jMQTT", "id": ident, "name": nom}
    objet = str(avant.get("object_id") or "")
    if "jeedom_piece" in voulu:
        objet = next((i for i, n in objets.items() if n == voulu["jeedom_piece"]), None)
        if objet is None:
            raise ErreurShelly(f"la pièce « {voulu['jeedom_piece']} » n'existe plus dans Jeedom")
        params["object_id"] = objet
    if "jeedom_categorie" in voulu:
        params["category"] = {k: "1" if n == voulu["jeedom_categorie"] else "0"
                              for k, n in CATEGORIES_JEEDOM.items()}
    if "jeedom_visible" in voulu:
        params["isVisible"] = "1" if voulu["jeedom_visible"] else "0"
    # Jeedom refuse deux équipements de même nom dans la même pièce
    double = next((e for e in jd.appel("eqLogic::all") if str(e["id"]) != str(ident)
                   and (e.get("name") or "").casefold() == nom.casefold()
                   and str(e.get("object_id") or "") == objet), None)
    if double:
        raise ErreurShelly(f"un autre équipement s'appelle déjà « {nom} » dans la pièce "
                           f"{objets.get(objet, 'Aucun')} (n° {double['id']}) : rien n'est changé")
    jd.appel("eqLogic::save", **params)
    apres = jd.appel("eqLogic::fullById", id=ident)
    restent = {str(c["id"]) for c in apres.get("cmds") or []}
    perdues = [c["name"] for c in avant.get("cmds") or [] if str(c["id"]) not in restent]
    if abonnement(apres) != abonnement(avant):
        perdues.append(f"abonnement {abonnement(avant)}")
    return resume_equipement(apres, objets), perdues


def references_cassees(c, ids):
    """Numéros de commande cités par c (« #6830# » dans son message, bouton relié à son
    état) qui n'existent plus dans Jeedom. ids : numéros existants (None : non lus)."""
    if not ids:
        return []
    cf = c.get("configuration") or {}
    refs = re.findall(r"#(\d+)#", cf.get("request") or "")
    if c.get("type") == "action" and str(c.get("value") or "").isdigit():
        refs.append(str(c["value"]))
    return sorted({r for r in refs if r not in ids}, key=int)


def usage_commande(usages, c, eq, objets):
    """Liste des endroits où la commande c de l'équipement eq est utilisée."""
    if not usages:
        return []
    objet = objets.get(str(eq.get("object_id")), "Aucun") if eq.get("object_id") else "Aucun"
    h = f"#[{objet}][{eq['name']}][{c['name']}]#"
    return sorted(set(usages["humain"].get(h, []) + usages["id"].get(str(c["id"]), [])))


def _norm_json(chemin):
    """« [params]['switch:0'][output] » et « [params][switch:0][output] » sont équivalents."""
    return re.sub(r"[\s'\"]", "", chemin or "")


def _norm_req(requete):
    """Message envoyé, comparé sans tenir compte de la mise en forme ni de « id »/« src ».
    Une valeur que Jeedom remplace à l'envoi (#slider#, #message#, #6830# : valeur d'une
    autre commande…) compte pour une seule et même valeur."""
    requete = re.sub(r'#[^#\s"]+#', "#valeur#", requete or "")
    try:
        v = json.loads(requete)
    except (TypeError, ValueError):
        return (requete or "").strip()
    if isinstance(v, dict):
        v = {k: x for k, x in v.items() if k not in ("id", "src")}
    return json.dumps(v, sort_keys=True)


def _rpc(prefixe, methode, params=None):
    d = {"id": 1, "src": f"{prefixe}/jeedom", "method": methode}
    if params:
        d["params"] = params
    return json.dumps(d, separators=(",", ":"))


def catalogue_jeedom(gen, prefixe, canaux):
    """Commandes jMQTT de référence pour un appareil (voir README, « Équipement Jeedom »).
    Chaque entrée : cle, nom, type, sous_type, topic, json (info) ou req (action), base
    (proposée à la création), unite, options, variantes (autres écritures équivalentes)."""
    P = prefixe
    plusieurs = len(canaux) > 1
    cat = []

    def ajoute(cle, nom, type_, sous, topic, val="", base=False, unite="", variantes=(),
               options=None):
        e = {"cle": cle, "nom": nom, "type": type_, "sous_type": sous, "topic": topic,
             "base": base, "unite": unite, "options": options or {},
             "variantes": [(topic, val)] + list(variantes)}
        # bouton relié à son état (le widget de Jeedom affiche l'état sur le bouton)
        if type_ == "action" and ":" in cle:
            n_ = cle.split(":")[1]
            e["lien"] = f"etat:{n_}" if cle.split(":")[0] in ("on", "off", "toggle") \
                else f"position:{n_}"
        e["json" if type_ == "info" else "req"] = val
        cat.append(e)

    for c in canaux:
        n = c["id"]
        s = f" {n + 1}" if plusieurs else ""
        mesure = c.get("w") is not None
        if gen == 1 and c["type"] == "switch":
            R = f"{P}/relay/{n}"
            ajoute(f"etat:{n}", "Etat" + s, "info", "binary", R, base=True)
            for act, nom in (("on", "On"), ("off", "Off"), ("toggle", "Toggle")):
                ajoute(f"{act}:{n}", nom + s, "action", "other", R + "/command", act, base=True)
            if mesure:
                ajoute(f"puissance:{n}", "Puissance" + s, "info", "numeric", R + "/power",
                       unite="W")
                ajoute(f"energie:{n}", "Énergie" + s, "info", "numeric", R + "/energy",
                       unite="Wmin")
        elif gen == 1 and c["type"] == "cover":
            V = f"{P}/roller/{n}"
            ajoute(f"position:{n}", "Position" + s, "info", "numeric", V + "/pos", base=True,
                   unite="%")
            for act, nom in (("open", "Ouvrir"), ("close", "Fermer"), ("stop", "Stop")):
                ajoute(f"{act}:{n}", nom + s, "action", "other", V + "/command", act, base=True)
            ajoute(f"aller:{n}", "Aller à la position" + s, "action", "slider",
                   V + "/command/pos", "#slider#", base=True,
                   options={"minValue": "0", "maxValue": "100"})
            ajoute(f"mouvement:{n}", "Mouvement" + s, "info", "string", V)
            ajoute(f"puissance:{n}", "Puissance" + s, "info", "numeric", V + "/power", unite="W")
        elif gen != 1 and c["type"] == "switch":
            ev, st = f"{P}/events/rpc", f"{P}/status/switch:{n}"
            ajoute(f"etat:{n}", "Etat" + s, "info", "binary", ev,
                   f"[params]['switch:{n}'][output]", base=True, variantes=[(st, "[output]")])
            for act, nom, on in (("on", "On", True), ("off", "Off", False)):
                ajoute(f"{act}:{n}", nom + s, "action", "other", f"{P}/command/switch:{n}", act,
                       base=True, variantes=[(f"{P}/rpc", _rpc(P, "Switch.Set",
                                                               {"id": n, "on": on}))])
            ajoute(f"toggle:{n}", "Toggle" + s, "action", "other", f"{P}/command/switch:{n}",
                   "toggle", base=True)
            if mesure:
                for cle, nom, champ, unite in (("puissance", "Puissance", "[apower]", "W"),
                                               ("tension", "Tension", "[voltage]", "V"),
                                               ("energie", "Énergie", "[aenergy][total]", "Wh")):
                    ajoute(f"{cle}:{n}", nom + s, "info", "numeric", ev,
                           f"[params]['switch:{n}']{champ}", unite=unite,
                           variantes=[(st, champ)])
        elif gen != 1 and c["type"] == "cover":
            ev, st, comp = f"{P}/events/rpc", f"{P}/status/cover:{n}", f"'cover:{n}'"
            ajoute(f"position:{n}", "Position" + s, "info", "numeric", ev,
                   f"[params][{comp}][current_pos]", base=True, unite="%",
                   variantes=[(st, "[current_pos]")])
            for act, nom in (("open", "Ouvrir"), ("close", "Fermer"), ("stop", "Stop")):
                ajoute(f"{act}:{n}", nom + s, "action", "other", f"{P}/command/cover:{n}", act,
                       base=True)
            ajoute(f"aller:{n}", "Aller à la position" + s, "action", "slider", f"{P}/rpc",
                   '{"id":1,"src":"%s/jeedom","method":"Cover.GoToPosition",'
                   '"params":{"id":%d,"pos":#slider#}}' % (P, n), base=True,
                   options={"minValue": "0", "maxValue": "100"})
            ajoute(f"mouvement:{n}", "Mouvement" + s, "info", "string", ev,
                   f"[params][{comp}][state]", variantes=[(st, "[state]")])
            if mesure:
                ajoute(f"puissance:{n}", "Puissance" + s, "info", "numeric", ev,
                       f"[params][{comp}][apower]", unite="W", variantes=[(st, "[apower]")])
    if gen == 1:
        ajoute("ip", "IP", "info", "string", f"{P}/announce", "[ip]", base=True)
        ajoute("demande_ip", "Demande IP", "action", "other", f"{P}/command", "announce",
               base=True)
        ajoute("online", "Online", "info", "binary", f"{P}/online")
        ajoute("maj_fw", "Mise à jour firmware", "action", "other", f"{P}/command", "update_fw")
    else:
        ajoute("ip", "IP", "info", "string", f"{P}/jeedom/rpc", "[result][sta_ip]", base=True,
               variantes=[(f"{P}/status/wifi", "[sta_ip]")])
        ajoute("demande_ip", "Demande IP", "action", "other", f"{P}/rpc",
               _rpc(P, "WiFi.GetStatus"), base=True)
        ajoute("online", "Online", "info", "binary", f"{P}/online")
        ajoute("reboot", "Redémarrer", "action", "other", f"{P}/rpc", _rpc(P, "Shelly.Reboot"))
    return cat


def _signature(type_, topic, valeur):
    return (type_, (topic or "").strip(),
            _norm_json(valeur) if type_ == "info" else _norm_req(valeur))


def comparer_jeedom(cat_cible, cat_actuel, commandes, ids=None):
    """Classe les commandes d'un équipement par rapport au catalogue.
    ids : numéros des commandes existantes ; une commande dont le message cite une
    commande supprimée (« #6830# ») est à corriger.
    Rend (conformes, a_corriger, absentes, hors) : listes de (entrée, commande)."""
    def index(cat):
        d = {}
        for e in cat:
            for topic, val in e["variantes"]:
                d.setdefault(_signature(e["type"], topic, val), e["cle"])
        return d

    i_cible, i_actuel = index(cat_cible), index(cat_actuel)
    par_cle = {e["cle"]: e for e in cat_cible}
    trouve, conformes, a_corriger, hors = set(), [], [], []
    for c in sorted(commandes, key=lambda c: int(c.get("order") or 0)):
        cf = c.get("configuration") or {}
        sig = _signature(c["type"], cf.get("topic"),
                         cf.get("jsonPath") if c["type"] == "info" else cf.get("request"))
        cle = i_cible.get(sig)
        if cle and cle not in trouve:
            trouve.add(cle)
            casse = re.findall(r"#(\d+)#", cf.get("request") or "")
            if ids and any(r not in ids for r in casse):
                a_corriger.append((par_cle[cle], c))
            else:
                conformes.append((par_cle[cle], c))
            continue
        cle = i_actuel.get(sig)
        if cle and cle not in trouve and cle in par_cle:
            trouve.add(cle)
            a_corriger.append((par_cle[cle], c))
            continue
        hors.append((None, c))
    absentes = [(e, None) for e in cat_cible if e["cle"] not in trouve]
    return conformes, a_corriger, absentes, hors


SOUS_TYPES_JEEDOM = {"binary": "Binaire", "numeric": "Numérique", "string": "Autre",
                     "other": "Défaut", "slider": "Curseur", "message": "Message",
                     "select": "Liste", "color": "Couleur"}


def commande_jeedom(e, nom=None):
    """Commande jMQTT à créer, d'après une entrée du catalogue."""
    cf = {"topic": e["topic"]}
    if e["type"] == "info":
        cf["jsonPath"] = e["json"]
    else:
        cf.update(request=e["req"], retain="0")
    cf.update(e["options"])
    return {"name": nom or e["nom"], "type": e["type"], "subType": e["sous_type"],
            "isVisible": 1, "isHistorized": 1 if e.get("historise") else 0, "unite": e["unite"],
            "configuration": cf}


def correction_jeedom(e, c):
    """Changements à apporter sur place à la commande c (même identifiant) : elle garde son
    nom, son historique et sa place dans les scénarios."""
    cf = {"topic": e["topic"]}
    if e["type"] == "info":
        cf["jsonPath"] = e["json"]
    else:
        cf["request"] = e["req"]
    cf.update(e["options"])
    modif = {"id": c["id"], "configuration": cf}
    if c.get("subType") != e["sous_type"]:
        modif["subType"] = e["sous_type"]
    if e["unite"] and (c.get("unite") or "") != e["unite"]:
        modif["unite"] = e["unite"]
    return modif


# Noms usuels des commandes, pour proposer quelle commande existante adapter
# (équipement d'une autre marque remplacé par un Shelly)
SYNONYMES_JEEDOM = {
    "etat": {"etat", "state", "status", "statut", "power", "relay", "output", "onoff", "switch"},
    "on": {"on", "allumer", "allume", "marche", "turnon", "poweron"},
    "off": {"off", "eteindre", "eteint", "arret", "turnoff", "poweroff"},
    "toggle": {"toggle", "basculer", "inverser", "bascule"},
    "puissance": {"puissance", "power", "watt", "watts", "conso", "apower"},
    "energie": {"energie", "energy", "consommation", "kwh", "index"},
    "tension": {"tension", "voltage", "volt"},
    "ip": {"ip", "adresseip", "ipaddress"},
    "online": {"online", "enligne", "connecte", "disponible", "availability"},
    "position": {"position", "pos", "niveau"},
    "open": {"open", "ouvrir", "ouvre", "monter", "monte", "up"},
    "close": {"close", "fermer", "ferme", "descendre", "descend", "down"},
    "stop": {"stop", "arret", "arreter"},
    "aller": {"allera", "position", "setposition", "slider", "pos"},
}


def _mot(nom):
    import unicodedata
    s = unicodedata.normalize("NFKD", nom or "").encode("ascii", "ignore").decode().lower()
    return re.sub(r"[^a-z0-9]", "", s)


def proposer_adaptations(absentes, hors):
    """Pour les commandes du catalogue absentes, propose une commande existante hors
    catalogue du même type (info/action) dont le nom correspond. Rend (adapter, absentes,
    hors) mis à jour."""
    libres = [c for _, c in hors]
    adapter, reste = [], []
    for e, _ in absentes:
        base = e["cle"].split(":")[0]
        mots = SYNONYMES_JEEDOM.get(base, set()) | {_mot(e["nom"])}
        n = e["cle"].split(":")[1] if ":" in e["cle"] else None
        trouve = None
        for c in libres:
            if c["type"] != e["type"]:
                continue
            m = _mot(c["name"])
            if m in mots or (n is not None and m.rstrip("0123456789") in mots
                             and m[len(m.rstrip("0123456789")):] in (n, str(int(n) + 1))):
                trouve = c
                break
        if trouve:
            libres.remove(trouve)
            adapter.append((e, trouve))
        else:
            reste.append((e, None))
    return adapter, reste, [(None, c) for c in libres]


# --------------------------------------------------------------------------
# Capteurs Bluetooth (Shelly BLU) : ils émettent sans se connecter à personne ; un Shelly Gen3
# (ou Pro) qui connaît leur adresse les écoute et publie leurs mesures en MQTT (« relais »).
# Rien n'est écrit dans le capteur.
# --------------------------------------------------------------------------
# objet BTHome -> (nom de la commande, sous-type Jeedom, unité). Les mesures sont toujours
# ajoutées dans cet ordre : un capteur retiré puis remis retrouve ainsi les mêmes numéros.
MESURES_BLU = {45: ("Ouverte", "binary", ""), 26: ("Ouverte", "binary", ""),
               17: ("Ouverte", "binary", ""), 33: ("Mouvement", "binary", ""),
               2: ("Température", "numeric", "°C"), 69: ("Température", "numeric", "°C"),
               3: ("Humidité", "numeric", "%"), 46: ("Humidité", "numeric", "%"),
               1: ("Pile", "numeric", "%"), 5: ("Luminosité", "numeric", "lux"),
               63: ("Angle", "numeric", "°")}
PILE_BLU = 1
ETATS_BLU = {45: ("OUVERTE", "fermée"), 26: ("OUVERTE", "fermée"), 17: ("OUVERTE", "fermée"),
             33: ("MOUVEMENT", "calme")}
# début du nom annoncé -> (description, mesures qu'il envoie)
MODELES_BLU = {"SBDW": ("contact de porte ou fenêtre", (45, 1, 5, 63))}


def adresse_blu(texte):
    """Adresse Bluetooth « aa:bb:cc:dd:ee:ff », ou None si le texte n'en est pas une."""
    h = re.sub(r"[\s:.-]", "", texte or "").lower()
    return ":".join(h[i:i + 2] for i in range(0, 12, 2)) if re.fullmatch(r"[0-9a-f]{12}", h) \
        else None


def composants_ajoutes(dev):
    """Composants ajoutés à l'appareil (capteurs…) : Shelly.GetConfig ne les donne pas."""
    res, total = [], 1
    while len(res) < total:
        rep = dev.rpc("Shelly.GetComponents", {"dynamic_only": True, "offset": len(res),
                                               "include": ["config", "status"]})
        total = rep.get("total") or 0
        if not rep.get("components"):
            break
        res += rep["components"]
    return res


def capteurs_bluetooth(dev):
    """Capteurs que cet appareil relaie : id, nom, mac, signal, vu (heure du dernier message),
    cle (déchiffrement réglé), erreurs, mesures {(objet, rang): {id, valeur}}."""
    capteurs, mesures = {}, []
    for c in composants_ajoutes(dev):
        genre, _, n = c.get("key", "").partition(":")
        cf, st = c.get("config") or {}, c.get("status") or {}
        mac = (cf.get("addr") or "").lower()
        if genre == "bthomedevice":
            capteurs[mac] = {"id": int(n), "nom": cf.get("name") or "", "mac": mac,
                             "signal": st.get("rssi"), "vu": st.get("last_updated_ts"),
                             "cle": bool(st.get("key")), "erreurs": st.get("errors") or [],
                             "mesures": {}}
        elif genre == "bthomesensor":
            mesures.append((mac, (cf.get("obj_id"), cf.get("idx") or 0),
                            {"id": int(n), "valeur": st.get("value")}))
    for mac, objet, m in mesures:
        if mac in capteurs:
            capteurs[mac]["mesures"][objet] = m
    return list(capteurs.values())


def relais_possible(dev):
    """True si l'appareil sait relayer des capteurs Bluetooth (Gen3, Pro…)."""
    return "BTHome.AddDevice" in (dev.rpc("Shelly.ListMethods").get("methods") or [])


def _ajouter_blu(dev, methode, config, present):
    """Ajoute un capteur ou une mesure. L'appareil met parfois plus de 8 s à répondre alors
    que l'ajout est fait : c'est la relecture (present) qui décide, jamais un second envoi."""
    erreur = None
    try:
        dev.rpc(methode, {"config": config}, timeout=40)
    except ErreurShelly as e:
        erreur = e
    except OSError as e:
        erreur = ErreurShelly(f"{methode} : pas de réponse ({e})")
    for essai in range(4):
        if essai:
            time.sleep(2)
        try:
            x = present()
        except OSError:
            continue
        if x is not None:
            return x
    raise erreur or ErreurShelly(f"{methode} : absent après l'ajout")


def associer_capteur(dev, mac, nom, modele="", log=lambda _: None, attente=30):
    """Fait relayer le capteur mac par cet appareil, avec une mesure par grandeur connue.
    Ce qui existe déjà est gardé. Rend le capteur relu."""
    def lire():
        return next((c for c in capteurs_bluetooth(dev) if c["mac"] == mac), None)

    c = lire()
    if c is None:
        c = _ajouter_blu(dev, "BTHome.AddDevice", {"addr": mac, "name": nom}, lire)
        log(f"  ✓ capteur ajouté : {nom} ({mac})")
    else:
        log(f"  · capteur déjà connu de cet appareil : {c['nom'] or mac}")
    voulues = next(([(o, 0) for o in objets] for debut, (_, objets) in MODELES_BLU.items()
                    if modele.upper().startswith(debut)), None)
    if voulues is None:  # autre modèle, ou adresse tapée à la main : ce qu'il envoie réellement
        log("  … attente d'un message du capteur pour savoir ce qu'il mesure : actionne-le")
        fin = time.time() + attente
        while True:
            objets = dev.rpc("BTHomeDevice.GetKnownObjects", {"id": c["id"]}).get("objects") or []
            voulues = [(o["obj_id"], o.get("idx") or 0) for o in objets
                       if o.get("obj_id") in MESURES_BLU]
            if voulues or time.time() > fin:
                break
            time.sleep(2)
        if not voulues:
            raise ErreurShelly("capteur ajouté, mais aucun message reçu de lui : ses mesures ne "
                               "sont pas créées. Rapproche-le du relais, actionne-le, puis refais "
                               "« Associer »")
    ordre = list(MESURES_BLU)
    for objet, rang in sorted(voulues, key=lambda x: (ordre.index(x[0]), x[1])):
        if (objet, rang) in c["mesures"]:
            continue
        titre = f"{c['nom'] or nom} - {MESURES_BLU[objet][0]}" + (f" {rang + 1}" if rang else "")
        _ajouter_blu(dev, "BTHome.AddSensor",
                     {"addr": mac, "obj_id": objet, "idx": rang, "name": titre},
                     lambda: (lire() or {"mesures": {}})["mesures"].get((objet, rang)))
        log(f"  ✓ mesure ajoutée : {MESURES_BLU[objet][0]}")
    return lire()


def retirer_capteur(dev, mac):
    """L'appareil n'écoute plus ce capteur (mesures puis capteur). Vérifié par relecture."""
    c = next((c for c in capteurs_bluetooth(dev) if c["mac"] == mac), None)
    if c is None:
        return
    for m in c["mesures"].values():
        dev.rpc("BTHome.DeleteSensor", {"id": m["id"]}, timeout=40)
    if any(x["mac"] == mac for x in capteurs_bluetooth(dev)):
        dev.rpc("BTHome.DeleteDevice", {"id": c["id"]}, timeout=40)
    if any(x["mac"] == mac for x in capteurs_bluetooth(dev)):
        raise ErreurShelly("capteur toujours présent après le retrait")


def texte_mesures_blu(c):
    """Mesures du capteur en clair, sans la pile (qui a sa colonne)."""
    ordre, res = list(MESURES_BLU), []
    for (objet, _), m in sorted(((k, m) for k, m in c["mesures"].items() if k[0] in MESURES_BLU),
                                key=lambda x: (ordre.index(x[0][0]), x[0][1])):
        if objet == PILE_BLU or m["valeur"] is None:
            continue
        nom, _, unite = MESURES_BLU[objet]
        res.append(ETATS_BLU[objet][0 if m["valeur"] else 1] if objet in ETATS_BLU
                   else f"{nom.lower()} {m['valeur']:g} {unite}")
    return ", ".join(res) or "rien reçu"


def catalogue_capteur(prefixe, c):
    """Commandes jMQTT d'un capteur, d'après ce que son relais publie sur events/rpc (même
    forme que catalogue_jeedom)."""
    cat, topic = [], f"{prefixe}/events/rpc"

    def ajoute(cle, nom, sous, chemin, unite):
        cat.append({"cle": cle, "nom": nom, "type": "info", "sous_type": sous, "topic": topic,
                    "json": chemin, "base": True, "unite": unite, "options": {},
                    "historise": sous == "binary", "variantes": [(topic, chemin)]})

    for (objet, rang), m in sorted(c["mesures"].items(), key=lambda x: x[1]["id"]):
        if objet in MESURES_BLU:
            nom, sous, unite = MESURES_BLU[objet]
            ajoute(f"mesure:{m['id']}", nom + (f" {rang + 1}" if rang else ""), sous,
                   f"[params]['bthomesensor:{m['id']}'][value]", unite)
    ajoute("signal", "Signal Bluetooth", "numeric",
           f"[params]['bthomedevice:{c['id']}'][rssi]", "dBm")
    return cat


def comparer_capteur(cat, commandes):
    """Commandes d'un équipement Jeedom face au catalogue d'un capteur. Les numéros des mesures
    peuvent changer quand il est retiré puis remis : une commande qui lit le mauvais numéro
    est reconnue à son type et à son unité. Rend (exactes, à corriger, absentes) : listes de
    (entrée, commande)."""
    unites = {e["unite"] for e in cat}

    def genre(c):
        return c.get("subType"), c.get("unite") or ""

    def bonne(e, c):
        sous, unite = genre(c)
        return sous == e["sous_type"] and (unite == e["unite"] or unite not in unites)

    libres = [c for c in commandes if c.get("type") == "info"
              and "'bthome" in ((c.get("configuration") or {}).get("jsonPath") or "")]
    exactes, corriger, absentes = [], [], []
    for passe in (exactes, corriger):
        for e in cat:
            if any(x is e for x, _ in exactes):
                continue
            c = next((c for c in libres if (
                bonne(e, c) and c["configuration"]["jsonPath"] == e["json"]
                and c["configuration"].get("topic") == e["topic"] if passe is exactes
                else genre(c) == (e["sous_type"], e["unite"]))), None)
            if c:
                libres.remove(c)
                passe.append((e, c))
            elif passe is corriger:
                absentes.append((e, None))
    return exactes, corriger, absentes


def etat_capteur_mqtt(c):
    """Message qui redonne à Jeedom les valeurs actuelles, sous la forme de ceux du relais :
    lui ne publie que les changements (la pile resterait vide des mois). None si rien reçu."""
    params = {f"bthomesensor:{m['id']}": {"value": m["valeur"]}
              for m in c["mesures"].values() if m["valeur"] is not None}
    if c["signal"] is not None:
        params[f"bthomedevice:{c['id']}"] = {"rssi": c["signal"]}
    return json.dumps({"src": "shelly-config", "method": "NotifyStatus", "params": params}) \
        if params else None


# --------------------------------------------------------------------------
# Livebox : interface locale de la box (celle qu'utilise sa page web)
# Le mot de passe administrateur est gardé en mémoire jusqu'à la fermeture, jamais écrit.
# --------------------------------------------------------------------------
def repond_au_ping(ip):
    """True si une machine répond à cette adresse (Windows : « TTL= » dans la réponse)."""
    try:
        r = subprocess.run(["ping", "-n", "1", "-w", "800", ip], capture_output=True,
                           timeout=5, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        return b"TTL=" in (r.stdout or b"").upper()
    except Exception:
        return False


def mac_a_l_adresse(ip):
    """Adresse MAC (12 chiffres hexadécimaux, majuscules) de la machine qui répond en ce
    moment à cette adresse du réseau local, "" si aucune. Question ARP posée à chaque appel :
    un pare-feu ne la bloque pas, contrairement au ping."""
    try:
        import ctypes
        mac, taille = ctypes.create_string_buffer(6), ctypes.c_ulong(6)
        rep = ctypes.windll.iphlpapi.SendARP(
            int.from_bytes(socket.inet_aton(ip), "little"), 0, mac, ctypes.byref(taille))
        return mac.raw.hex().upper() if rep == 0 and taille.value == 6 else ""
    except Exception:
        return ""


def mac_privee(mac):
    """True pour une adresse MAC inventée par l'appareil (téléphones récents : ils peuvent en
    changer, et laisser plusieurs équipements dans la box), pas celle de son fabricant."""
    return len(mac) == 12 and bool(int(mac[:2], 16) & 2)


def adresse_affichee(e, la):
    """Colonne « Adresse IP » d'un appareil connu de la box (la : il est présent) : son adresse,
    suivie de « (réservée) » si elle l'est, ou de la réservation si elle est différente.
    « sans adresse » : la box le dit présent, mais sans adresse IP."""
    ip, reservee = e["ip"] or "", e.get("reservee") or ""
    if not reservee:
        return ip or ("sans adresse" if la else "")
    if la and ip and ip != reservee:
        return f"{ip} (réservée : {reservee})"
    return f"{reservee} (réservée)"


def date_box(texte):
    """Date de la Livebox (« 2024-03-12T10:11:12Z ») en secondes, None si elle n'en a pas."""
    try:
        t = calendar.timegm(time.strptime((texte or "")[:19], "%Y-%m-%dT%H:%M:%S"))
        return t if t > 946684800 else None  # « 0001-01-01 » ou 1970 : pas de date
    except ValueError:
        return None


def _ip_num(ip):
    return tuple(int(x) for x in ip.split("."))


_FABRICANTS = {}  # préfixe hexadécimal (6, 7 ou 9 chiffres) -> nom du fabricant


def charger_fabricants(log=None):
    """Remplit _FABRICANTS depuis la copie locale, téléchargée si absente ou vieille
    de plus de 30 jours (en cas d'échec, l'ancienne copie sert encore)."""
    try:
        age = time.time() - os.path.getmtime(FICHIER_FABRICANTS)
    except OSError:
        age = None
    if age is None or age > 30 * 86400:
        try:
            req = urllib.request.Request(URL_FABRICANTS, headers={"User-Agent": "ShellyConfig"})
            with urllib.request.urlopen(req, timeout=20) as r:
                donnees = r.read()
            if b"\t" not in donnees[:5000]:
                raise ValueError("contenu inattendu")
            with open(FICHIER_FABRICANTS, "wb") as fic:
                fic.write(donnees)
        except Exception as e:
            if log:
                log(f"  liste des fabricants non téléchargée ({e})"
                    + ("" if age is None else " : ancienne copie utilisée"))
    if _FABRICANTS and age is not None and age <= 30 * 86400:
        return  # déjà en mémoire et à jour
    table = {}
    try:
        with open(FICHIER_FABRICANTS, encoding="utf-8", errors="replace") as fic:
            for ligne in fic:
                if ligne.startswith("#") or "\t" not in ligne:
                    continue
                parts = [p.strip() for p in ligne.split("\t")]
                bloc, nom = parts[0], (parts[2] if len(parts) > 2 and parts[2] else parts[1])
                bloc, _, bits = bloc.partition("/")
                hexa = bloc.replace(":", "").upper()
                table[hexa[:int(bits) // 4 if bits else 6]] = nom
    except OSError:
        pass
    _FABRICANTS.update(table)  # d'un coup : la fenêtre peut lire pendant ce temps


def mac_lisible(mac):
    """« C1C1C1C1C1C1 » → « C1:C1:C1:C1:C1:C1 »"""
    return ":".join(mac[i:i + 2] for i in range(0, len(mac), 2))


def fabricant(mac):
    """Fabricant de la carte réseau d'après l'adresse MAC ('' si inconnu)."""
    hexa = re.sub(r"[^0-9A-Fa-f]", "", mac or "").upper()
    if len(hexa) < 6:
        return ""
    if int(hexa[:2], 16) & 2:
        return "MAC privée (téléphone ?)"
    for n in (9, 7, 6):
        nom = _FABRICANTS.get(hexa[:n])
        if nom:
            # sans les formes juridiques (« Co.,Ltd », « Inc. »…), inutiles dans une colonne
            court = nom
            while True:
                c = re.sub(r"[\s,.]+(inc|ltd|llc|co|corp|corporation|corporate|gmbh|sa|sas|"
                           r"ag|bv|limited)[\s,.]*$", "", court, flags=re.I)
                if c == court:
                    break
                court = c
            return court.strip(" ,.") or nom
    return ""


def probleme_adresse(ip, mac, reseau, ping=repond_au_ping):
    """Raison pour laquelle ip ne peut pas être réservée pour mac, ou None si elle est libre.
    reseau : {"base", "baux" (mac -> ip), "occupees" (ip -> (nom, mac, actif))}."""
    if not re.fullmatch(r"\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}", ip):
        return "ce n'est pas une adresse IPv4 (ex. 192.168.1.210)"
    if ip.rsplit(".", 1)[0] != reseau["base"] or not 2 <= int(ip.rsplit(".", 1)[1]) <= 254:
        return f"elle doit être entre {reseau['base']}.2 et {reseau['base']}.254"
    autre = next((m for m, i in reseau["baux"].items() if i == ip and m != mac), None)
    if autre:
        nom = next((n for n, m, _ in reseau["occupees"].values() if m == autre), "")
        return f"déjà réservée pour {nom or autre}"
    occ = reseau["occupees"].get(ip)
    if occ and occ[1] != mac:
        return (f"utilisée par {occ[0] or occ[1]}"
                + ("" if occ[2] else " (absent en ce moment, mais il peut revenir)"))
    if not occ and ping(ip):
        return "une machine inconnue de la box répond déjà à cette adresse"
    return None


def adresse_libre(reseau, mac, ping=repond_au_ping):
    """Première adresse libre hors de la plage distribuée par la box (sinon None)."""
    fin = reseau.get("plage") or (None, None)
    debut = int(fin[1].rsplit(".", 1)[1]) + 1 if fin[1] else 201
    for n in range(max(debut, 2), 255):
        ip = f"{reseau['base']}.{n}"
        if probleme_adresse(ip, mac, reseau, ping) is None:
            return ip
    return None


# Types d'équipement de la Livebox (DeviceType) et leur nom affiché. Deux types de même nom :
# le premier est celui qu'on envoie.
TYPES_BOX = {
    "Unknown": "inconnu", "Desktop": "ordinateur", "Computer": "ordinateur",
    "Desktop Windows": "ordinateur Windows", "Desktop Linux": "ordinateur Linux",
    "Desktop iOS": "ordinateur Mac", "Laptop": "ordinateur portable",
    "Laptop Windows": "ordinateur portable Windows", "Laptop Linux": "ordinateur portable Linux",
    "Laptop iOS": "ordinateur portable Mac", "Mobile": "téléphone",
    "Mobile Android": "téléphone Android", "Mobile iOS": "iPhone", "Phone": "téléphone fixe",
    "Tablet": "tablette", "Tablet Android": "tablette Android", "Tablet iOS": "iPad",
    "Printer": "imprimante", "Nas": "NAS", "Disk": "disque réseau", "TV": "télévision",
    "Set-top Box": "décodeur TV", "Set-top Box TV UHD": "décodeur TV UHD",
    "Set-top Box TV 4": "décodeur TV 4", "Set-top Box TV Play": "décodeur TV Play",
    "Set-top Box TV Universal": "décodeur TV universel", "TVKey": "clé TV",
    "Chromecast": "Chromecast", "Apple TV": "Apple TV", "HiFi": "enceinte ou hi-fi",
    "Game Console": "console de jeux", "IP Camera": "caméra", "AC Outlet": "prise",
    "Smart Plug": "prise connectée", "HomePlug": "prise CPL", "Color Bulb": "ampoule",
    "Power Meter": "compteur électrique", "Simple Button": "bouton",
    "Door Sensor": "détecteur de porte", "Window Sensor": "détecteur de fenêtre",
    "Motion Sensor": "détecteur de mouvement", "Smoke Detector": "détecteur de fumée",
    "Domestic Robot": "robot", "Switch4": "switch 4 ports", "Switch8": "switch 8 ports",
    "WiFi_Access_Point": "point d'accès Wi-Fi", "SAH AP": "répéteur Wi-Fi",
    "repeteurwifi6": "répéteur Wi-Fi"}
# la box reconnaît ses répéteurs à leur type : il ne se change pas d'ici
TYPES_REPETEUR = ("SAH AP", "repeteurwifi6")


def systeme_box(d):
    """Système de l'appareil d'après sa fiche dans la Livebox, "" si inconnu. Sources, de la
    plus précise à la moins précise : modèle annoncé (imprimantes), navigateur vu par la box
    (modèle des téléphones), nom annoncé en demandant l'adresse IP (option DHCP 60), liste
    des options DHCP demandées (option 55 : chaque système a la sienne)."""
    modele = re.search(r"Mod=([^;]+)", d.get("UserClassID") or "")
    if modele:
        return modele.group(1).strip()
    vendeur = (d.get("VendorClassID") or "").strip()
    try:
        options = json.loads(d.get("DHCPOption55") or "[]")
    except ValueError:
        options = []
    android = re.match(r"android-dhcp-(\d+)", vendeur)
    if android:
        texte = f"Android {android.group(1)}"
        for a in d.get("UserAgents") or []:
            m = re.search(r"Android [\d.]+; ([^;)]+?) Build", a.get("UserAgent") or "")
            if m:
                return f"{texte} ({m.group(1)})"
        return texte
    if vendeur.startswith("MSFT"):
        # quelques caméras s'annoncent comme Windows, sans en avoir les options DHCP
        return "Windows" if 31 in options and 252 in options else "se dit Windows"
    linux = re.match(r"dhcpcd-[\d.]+:Linux-(\d+\.\d+)[^:]*:[^:]*:(\S*)", vendeur)
    if linux:
        ver, puce = linux.groups()
        return (f"Raspberry Pi, Linux {ver}" if puce.startswith("BCM")
                else f"Linux {ver}" + (f" ({puce})" if puce else ""))
    if vendeur.startswith("udhcp"):
        return "Linux embarqué"
    if vendeur.startswith("shelly"):
        return "Shelly"
    if vendeur:
        return {"sercomm": "Sercomm", "sagem": "Sagemcom"}.get(vendeur, vendeur)
    o = set(options)
    if options == [1, 3, 28, 6, 42]:
        return "ESP (objet connecté)"
    if {108, 162} <= o:
        return "Apple (iPhone, iPad, Mac)"
    if {43, 108, 114} <= o:
        return "Android"
    if {31, 249, 252} <= o:
        return "Windows"
    if {17, 40, 41} <= o:
        return "Linux"
    if {54, 58, 121} <= o:
        return "Linux (dhcpcd)"
    return ""


class Livebox:
    def __init__(self, mdp, hote="192.168.1.1"):
        self.url = f"http://{hote}/ws"
        self.ouvreur = urllib.request.build_opener(
            urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
        self.contexte = None
        rep = self._appel("sah.Device.Information", "createContext",
                          {"applicationName": "webui", "username": "admin", "password": mdp},
                          connexion=True)
        self.contexte = (rep.get("data") or {}).get("contextID")
        if not self.contexte:
            raise ErreurShelly("Livebox : mot de passe refusé.")

    def _appel(self, service, methode, parametres=None, connexion=False):
        corps = json.dumps({"service": service, "method": methode,
                            "parameters": parametres or {}}).encode("utf-8")
        req = urllib.request.Request(self.url, data=corps, method="POST", headers={
            "Content-Type": "application/x-sah-ws-4-call+json"})
        if connexion:
            req.add_header("Authorization", "X-Sah-Login")
        else:
            req.add_header("Authorization", f"X-Sah {self.contexte}")
            req.add_header("X-Context", self.contexte)
        try:
            with self.ouvreur.open(req, timeout=10) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 401:
                raise ErreurShelly("Livebox : mot de passe refusé (attention : après plusieurs "
                                   "essais ratés, la Livebox bloque la connexion un moment).")
            raise ErreurShelly(f"Livebox : HTTP {e.code}")

    def equipements(self):
        """Équipements connus de la box : clé, nom, adresse MAC, adresse IP."""
        rep = self._appel("Devices", "get", {"expression": "physical and not self"})
        liste = rep.get("status")
        if not isinstance(liste, list):
            raise ErreurShelly(f"Livebox : réponse inattendue ({str(rep)[:200]})")
        def source(d, src):
            # noms connus par la box, selon leur origine (dhcp : nom d'usine annoncé par
            # l'appareil, fixe ; c'est aussi celui auquel il répond sur le réseau local)
            return next((n.get("Name") or "" for n in d.get("Names") or []
                         if n.get("Source") == src), "")

        return [{"cle": d.get("Key"), "nom": d.get("Name") or "",
                 "mac": (d.get("PhysAddress") or "").replace(":", "").upper(),
                 "ip": d.get("IPAddress") or "", "actif": d.get("Active"),
                 "dhcp": source(d, "dhcp"),
                 "dns": source(d, "dns").lower().removesuffix(".home"), "genre": d.get("DeviceType") or "",
                 "type": TYPES_BOX.get(d.get("DeviceType"), d.get("DeviceType") or ""),
                 "vu": date_box(d.get("LastConnection")), "systeme": systeme_box(d),
                 # Wi-Fi : bande connue (aussi derrière un répéteur) ; sinon câble
                 "wifi": bool(d.get("OperatingFrequencyBand")),
                 "signal": d.get("SignalStrength") if d.get("OperatingFrequencyBand") else None}
                for d in liste if d.get("Key")]

    def points_acces(self):
        """Qui est relié à quel point d'accès Wi-Fi (la box ou un répéteur) :
        ({MAC de l'équipement: nom, ou « câble »}, {BSSID du point d'accès: nom})."""
        rep = self._appel("Devices.Device.HGW", "topology",
                          {"expression": "not logical", "flags": "no_actions"})
        if not isinstance(rep.get("status"), list):
            raise ErreurShelly(f"Livebox : réponse inattendue ({str(rep)[:200]})")
        clients, bssids = {}, {}

        def parcourir(noeud, maitre, par_wifi):
            # maitre : dernier équipement rencontré en descendant (box, puis répéteur) ;
            # par_wifi : on est sous l'un de ses réseaux Wi-Fi
            etiquettes = (noeud.get("Tags") or "").split()
            if "vap" in etiquettes:
                par_wifi = True
                if noeud.get("BSSID"):
                    bssids[noeud["BSSID"].lower()] = maitre
            elif "physical" in etiquettes:
                mac = (noeud.get("PhysAddress") or "").replace(":", "").upper()
                if mac and "self" not in etiquettes:
                    clients[mac] = maitre if par_wifi else "câble"
                maitre, par_wifi = noeud.get("Name") or "", False
                if maitre.casefold() == "livebox":
                    maitre = "Livebox"
            for enfant in noeud.get("Children") or []:
                parcourir(enfant, maitre, par_wifi)

        for noeud in rep["status"]:
            parcourir(noeud, "Livebox", False)
        return clients, bssids

    def baux_fixes(self):
        """Adresses MAC qui ont une adresse IP réservée (bail DHCP fixe), ou None."""
        rep = self._appel("DHCPv4.Server.Pool.default", "getStaticLeases")
        liste = rep.get("status")
        if not isinstance(liste, list):
            return None
        return {(x.get("MACAddress") or "").replace(":", "").upper(): x.get("IPAddress")
                for x in liste}

    def plage_dhcp(self):
        """(première, dernière) adresse distribuée automatiquement par la box."""
        rep = self._appel("DHCPv4.Server.Pool.default", "get")
        st = rep.get("status") if isinstance(rep.get("status"), dict) else {}
        return st.get("MinAddress"), st.get("MaxAddress")

    def adresses_ipv4(self):
        """Adresse IPv4 -> (nom, MAC, actif) de chaque équipement connu de la box."""
        return {e["ip"]: (e["nom"], e["mac"], e["actif"]) for e in self.equipements()
                if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", e["ip"] or "")}

    def reserver(self, mac, ip):
        """Réserve (bail DHCP fixe) l'adresse ip pour mac ; remplace une réservation
        existante de ce MAC (remise si la box refuse la nouvelle). Vérifié par relecture."""
        mac_box = ":".join(mac[i:i + 2] for i in range(0, 12, 2)).lower()
        ancienne = (self.baux_fixes() or {}).get(mac)
        if ancienne:
            self._appel("DHCPv4.Server.Pool.default", "deleteStaticLease",
                        {"MACAddress": mac_box})
        rep = self._appel("DHCPv4.Server.Pool.default", "addStaticLease",
                          {"MACAddress": mac_box, "IPAddress": ip})
        if rep.get("errors"):
            suite = ""
            if ancienne:
                self._appel("DHCPv4.Server.Pool.default", "addStaticLease",
                            {"MACAddress": mac_box, "IPAddress": ancienne})
                suite = (f" ; l'ancienne ({ancienne}) est remise"
                         if (self.baux_fixes() or {}).get(mac) == ancienne else
                         f" ; ATTENTION, l'ancienne ({ancienne}) n'a pas pu être remise")
            raise ErreurShelly(f"Livebox : réservation refusée ({str(rep)[:200]}){suite}")
        if (self.baux_fixes() or {}).get(mac) != ip:
            raise ErreurShelly("Livebox : réservation absente après écriture")

    def liberer(self, mac):
        """Retire la réservation de ce MAC. Vérifié par relecture."""
        mac_box = ":".join(mac[i:i + 2] for i in range(0, 12, 2)).lower()
        self._appel("DHCPv4.Server.Pool.default", "deleteStaticLease", {"MACAddress": mac_box})
        baux = self.baux_fixes()
        if baux is None:
            raise ErreurShelly("Livebox : retrait non vérifié (réservations illisibles)")
        if baux.get(mac):
            raise ErreurShelly("Livebox : réservation toujours présente")

    def renommer(self, cle, nom):
        rep = self._appel(f"Devices.Device.{cle}", "setName", {"name": nom, "source": "webui"})
        if rep.get("errors") or rep.get("status") is False:
            raise ErreurShelly(f"Livebox : renommage refusé ({str(rep)[:200]})")

    def oublier(self, cle):
        """Efface un équipement de la liste de la box (sa réservation est à part : voir
        liberer). À ne faire que s'il est déconnecté, comme la page web de la box. Vérifié."""
        rep = self._appel("Devices", "destroyDevice", {"key": cle})
        if rep.get("errors") or rep.get("status") is False:
            raise ErreurShelly(f"Livebox : suppression refusée ({str(rep)[:200]})")
        for attente in (0, 1, 2):  # la box peut mettre un instant à le prendre en compte
            time.sleep(attente)
            if all(e["cle"] != cle for e in self.equipements()):
                return
        raise ErreurShelly("Livebox : l'équipement est toujours dans sa liste")

    def nommer_dns(self, cle, nom):
        """Change le nom DNS d'un équipement (pas son nom affiché). Vérifié par relecture."""
        rep = self._appel(f"Devices.Device.{cle}", "setName", {"name": nom, "source": "dns"})
        if rep.get("errors") or rep.get("status") is False:
            raise ErreurShelly(f"Livebox : nom DNS refusé ({str(rep)[:200]})")
        lu = None
        for attente in (0, 1, 2):  # la box peut mettre un instant à le prendre en compte
            time.sleep(attente)
            lu = next((e["dns"] for e in self.equipements() if e["cle"] == cle), None)
            if lu == nom:
                return
        raise ErreurShelly("Livebox : le nom DNS demandé n'est pas en place"
                           + (f" (elle a « {lu} »)" if lu else ""))

    def changer_type(self, cle, genre):
        """Change le type (DeviceType) d'un équipement. Vérifié par relecture."""
        rep = self._appel(f"Devices.Device.{cle}", "setType", {"type": genre})
        if rep.get("errors") or rep.get("status") is False:
            raise ErreurShelly(f"Livebox : type refusé ({str(rep)[:200]})")
        lu = None
        for attente in (0, 1, 2):  # la box peut mettre un instant à le prendre en compte
            time.sleep(attente)
            lu = next((e["genre"] for e in self.equipements() if e["cle"] == cle), None)
            if lu == genre:
                return
        raise ErreurShelly("Livebox : le type n'a pas changé"
                           + (f" (toujours « {TYPES_BOX.get(lu, lu)} »)" if lu else ""))

    def fermer(self):
        try:
            self._appel("sah.Device.Information", "releaseContext",
                        {"applicationName": "webui"})
        except Exception:
            pass


class Bulle:
    """Explication montrée quand la souris s'arrête sur un des widgets donnés."""
    DELAI = 500

    def __init__(self, widgets, texte):
        self.texte, self.fenetre, self.attente = texte, None, None
        for w in widgets:
            for x in (w, *w.winfo_children()):
                x.bind("<Enter>", self._prevoir, add="+")
                for evenement in ("<Leave>", "<ButtonPress>", "<Key>", "<MouseWheel>",
                                  "<Destroy>"):
                    x.bind(evenement, self._cacher, add="+")

    def _prevoir(self, e):
        self._cacher()
        self.widget = e.widget
        self.attente = self.widget.after(self.DELAI, self._montrer)

    def _montrer(self):
        self.attente = None
        w = self.widget
        f = self.fenetre = tk.Toplevel(w)
        f.wm_overrideredirect(True)
        f.attributes("-topmost", True)
        tk.Label(f, text=self.texte, justify="left", wraplength=360, background="#fffbe6",
                 foreground="black", relief="solid", borderwidth=1, padx=8, pady=5,
                 font=("Segoe UI", 9)).pack()
        f.update_idletasks()
        # sous le pointeur, sans sortir de l'écran (qui peut être à gauche du principal)
        x, y = w.winfo_pointerx() + 12, w.winfo_pointery() + 20
        gauche, haut = w.winfo_vrootx(), w.winfo_vrooty()
        x = max(gauche, min(x, gauche + w.winfo_vrootwidth() - f.winfo_reqwidth() - 8))
        if y + f.winfo_reqheight() > haut + w.winfo_vrootheight() - 48:  # barre des tâches
            y = w.winfo_pointery() - f.winfo_reqheight() - 12
        f.wm_geometry(f"+{x}+{y}")

    def _cacher(self, _=None):
        if self.attente:
            try:
                self.widget.after_cancel(self.attente)
            except tk.TclError:  # widget déjà détruit
                pass
            self.attente = None
        if self.fenetre:
            self.fenetre.destroy()
            self.fenetre = None


def shelly_seulement(action):
    """Action de la fenêtre refusée si la sélection contient autre chose qu'un Shelly (les
    autres équipements de la box, affichés sur demande)."""
    @functools.wraps(action)
    def garde(self, *args, **kw):
        if self._autres_choisis():
            messagebox.showinfo("Shelly", "La sélection contient des équipements qui ne sont pas "
                                          "des Shelly : choisis seulement des Shelly.")
            return None
        return action(self, *args, **kw)
    return garde


ORDRES_COLONNES = {}  # nom d'un tableau -> ordre des colonnes choisi (shelly_reglages.json)


def colonnes_deplacables(arbre, nom=None, au_deplacement=None):
    """Les colonnes du tableau se déplacent en glissant leur titre (un simple clic reste un
    tri). nom : l'ordre choisi est retenu sous ce nom (ORDRES_COLONNES), et remis à la
    prochaine ouverture du tableau. au_deplacement : appelé après chaque déplacement."""
    def ordre():
        vues = [str(c) for c in arbre["displaycolumns"]]
        return [str(c) for c in arbre["columns"]] if vues in ([], ["#all"]) else vues

    def prendre(e):
        arbre._glisse = None
        if arbre.identify_region(e.x, e.y) == "heading":
            col = arbre.column(arbre.identify_column(e.x), "id")
            if col in ordre():  # pas la colonne de l'arbre (#0)
                arbre._glisse = {"col": col, "x": e.x, "actif": False, "place": None}

    def glisser(e):
        g = arbre._glisse
        if not g:
            return
        if not g["actif"]:
            if abs(e.x - g["x"]) < 8:  # simple clic un peu tremblé : c'est un tri
                return
            g["actif"] = True
            arbre.configure(cursor="sb_h_double_arrow")
        if e.x < 15 or e.x > arbre.winfo_width() - 15:  # au bord : le tableau défile
            arbre.xview_scroll(-20 if e.x < 15 else 20, "units")
        o = ordre()
        arbo = arbre.column("#0", "width") if "tree" in str(arbre["show"]) else 0
        bords = [arbo - arbre.xview()[0] * (arbo + sum(arbre.column(c, "width") for c in o))]
        for c in o:
            bords.append(bords[-1] + arbre.column(c, "width"))
        g["place"] = min(range(len(bords)), key=lambda i: abs(bords[i] - e.x))
        repere.place(x=max(0, round(bords[g["place"]]) - 1), y=0, relheight=1)

    def poser(_):
        g, arbre._glisse = arbre._glisse, None
        if not g or not g["actif"]:
            return
        repere.place_forget()
        arbre.configure(cursor="")
        # titre relâché d'avance : Tk ne prend pas ce geste pour un clic (donc pas de tri)
        arbre.tk.call(arbre._w, "heading", g["col"], "state", "!pressed")
        o = ordre()
        i, place = o.index(g["col"]), g["place"]
        o.insert(place - (place > i), o.pop(i))
        if o != ordre():
            arbre["displaycolumns"] = o
            if nom:
                ORDRES_COLONNES[nom] = o
            if au_deplacement:
                au_deplacement()

    arbre._glisse = None  # titre en cours de déplacement : {"col", "x", "actif", "place"}
    repere = tk.Frame(arbre, width=3, background="#1f5fa8")
    if nom and isinstance(ORDRES_COLONNES.get(nom), list):
        toutes = [str(c) for c in arbre["columns"]]
        retenu = [c for c in ORDRES_COLONNES[nom] if c in toutes]
        # colonne ajoutée au programme depuis : à sa place d'origine
        for i, c in enumerate(toutes):
            if c not in retenu:
                retenu.insert(retenu.index(toutes[i - 1]) + 1 if i else 0, c)
        arbre["displaycolumns"] = retenu
    arbre.bind("<Button-1>", prendre, add="+")
    arbre.bind("<B1-Motion>", glisser, add="+")
    arbre.bind("<ButtonRelease-1>", poser, add="+")


class TableauFige(ttk.Treeview):
    """Tableau dont la première colonne reste en place quand on fait défiler les autres.
    Tk ne sait pas figer une colonne : elle est affichée par un second tableau (self.fixe),
    à gauche, tenu à jour par les méthodes ci-dessous. Le reste du programme ne connaît que
    celui-ci, qui garde toutes les colonnes et la sélection.
    Les autres colonnes se déplacent en glissant leur titre (au_deplacement : appelé après).
    La colonne fixe s'élargit en tirant le bord droit de son titre."""

    def __init__(self, parent, columns, largeurs, au_deplacement=None, **kw):
        super().__init__(parent, columns=columns, show="headings", **kw)
        self.fige, self.origine = columns[0], tuple(zip(columns, largeurs))
        self.au_deplacement = au_deplacement
        # cadre qui donne sa largeur à la colonne fixe : un tableau déjà affiché ne change pas
        # de taille avec ses colonnes (créé avant lui, pour rester dessous)
        self._cadre_fixe = ttk.Frame(parent)
        self._cadre_fixe.pack_propagate(False)
        self.fixe = ttk.Treeview(parent, columns=columns[:1], show="headings", takefocus=0, **kw)
        self._bordure = self.fixe.winfo_reqwidth() - self.fixe.column(self.fige, "width")
        for c, w in self.origine:
            # stretch=False : une colonne garde sa largeur, la barre du bas prend le relais
            self.column(c, width=w, stretch=False)
        self["displaycolumns"] = columns[1:]
        self._vertical = ttk.Scrollbar(parent, orient="vertical", command=self.yview)
        horizontal = ttk.Scrollbar(parent, orient="horizontal", command=self.xview)
        self.configure(yscrollcommand=self._defile, xscrollcommand=horizontal.set)
        self.fixe.configure(yscrollcommand=lambda a, b: self._aligner(self, a))
        self._cadre_fixe.grid(row=0, column=0, sticky="ns")
        self.fixe.pack(in_=self._cadre_fixe, fill="both", expand=True)
        self.grid(row=0, column=1, sticky="nsew")
        self._vertical.grid(row=0, column=2, sticky="ns")
        horizontal.grid(row=1, column=1, sticky="ew")
        parent.rowconfigure(0, weight=1)
        parent.columnconfigure(1, weight=1)
        self.bind("<<TreeviewSelect>>", self._copier_selection)
        # clic sur une ligne de la colonne fixe = clic sur la même ligne du tableau
        self.fixe.bind("<Button-1>", self._clic_fixe)
        self.fixe.bind("<FocusIn>", lambda e: self.focus_set())
        for t in (self, self.fixe):
            t.bind("<Shift-MouseWheel>", self._molette)
        self._dernier_clic, self._double_clic = (None, 0), None
        # avant colonnes_deplacables : le bord de la colonne fixe passe en premier
        self._tire = None  # bord en cours de déplacement : (x de départ, largeur de départ)
        for t in (self, self.fixe):
            t.bind("<Motion>", self._survol_bord, add="+")
            t.bind("<Button-1>", self._prendre_bord, add="+")
            t.bind("<B1-Motion>", self._tirer_bord, add="+")
            t.bind("<ButtonRelease-1>", self._lacher_bord, add="+")
        colonnes_deplacables(self, au_deplacement=lambda: self.au_deplacement
                             and self.au_deplacement())

    # ---- largeur de la colonne fixe ----
    def _sur_bord(self, e):
        """La souris est sur le bord droit du titre de la colonne fixe (d'un côté ou de
        l'autre : il est entre les deux tableaux)."""
        if e.widget.identify_region(10, e.y) not in ("heading", "separator"):
            return False
        return e.x >= self.fixe.winfo_width() - 7 if e.widget is self.fixe else e.x < 4

    def _survol_bord(self, e):
        if self._tire or self._sur_bord(e):
            e.widget.configure(cursor="sb_h_double_arrow")
            return "break"
        if e.widget is self.fixe and str(e.widget.cget("cursor")):
            e.widget.configure(cursor="")
        return None

    def _prendre_bord(self, e):
        self._tire = ((e.x_root, self.column(self.fige, "width")) if self._sur_bord(e)
                      else None)
        return "break" if self._tire else None

    def _tirer_bord(self, e):
        if not self._tire:
            return None
        x, largeur = self._tire
        # il reste toujours de la place pour les autres colonnes
        maxi = max(40, min(1000, self.fixe.winfo_width() + self.winfo_width() - 150))
        self.column(self.fige, width=min(max(largeur + e.x_root - x, 40), maxi))
        return "break"

    def _lacher_bord(self, e):
        if not self._tire:
            return None
        self._tire = None
        e.widget.configure(cursor="")
        return "break"

    # ---- la colonne fixe suit le tableau ----
    @staticmethod
    def _aligner(tableau, debut):
        if abs(tableau.yview()[0] - float(debut)) > 1e-6:
            tableau.yview_moveto(debut)

    def _defile(self, debut, fin):
        self._vertical.set(debut, fin)
        self._aligner(self.fixe, debut)

    def _molette(self, e):
        self.xview_scroll(-60 if e.delta > 0 else 60, "units")
        return "break"

    def _copier_selection(self, _=None):
        if self.fixe.selection() != self.selection():
            self.fixe.selection_set(self.selection())

    def _clic_fixe(self, e):
        if self.fixe.identify_region(e.x, e.y) in ("heading", "separator"):
            return None  # tri, largeur : comportement normal
        # le clic transmis empêche Tk de reconnaître un double clic ici : on le fait nous-mêmes
        ligne, (avant, quand) = self.fixe.identify_row(e.y), self._dernier_clic
        double = ligne and ligne == avant and time.monotonic() - quand < 0.5
        self._dernier_clic = (None if double else ligne, time.monotonic())
        self.event_generate("<Button-1>", x=1, y=e.y, state=e.state)
        self.event_generate("<ButtonRelease-1>", x=1, y=e.y, state=e.state)
        if double and self._double_clic:
            self._double_clic(e)
        return "break"

    def lier(self, evenement, fonction):
        """Même réaction sur les lignes de tout le tableau, colonne fixe comprise."""
        def sur_ligne(e):
            if e.widget.identify_region(e.x, e.y) in ("heading", "separator"):
                return None
            fonction(e)
            return "break"

        self.bind(evenement, sur_ligne)
        if evenement == "<Double-1>":
            self._double_clic = fonction  # voir _clic_fixe
        else:
            self.fixe.bind(evenement, sur_ligne)

    def insert(self, parent, index, iid=None, **kw):
        iid = super().insert(parent, index, iid=iid, **kw)
        self.fixe.insert(parent, index, iid=iid, values=(super().set(iid, self.fige),),
                         tags=super().item(iid, "tags"))
        return iid

    def item(self, item, option=None, **kw):
        rep = super().item(item, option, **kw)
        if kw:
            self.fixe.item(item, values=(super().set(item, self.fige),),
                           tags=super().item(item, "tags"))
        return rep

    def set(self, item, column=None, value=None):
        if column == self.fige and value is not None:
            self.fixe.set(item, column, value)
        return super().set(item, column, value)

    def move(self, item, parent, index):
        super().move(item, parent, index)
        self.fixe.move(item, parent, index)

    def detach(self, *items):
        super().detach(*items)
        self.fixe.detach(*items)

    def delete(self, *items):
        super().delete(*items)
        self.fixe.delete(*items)

    def tag_configure(self, tagname, option=None, **kw):
        if kw:
            self.fixe.tag_configure(tagname, **kw)
        return super().tag_configure(tagname, option, **kw)

    def heading(self, column, option=None, **kw):
        if column == self.fige and kw:
            self.fixe.heading(column, **kw)
        return super().heading(column, option, **kw)

    def column(self, column, option=None, **kw):
        if column == self.fige:
            rep = self.fixe.column(column, option, **kw)
            if "width" in kw:
                self._cadre_fixe.configure(width=kw["width"] + self._bordure)
            return rep
        return super().column(column, option, **kw)

    # ---- ordre et largeur des colonnes ----
    def ordre(self):
        return [str(c) for c in self["displaycolumns"]]

    def disposition(self):
        """[[colonne, largeur]…] dans l'ordre affiché, la colonne fixe en tête, les colonnes
        masquées à la fin (pour garder leur largeur)."""
        return [[c, self.column(c, "width")] for c in [self.fige] + self.ordre()
                + self.cachees()]

    def disposer(self, disposition=None):
        """Remet une disposition enregistrée ; sans rien : celle d'origine. Une colonne
        ajoutée au programme depuis l'enregistrement garde sa place d'origine."""
        toutes = [c for c, _ in self.origine]
        largeurs, ordre = dict(self.origine), []
        for x in disposition or []:
            if (isinstance(x, (list, tuple)) and len(x) == 2 and x[0] in toutes
                    and x[0] not in ordre and type(x[1]) is int):
                ordre.append(x[0])
                largeurs[x[0]] = min(max(x[1], 20), 1000)
        for i, c in enumerate(toutes):
            if c not in ordre:
                ordre.insert(ordre.index(toutes[i - 1]) + 1 if i else 0, c)
        self["displaycolumns"] = [c for c in ordre if c != self.fige]
        for c in toutes:
            self.column(c, width=largeurs[c])

    def cachees(self):
        """Colonnes masquées (menu Affichage), dans l'ordre d'origine."""
        vues = set(self.ordre())
        return [c for c, _ in self.origine if c != self.fige and c not in vues]

    def montrer(self, col, visible):
        """Affiche ou masque une colonne (jamais la colonne fixe). Réaffichée, elle reprend
        sa place d'origine, après la colonne qui la précédait."""
        ordre = self.ordre()
        if col == self.fige or (col in ordre) == visible:
            return
        if not visible:
            ordre.remove(col)
        else:
            toutes = [c for c, _ in self.origine]
            avant = [c for c in toutes[:toutes.index(col)] if c in ordre]
            ordre.insert(ordre.index(avant[-1]) + 1 if avant else 0, col)
        self["displaycolumns"] = ordre


class Appli(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(TITRE)
        self.geometry("1020x860")
        self.file = queue.Queue()
        self.occupe = False
        self.prises = {}  # iid -> {"ip", "ssid", "id", "modele"}
        self.modele = None  # configuration de la prise modèle (voir extraire_modele)
        self.restauration = None  # {"cle", "modele"} : sauvegarde à recopier à « Envoyer vers »
        # clé API Jeedom et mot de passe de la Livebox : en mémoire pendant la séance ;
        # retenus d'une ouverture à l'autre (chiffrés) si « Retenir les mots de passe »
        self.session = {"jeedom": "", "livebox": ""}
        self._calme, self.origine, self.modifie = 0, "valeurs mémorisées", False
        self.origine_cle, self.origine_lue = None, True  # appareil lu ; relecture permise
        self.donneur = None  # (clé, nom) de l'appareil dont le nom et les topics sont repris
        self._relecture = None
        self._coches_avant = None  # cases d'avant la sélection d'un appareil neuf
        self._construire()
        self.update_idletasks()
        hauteur = sum(w.winfo_reqheight() for w in self.pack_slaves()) + 30
        largeur = max(w.winfo_reqwidth() for w in self.pack_slaves()) + 20
        largeur = min(largeur, self.winfo_screenwidth() - 40)
        hauteur = min(hauteur, self.winfo_screenheight() - 90)
        self.geometry(f"{largeur}x{hauteur}+{max(0, (self.winfo_screenwidth() - largeur) // 2)}+10")
        self.minsize(800, 500)
        self._ouvrir_coffre()
        self._charger_reglages()
        self._charger_modele()
        self._suivre_formulaire()
        self._maj_voyant()
        self.after(100, self._vider_file)
        self._sondage_en_cours = False
        self.after(2000, self._rafraichir_sorties)
        self.after(60000, self._verifier_presence)
        # on part presque toujours d'un appareil existant : liste remplie dès l'ouverture
        self.after(300, self.chercher_reseau)
        self._lancer_fabricants()
        self.protocol("WM_DELETE_WINDOW", self._quitter)

    # ---- construction ----------------------------------------------------
    def _construire(self):
        # journal placé en premier (en bas) : il garde sa place même si la fenêtre est petite
        titre_journal = ttk.Frame(self)
        ttk.Label(titre_journal, text="Journal").pack(side="left")
        ttk.Button(titre_journal, text="Vider", width=6,
                   command=self._vider_journal).pack(side="left", padx=(8, 0))
        bas = ttk.LabelFrame(self, labelwidget=titre_journal, padding=6)
        # hauteur fixe (9 lignes) : la place en plus va à la liste et au formulaire
        bas.pack(side="bottom", fill="x", expand=False, padx=6, pady=6)
        self.journal = tk.Text(bas, height=9, wrap="word", state="disabled")
        self.journal.tag_configure("heure", foreground="gray")
        self.journal.pack(fill="both", expand=True)
        self.autre_memo = self._lire_autre()
        self.autre = self._autre_programme(self.autre_memo)
        # barre de boutons, comme dans Chauffage (remplie par _construire_menu)
        self.barre_outils = ttk.Frame(self, padding=(6, 6, 6, 0))
        self.barre_outils.pack(fill="x")
        haut = ttk.Frame(self, padding=6)
        haut.pack(fill="both", expand=True)

        cadre = ttk.LabelFrame(haut, text="Appareils Shelly", padding=6)
        cadre.pack(side="left", fill="both", expand=True)
        cols = ("nom", "modele", "ip", "dns", "ap", "sortie", "fw", "allume", "absent", "seuil",
                "signal", "piece", "etat", "mac", "fabricant", "systeme")
        zone = ttk.Frame(cadre)
        zone.pack(fill="both", expand=True)
        self.liste = TableauFige(zone, cols, (130, 100, 140, 140, 120, 165, 70, 85, 85, 75, 65, 100, 90,
                                              125, 130, 150), height=16)
        selection_clavier(self.liste)
        self.titres = dict(zip(cols, ("Nom", "Modèle", "Adresse IP", "Nom DNS", "Point d'accès", "Sortie",
                                      "Firmware", "Allumé depuis", "Absent depuis",
                                      "Seuil Wi-Fi", "Signal", "Pièce", "Mot de passe",
                                      "Adresse MAC", "Fabricant", "Système")))
        self.tri = None  # (colonne, décroissant) : clic sur un titre de colonne
        for c in cols:
            self.liste.heading(c, text=self.titres[c], command=lambda c=c: self._trier(c))
        self.liste.tag_configure("maj", foreground="#c0392b")  # mise à jour disponible
        self.liste.tag_configure("absent", foreground="#808080")  # absent du réseau
        self.fw = {}  # iid -> version du firmware installée
        # iid -> suite d'une mise à jour, montrée dans la colonne « Firmware » : "→ version…"
        # (en cours), "✓" (faite), "✗" (échec) ou "?" (pas confirmée) ; effacée par un scan
        self.suivi_fw = {}
        self.allume = {}  # iid -> secondes depuis le dernier démarrage
        self.absent = {}  # iid -> secondes d'absence (inf : durée inconnue) ; absent du dict : là
        self.shelly_vus = {}  # iid -> dernière réponse d'un Shelly (time.time())
        # MAC -> vérifications ARP des autres équipements : "vu" (dernière réponse), "rates"
        # (nombre d'échecs depuis), "rate" (premier de ces échecs)
        self.presence = {}
        self._presence_en_cours = False
        # boutons groupés par famille
        rangee1 = ttk.Frame(cadre)
        rangee1.pack(fill="x", pady=(6, 0))
        b = ttk.LabelFrame(rangee1, text="Recherche", padding=(4, 2))
        b.pack(side="left")
        self.boutons = [
            ttk.Button(b, text="Chercher les appareils neufs", command=self.chercher_neuves),
            ttk.Button(b, text="Scan du réseau", command=self.chercher_reseau),
        ]
        for x in self.boutons:
            x.pack(side="left", padx=2)
        # filtre : n'affiche que les appareils dont le nom, le modèle, la pièce, le point
        # d'accès, le nom DNS, l'adresse MAC, le fabricant ou le nom dans la Livebox contient le texte tapé
        bf = ttk.LabelFrame(rangee1, padding=(4, 2),
                            text="Filtrer (nom, modèle, pièce, point d'accès, DNS, MAC, fabricant, "
                                 "nom Livebox)")
        bf.pack(side="left", padx=(8, 0))
        self.v_filtre = tk.StringVar()
        champ = ttk.Entry(bf, textvariable=self.v_filtre, width=22)
        champ.pack(side="left", padx=2)
        champ.bind("<Escape>", lambda e: self.v_filtre.set(""))
        ttk.Button(bf, text="✕", width=3, command=lambda: self.v_filtre.set("")).pack(
            side="left", padx=2)
        self.texte_filtre = ttk.Label(bf, text="", foreground="gray")
        self.texte_filtre.pack(side="left", padx=(4, 2))
        # les autres équipements connus de la Livebox, sous les Shelly (absents en gris) :
        # leur nom dans la box peut être changé, rien d'autre (voir shelly_seulement)
        self.v_autres = tk.BooleanVar(value=False)
        ligne = ttk.Frame(cadre)
        ligne.pack(fill="x", pady=(6, 0))
        ttk.Checkbutton(ligne, variable=self.v_autres, command=self._basculer_autres,
                        text="Afficher aussi les autres équipements de la Livebox (Raspberry Pi, "
                             "PC, téléphones…)").pack(side="left")
        ttk.Button(ligne, text="Comparer…", command=self.comparer_reseau).pack(side="right")
        ttk.Button(ligne, text="Mémoriser le réseau…", command=self.memoriser_reseau).pack(
            side="right", padx=4)
        self.equip_box = []  # équipements lus dans la Livebox (voir Livebox.equipements)
        self.autres = {}  # iid (« box:MAC ») -> équipement affiché, jamais dans self.prises
        self.caches = set()  # iid masqués par le filtre (détachés de la liste)
        self.dns = {}  # IP -> nom donné par le DNS de la box
        self._dns_prevu = None  # lecture des noms DNS programmée
        self._dns_en_cours = False
        self.noms_box = {}  # IP -> nom de l'équipement dans la Livebox
        self._noms_box_en_cours = False
        self._box_lue = 0.0  # début de la dernière lecture de la Livebox (time.monotonic)
        self._apres_box = []  # à faire après la lecture de la Livebox en cours
        self.v_filtre.trace_add("write", lambda *a: self._filtrer())
        self.ap_mac = {}  # MAC -> nom du point d'accès Wi-Fi (box ou répéteur), d'après la box
        self.ap_bssid = {}  # BSSID -> nom du point d'accès, d'après la box
        self.bssid = {}  # iid -> BSSID annoncé par l'appareil (Gen2+), relu toutes les 5 s
        self.maj_dispo = {}  # iid -> version stable disponible, ou None
        self.en_maj = set()  # iid des appareils en cours de mise à jour
        b3 = ttk.LabelFrame(cadre, text="Commande par MQTT", padding=(4, 2))
        b3.pack(fill="x", pady=(6, 0))
        ttk.Label(b3, text="Sortie :").pack(side="left", padx=(2, 4))
        self.choix_canal = ttk.Combobox(b3, width=8, state="readonly")
        self.choix_canal.pack(side="left", padx=2)
        self.choix_canal.bind("<<ComboboxSelected>>", lambda e: self._maj_voyant())
        self.bt_haut = ttk.Button(b3, text="Allumer", width=8,
                                  command=lambda: self.commander("haut"))
        self.bt_bas = ttk.Button(b3, text="Éteindre", width=8,
                                 command=lambda: self.commander("bas"))
        self.bt_stop = ttk.Button(b3, text="Stop", width=5, command=lambda: self.commander("stop"))
        for x in (self.bt_haut, self.bt_bas, self.bt_stop):
            x.pack(side="left", padx=2)
            self.boutons.append(x)
        x = ttk.Button(b3, text="Écouter (15 s)", command=self.ecouter_mqtt)
        x.pack(side="left", padx=(8, 2))
        self.boutons.append(x)
        self.voyant = tk.Label(b3, text="—", width=7, font=("Segoe UI", 10, "bold"),
                               fg="white", bg="gray")
        self.voyant.pack(side="left", padx=(8, 2))
        self.canaux = {}  # iid -> sorties lues (voir canaux_gen1 et canaux_gen2)
        self.noms_gen1 = {}  # iid -> nom lu dans /settings (Gen1)
        self.seuils = {}  # iid -> (heure de lecture, seuil de changement de point d'accès)
        self.pieces = {}  # iid -> pièce (objet Jeedom) de l'équipement jMQTT de l'appareil
        self.prefixes = {}  # iid -> préfixe des topics MQTT lu sur l'appareil
        # iid -> resume_equipement de son équipement jMQTT ; None : il n'en a pas ; absent : pas lu
        self.equip_jeedom = {}
        self.objets_jeedom = {}  # numéro -> pièce (objet Jeedom)
        self._pieces_en_cours = False
        self.mdp_propres = {}  # iid -> mot de passe propre à l'appareil (sinon : le commun)
        self.non_retenus = set()  # iid dont le mot de passe propre n'est pas gardé à la fermeture
        self.liste.bind("<<TreeviewSelect>>", lambda e: (self._maj_voyant(),
                                                         self._selection_changee()), add="+")
        self.liste.lier("<Double-1>", self._double_clic)
        lier_adresses(self.liste, "ip")

        # à droite, l'un ou l'autre : le formulaire des Shelly, ou celui des autres équipements
        # de la box (voir _maj_panneau) ; placé avant la liste : fenêtre étroite, c'est la
        # liste qui rétrécit (elle défile)
        droite = ttk.Frame(haut)
        droite.pack(side="right", fill="y", padx=(6, 0), before=cadre)
        colonne = self.panneau_shelly = ttk.Frame(droite)
        colonne.pack(fill="both", expand=True)
        copier_coller = ttk.Frame(colonne)
        copier_coller.pack(fill="x", pady=(0, 4))
        x = ttk.Button(copier_coller, text="Prendre comme modèle (copier)",
                       command=self.prendre_modele)
        x.pack(side="left", padx=(0, 4))
        self.boutons.append(x)
        x = ttk.Button(copier_coller, text="Prendre comme modèle pour un appareil neuf",
                       command=lambda: self.prendre_modele(pour_neuf=True))
        x.pack(side="left", padx=(0, 4))
        self.boutons.append(x)
        self.bt_coller = self._bouton_envoi(colonne)
        self.boutons_shelly = self.boutons[2:]  # tous, sauf ceux de la recherche
        self._construire_panneau_box(droite, copier_coller)
        tout = ttk.Frame(colonne)
        tout.pack(fill="x", pady=(0, 4))
        for texte, commande in (("Tout cocher",
                                 lambda: self._cocher(self._sans_risque(self.lignes), True)),
                                ("Tout décocher", lambda: self._cocher(self.lignes, False)),
                                ("Tout déplier", lambda: self._deplier(self.familles, True)),
                                ("Tout replier", lambda: self._deplier(self.familles, False))):
            ttk.Button(tout, text=texte, command=commande).pack(side="left", padx=(0, 4))
        # montré seulement quand les cases sont celles d'un appareil neuf (_cocher_neuf)
        self.avis_neuf = ttk.Label(
            colonne, foreground="#1f5fa8", wraplength=430,
            text="Pour un appareil neuf : mots de passe, Wi-Fi, MQTT et firmware sont cochés "
                 "d'office. Ils se décochent si tu sélectionnes un appareil déjà installé.")
        self.texte_modele = tk.StringVar()
        ttk.Label(colonne, textvariable=self.texte_modele, foreground="gray",
                  wraplength=430).pack(anchor="w", pady=(0, 4))
        # formulaire dans un canevas : barre de défilement quand la fenêtre est trop basse
        # (sinon le bas du formulaire est coupé)
        cadre = self.zone_formulaire = ttk.Frame(colonne)
        cadre.pack(fill="both", expand=True)
        toile = tk.Canvas(cadre, highlightthickness=0, borderwidth=0,
                          background=ttk.Style().lookup("TFrame", "background") or None)
        defil = ttk.Scrollbar(cadre, orient="vertical", command=toile.yview)
        toile.configure(yscrollcommand=defil.set)
        toile.pack(side="left", fill="both", expand=True)
        f = ttk.LabelFrame(toile, padding=6)
        # titre créé dans le cadre : ailleurs, il déborderait de la zone en défilant
        self.titre_formulaire = ttk.Label(f, text="Réglages à envoyer", wraplength=420,
                                          font=("Segoe UI", 11, "bold"))
        f.configure(labelwidget=self.titre_formulaire)
        toile.create_window((0, 0), window=f, anchor="nw")
        self.cadre_formulaire = f

        def ajuster(_e=None):
            toile.configure(scrollregion=(0, 0, f.winfo_reqwidth(), f.winfo_reqheight()),
                            width=f.winfo_reqwidth())
            trop_haut = f.winfo_reqheight() > toile.winfo_height() > 1
            if trop_haut and not defil.winfo_ismapped():
                defil.pack(side="right", fill="y")
            elif not trop_haut and defil.winfo_ismapped():
                defil.pack_forget()
                toile.yview_moveto(0)

        f.bind("<Configure>", ajuster)
        toile.bind("<Configure>", ajuster)

        def molette(e):
            # seulement au-dessus du formulaire (la liste et le journal défilent seuls)
            if defil.winfo_ismapped() and str(e.widget).startswith(str(cadre)):
                toile.yview_scroll(-1 if e.delta > 0 else 1, "units")

        self.bind_all("<MouseWheel>", molette, add="+")

        def rouler(e):  # au-dessus d'une liste : défile, sans changer la valeur
            molette(e)
            return "break"

        self._rouler_formulaire = rouler
        self.v = {}
        self.extras = {}  # ligne -> réglage relu sur l'appareil (voir reglages_modele)
        self.lignes = {}  # ligne -> case « à envoyer » (voir LIGNES_VALEURS, LIGNES_ACTIONS)
        self.familles = {}  # famille -> {"lignes", "corps", "case", "var", "fleche", …}
        f.columnconfigure(0, weight=1)

        def famille(nom):
            """Titre cliquable (déplier / replier) avec une case pour toute la famille."""
            n = 2 * len(self.familles)
            tete = ttk.Frame(f)
            tete.grid(row=n, column=0, sticky="ew", pady=(4, 0))
            fa = {"lignes": [], "ouverte": True, "var": tk.BooleanVar(value=False)}
            fa["fleche"] = ttk.Label(tete, width=2, cursor="hand2", font=("Segoe UI", 12))
            fa["fleche"].pack(side="left")
            fa["case"] = ttk.Checkbutton(tete, variable=fa["var"],
                                         command=lambda: self._cocher_famille(nom))
            fa["case"].pack(side="left")
            titre = ttk.Label(tete, text=nom, font=("Segoe UI", 9, "bold"), cursor="hand2")
            titre.pack(side="left")
            fa["compte"] = ttk.Label(tete, foreground="gray", cursor="hand2")
            fa["compte"].pack(side="left", padx=(8, 0))
            for x in (fa["fleche"], titre, fa["compte"]):
                x.bind("<Button-1>",
                       lambda e: self._deplier([nom], not self.familles[nom]["ouverte"]))
            fa["corps"] = ttk.Frame(f)
            fa["corps"].grid(row=n + 1, column=0, sticky="ew", padx=(34, 0))
            fa["corps"].columnconfigure(0, minsize=180)  # champs alignés d'une famille à l'autre
            fa["tete"], fa["extras"] = tete, []  # extras : widgets des réglages relus
            fa["rangees"] = {}  # rangée -> clé de AIDES_LIGNES
            self.familles[nom] = fa
            return fa

        def case(fa, texte, cle, large=False):
            """Case « à envoyer » d'une ligne ; rend le numéro de la rangée."""
            n = fa["corps"].grid_size()[1]
            var = tk.BooleanVar(value=False)
            if cle in LIGNES_ACTIONS:
                self.v[cle] = var
            self.lignes[cle] = var
            fa["lignes"].append(cle)
            fa["rangees"][n] = cle
            ttk.Checkbutton(fa["corps"], text=texte, variable=var).grid(
                row=n, column=0, columnspan=2 if large else 1, sticky="w", pady=1)
            var.trace_add("write", self._maj_cases)
            return n

        def champ(fa, n, cle, secret=False, largeur=24):
            self.v[cle] = tk.StringVar()
            ttk.Entry(fa["corps"], textvariable=self.v[cle], width=largeur,
                      show="•" if secret else "").grid(row=n, column=1, sticky="w",
                                                       padx=(6, 0), pady=1)

        def suite(fa, texte, cle, secret=False, largeur=24):
            """Champ qui suit la case de la ligne du dessus."""
            n = fa["corps"].grid_size()[1]
            ttk.Label(fa["corps"], text=texte).grid(row=n, column=0, sticky="w", padx=(20, 0),
                                                    pady=1)
            fa["rangees"][n] = cle
            champ(fa, n, cle, secret, largeur)

        def liste(fa, n, cle, valeurs, defaut="", largeur=30, fixe=True):
            self.v[cle] = tk.StringVar(value=defaut)
            c = ttk.Combobox(fa["corps"], textvariable=self.v[cle], values=valeurs,
                             width=largeur, state="readonly" if fixe else "normal")
            c.grid(row=n, column=1, sticky="w", padx=(6, 0), pady=1)

            c.bind("<MouseWheel>", self._rouler_formulaire)

        def choix(fa, n, cle, textes, defaut):
            """Réglage oui/non : sa case dit s'il est envoyé, ces boutons disent sa valeur."""
            self.v[cle] = tk.BooleanVar(value=defaut)
            cadre_ = ttk.Frame(fa["corps"])
            cadre_.grid(row=n, column=1, sticky="w", padx=(6, 0))
            for valeur, texte in textes:
                ttk.Radiobutton(cadre_, text=texte, variable=self.v[cle], value=valeur).pack(
                    side="left", padx=(0, 8))

        def aide(fa, texte, colonne_=0):
            ttk.Label(fa["corps"], text=texte, foreground="gray", wraplength=370).grid(
                row=fa["corps"].grid_size()[1], column=colonne_, columnspan=2 - colonne_,
                sticky="w", padx=(6 if colonne_ else 20, 0))

        for nom_ in FAMILLES:
            famille(nom_)
        fa = self.familles["Appareil"]
        champ(fa, case(fa, "Nom", "nom"), "nom")
        champ(fa, case(fa, "Mot de passe (admin)", "mdp"), "mdp", True)
        suite(fa, "Ancien mot de passe", "ancien_mdp", True)
        aide(fa, "(l'ancien, seulement pour le changer)", 1)

        fa = self.familles["Wi-Fi"]
        champ(fa, case(fa, "Réseau de la maison", "wifi"), "wifi_ssid")
        suite(fa, "Mot de passe Wi-Fi", "wifi_mdp", True)
        liste(fa, case(fa, "Point d'accès sous (dBm)", "roam"), "roam", SEUILS_ROAMING,
              largeur=10, fixe=False)
        aide(fa, "seuil pour changer de point d'accès ; vide = ne pas changer ; -70 conseillé "
                 "avec des répéteurs")
        case(fa, "Couper le Wi-Fi propre de l'appareil (appareil neuf)", "couper_ap", True)

        fa = self.familles["Sortie (relais)"]
        liste(fa, case(fa, "Retour du courant", "demarrage"), "demarrage",
              list(ETATS_DEMARRAGE), "Éteinte")
        liste(fa, case(fa, "Bouton / interrupteur", "bouton"), "bouton", list(MODES_BOUTON),
              INCHANGE)
        champ(fa, case(fa, "Arrêt automatique (s)", "auto_off"), "auto_off", largeur=8)
        aide(fa, "vide = ne pas changer, 0 = jamais", 1)
        # bouton et arrêt automatique appartiennent à l'appareil relu : s'ils sont décochés,
        # remis à « ne pas changer » quand on en sélectionne un autre
        self.sortie_de = None

        fa = self.familles["MQTT"]
        choix(fa, case(fa, "Activation", "mqtt_on"), "mqtt_on",
              ((True, "activé"), (False, "désactivé")), True)
        champ(fa, case(fa, "Serveur (IP ou nom)", "mqtt_serveur"), "mqtt_hote")
        suite(fa, "Port", "mqtt_port", largeur=8)
        champ(fa, case(fa, "Utilisateur", "mqtt_user"), "mqtt_user")
        champ(fa, case(fa, "Mot de passe MQTT", "mqtt_mdp"), "mqtt_mdp", True)
        champ(fa, case(fa, "Préfixe des topics", "mqtt_prefixe"), "mqtt_prefixe")
        self.apercu_topic = tk.StringVar()
        ttk.Label(fa["corps"], textvariable=self.apercu_topic, foreground="#1f5fa8",
                  wraplength=230).grid(row=fa["corps"].grid_size()[1], column=1, sticky="w",
                                       padx=(6, 0))

        def maj_apercu(*_):
            prefixe = self.v["mqtt_prefixe"].get().strip()
            nom = self.v["nom"].get().strip()
            if not prefixe:
                texte = "→ topics : <identifiant de l'appareil>/…"
            elif "{nom}" in prefixe:
                texte = f"→ topics : {prefixe_reel(prefixe, nom) if nom else prefixe.replace('{nom}', '<nom>')}/…"
            else:
                texte = f"→ topics : {prefixe}/…  (fixe : ne suit pas le nom)"
            self.apercu_topic.set(texte)

        self.v["nom"].trace_add("write", maj_apercu)
        self.v["mqtt_prefixe"].trace_add("write", maj_apercu)

        fa = self.familles["Cloud"]
        choix(fa, case(fa, "Cloud Shelly", "cloud"), "cloud_off",
              ((False, "activé"), (True, "désactivé")), True)

        fa = self.familles["Firmware"]
        case(fa, "Mettre à jour vers la dernière version stable", "maj", True)

        fa = self.familles["Livebox"]
        case(fa, "Modifier (ou ajouter) le nom de l'appareil", "nom_livebox", True)
        aide(fa, "même nom que sur l'appareil : le nouveau si « Nom » est coché, sinon l'actuel")

        champ(fa, case(fa, "Nom DNS", "dns"), "dns")
        aide(fa, "sans accent ni espace", 1)
        self._cle_dns = None  # appareil dont le nom DNS est montré

        fa = self.familles["Jeedom"]
        champ(fa, case(fa, "Nom dans Jeedom", "jeedom_nom"), "jeedom_nom")
        n = case(fa, "Pièce", "jeedom_piece")
        liste(fa, n, "jeedom_piece", [], largeur=22)
        self.choix_piece = fa["corps"].grid_slaves(row=n, column=1)[0]
        # pièces pas encore lues : ouvrir la liste les lit (clé Jeedom demandée si besoin)
        self.choix_piece.configure(postcommand=lambda: (
            None if self.objets_jeedom else self.after_idle(self.lire_pieces)))
        liste(fa, case(fa, "Catégorie", "jeedom_categorie"), "jeedom_categorie",
              list(CATEGORIES_JEEDOM.values()), largeur=22)
        choix(fa, case(fa, "Visible sur le Dashboard", "jeedom_visible"), "jeedom_visible",
              ((True, "oui"), (False, "non")), True)
        self.aide_jeedom = ttk.Label(fa["corps"], foreground="gray", wraplength=370)
        self.aide_jeedom.grid(row=fa["corps"].grid_size()[1], column=0, columnspan=2, sticky="w",
                              padx=(20, 0))
        self._nom_jeedom = ""  # nom proposé d'office
        case(fa, "Ouvrir « Équipement Jeedom » après l'envoi", "jeedom", True)

        for fa in self.familles.values():  # explications au survol
            for n, cle in fa["rangees"].items():
                Bulle(fa["corps"].grid_slaves(row=n), AIDES_LIGNES[cle])

        # largeur du formulaire entièrement déplié : elle ne change pas quand on replie
        f.update_idletasks()
        f.columnconfigure(0, minsize=max(x.winfo_reqwidth() for x in f.grid_slaves()) + 34)
        self._deplier(self.familles, False)
        self._deplier(["Appareil"], True)
        self._maj_cases()
        self.v["memo_mdp"] = tk.BooleanVar(value=False)  # menu « Mots de passe »
        self.v["mqtt_port"].set("1883")
        self.v["mqtt_prefixe"].set(PREFIXE_DEFAUT)
        self._construire_menu()

    # ---- cases du formulaire (réglages à envoyer) -----------------------------
    def _cocher(self, lignes, valeur):
        for k in lignes:
            self.lignes[k].set(valeur)

    def _cocher_famille(self, nom):
        """Case d'une famille : tout cocher, ou tout décocher si tout l'est déjà."""
        lignes = self.familles[nom]["lignes"]
        if all(self.lignes[k].get() for k in self._sans_risque(lignes)):
            self._cocher(lignes, False)
        else:
            self._cocher(self._sans_risque(lignes), True)

    def _sans_risque(self, lignes):
        """Lignes que « tout cocher » peut cocher (voir SENSIBLES)."""
        return [k for k in lignes if not self.extras.get(k, {}).get("avis")]

    def _confirmer_sensible(self, k):
        """Réglage sensible coché ou activé à la main : avertit, et annule si c'est non."""
        x = self.extras[k]
        if not (self.lignes[k].get() and x["var"].get()):
            return
        if not messagebox.askyesno("Shelly", f"{x['famille']}, « {x['libelle']} »\n\n{x['avis']}"
                                   "\n\nLe cocher quand même ?", icon="warning", default="no"):
            v = x["valeur"]
            x["var"].set(v if isinstance(v, bool) else texte_valeur(v))
            self.lignes[k].set(False)

    def _montrer_reglages(self):
        """Lignes « tous les autres réglages » : celles de l'appareil relu ou copié
        (self.modele), avec leur valeur, rangées dans les familles. Aucune n'est cochée."""
        m = self.modele
        for fa in self.familles.values():
            for w in fa["extras"]:
                w.destroy()
            fa["extras"] = []
            fa["lignes"] = [k for k in fa["lignes"] if k not in self.extras]
        for k in self.extras:
            del self.lignes[k]
        self.extras = {}
        for x in reglages_modele(m):
            self._ligne_reglage(x)
        self._deplier([n for n, fa in self.familles.items() if fa["ouverte"]], True)
        self._deplier([n for n, fa in self.familles.items() if not fa["ouverte"]], False)
        self.update_idletasks()
        f = self.cadre_formulaire
        f.columnconfigure(0, minsize=max([f.columnconfigure(0)["minsize"]] + [
            fa["corps"].winfo_reqwidth() + 34 for fa in self.familles.values()]))
        self.texte_modele.set(
            f"LED, protections, système… : {len(self.extras)} réglages relus sur {m['nom']}. "
            "Laisse la souris sur une ligne pour son explication."
            if m else "LED, protections, système… : relis ou copie un appareil pour les voir ici")
        self._maj_cases()

    def _ligne_reglage(self, x):
        fa = self.familles[x["famille"]]
        corps, n = fa["corps"], fa["corps"].grid_size()[1]
        k = json.dumps(x["cle"])
        gen1 = self.modele.get("gen") == 1
        avis = None if gen1 else SENSIBLES.get(cle_generique(x["cle"][0], x["cle"][1:]))
        verifier = (lambda *_: self._confirmer_sensible(k)) if avis else ""
        coche = tk.BooleanVar(value=False)
        self.lignes[k] = coche
        fa["lignes"].append(k)
        v = x["valeur"]
        # libellé long : sur deux lignes, pour ne pas élargir tout le formulaire
        w = ttk.Checkbutton(corps, text=textwrap.fill(("⚠ " if avis else "") + x["libelle"], 36),
                            variable=coche, command=verifier)
        w.grid(row=n, column=0, sticky="w", pady=1,
               columnspan=2 if x["cle"] == ("plannings",) else 1)
        fa["extras"].append(w)
        coche.trace_add("write", self._maj_cases)
        explication = aide_reglage(x["cle"], gen1)
        Bulle([w], explication)
        if x["cle"] == ("plannings",):
            self.extras[k] = dict(x, var=None)
            return
        if isinstance(v, bool):
            var = tk.BooleanVar(value=v)
            w = ttk.Frame(corps)
            for valeur, texte in ((True, "oui"), (False, "non")):
                ttk.Radiobutton(w, text=texte, variable=var, value=valeur,
                                command=verifier).pack(side="left", padx=(0, 8))
        else:
            var = tk.StringVar(value=texte_valeur(v))
            if x["choix"]:
                w = ttk.Combobox(corps, textvariable=var, values=x["choix"], width=14)
                w.bind("<MouseWheel>", self._rouler_formulaire)
                if avis:
                    w.configure(state="readonly")
                    w.bind("<<ComboboxSelected>>", verifier)
            else:
                w = ttk.Entry(corps, textvariable=var,
                              width=10 if isinstance(v, (int, float)) else 24)
        w.grid(row=n, column=1, sticky="w", padx=(6, 0), pady=1)
        fa["extras"].append(w)
        Bulle([w], explication)

        def modifie(*_):  # changé à la main : coché d'office
            coche.set(True)
            self._formulaire_modifie()

        var.trace_add("write", modifie)
        self.extras[k] = dict(x, var=var, avis=avis)

    def _modele_coche(self, plusieurs=False, neuf=False):
        """Réglages relus qui sont cochés, avec leur valeur du formulaire (None : aucun).
        ValueError (libellé) si une valeur n'est pas comprise."""
        choisis = {}
        for k, x in self.extras.items():
            if not self.lignes[k].get() or (plusieurs and x["propre"]):
                continue
            if neuf and x["cle"][0] == "wifi":
                continue  # le PC lui parle par ce Wi-Fi : réglé à la fin (« Couper… »)
            v = None
            if x["var"] is not None:
                v = x["var"].get()
                if not isinstance(x["valeur"], bool):
                    try:
                        v = lire_valeur(v.strip(), x["valeur"])
                    except ValueError:
                        raise ValueError(f"{x['famille']}, « {x['libelle']} » : valeur non "
                                         f"comprise ({v})") from None
                    if x["cle"][-1] == "ssl_ca":
                        v = v or None  # vide : sans chiffrement
            choisis[x["cle"]] = v
        return modele_reduit(self.modele, choisis) if choisis else None

    def _deplier(self, noms, ouvrir):
        for nom in noms:
            fa = self.familles[nom]
            fa["ouverte"] = ouvrir
            fa["fleche"].configure(text="▾" if ouvrir else "▸")
            if not fa["lignes"]:  # rien dans cette famille pour l'appareil relu
                fa["tete"].grid_remove()
                fa["corps"].grid_remove()
                continue
            fa["tete"].grid()
            if ouvrir:
                fa["corps"].grid()
            else:
                fa["corps"].grid_remove()

    def _coches(self):
        return {k for k, var in self.lignes.items() if var.get()}

    def _maj_cases(self, *_):
        """Cases et compteurs des familles, et bouton « Envoyer vers »."""
        for fa in self.familles.values():
            n = sum(self.lignes[k].get() for k in fa["lignes"])
            fa["var"].set(bool(n))
            fa["case"].state(["alternate" if 0 < n < len(fa["lignes"]) else "!alternate"])
            fa["compte"].configure(text=f"{n} / {len(fa['lignes'])}" if n else "")
        self._maj_envoi()

    def _bouton_envoi(self, parent):
        """Grand bouton « Envoyer vers : <appareil> » (tk : un bouton ttk ne se colore pas
        sous Windows). Son état est tenu par _maj_envoi, pas par self.boutons."""
        b = tk.Button(parent, command=self.configurer, font=("Segoe UI", 13, "bold"),
                      fg="white", activeforeground="white", activebackground="#17497f",
                      disabledforeground="#555555", pady=4, wraplength=400, relief="raised",
                      borderwidth=3)
        b.pack(fill="x", pady=(4, 8))
        return b

    def _maj_envoi(self):
        """Boutons « Envoyer vers » : destinataire et nombre de réglages cochés ; bleu si un
        clic envoie (après confirmation), gris s'il n'y a rien à envoyer, rose si la sélection
        ne le permet pas."""
        autres, sel = self._autres_choisis(), self.liste.selection()
        refus = bool(autres) and len(sel) > 1
        n = (sum(c.get() for c in self.coches_box.values()) if autres else len(self._coches()))
        if len(sel) == 1:
            cle = sel[0]
            nom = ((self.autres[cle]["nom"] if autres else self.liste.set(cle, "nom"))
                   or self.liste.set(cle, "modele") or self.liste.set(cle, "ip") or "sans nom")
        else:
            nom = f"{len(sel)} appareils" if sel else ""
        # sauvegarde à restaurer : part même si aucune ligne n'est cochée
        restaurer = bool(self.restauration and len(sel) == 1
                         and self.restauration["cle"] == sel[0])
        pret = bool(nom and (n or restaurer) and not refus and not self.occupe)
        texte = ("Envoi impossible : sélection à revoir" if refus else
                 f"Envoyer vers : {nom}" + (f" ({n})" if n else "") if nom else
                 "Aucun appareil choisi")
        for b in (self.bt_coller, self.bt_coller_box):
            b.configure(text=texte, state="normal" if pret else "disabled",
                        bg="#1f5fa8" if pret else "#d9b3b3" if refus else "#c8ccd2",
                        cursor="hand2" if pret else "")

    # ---- formulaire des autres équipements de la Livebox ------------------------
    # ce qui peut être changé (clés de self.equip_box)
    LIGNES_BOX = (("nom", "Nom"), ("dns", "Nom DNS"), ("type", "Type"), ("reservee", "Adresse IP réservée"))

    def _construire_panneau_box(self, droite, modele):
        """Même allure et même usage que celui des Shelly : une case par ligne, puis
        « Envoyer vers ». modele : rangée dont la hauteur est laissée libre en haut, pour que le
        bouton « Envoyer vers » ne change pas de place."""
        pb = self.panneau_box = ttk.Frame(droite)
        self._cale_box = ttk.Frame(pb)  # garde au panneau la largeur de l'autre
        self._cale_box.pack()
        self._modele_cale = modele
        self.bt_coller_box = self._bouton_envoi(pb)
        self.titre_box = ttk.Label(pb, wraplength=420, font=("Segoe UI", 11, "bold"))
        f = ttk.LabelFrame(pb, labelwidget=self.titre_box, padding=6)
        f.pack(fill="x", pady=(4, 0))
        self.corps_box = ttk.Frame(f)
        self.corps_box.columnconfigure(0, minsize=180)
        self.corps_box.columnconfigure(1, minsize=234)  # adresse et bouton côte à côte
        self.v_box, self.coches_box, self.champs_box = {}, {}, {}
        for n, (k, texte) in enumerate(self.LIGNES_BOX):
            self.v_box[k], self.coches_box[k] = tk.StringVar(), tk.BooleanVar(value=False)
            ttk.Checkbutton(self.corps_box, text=texte, variable=self.coches_box[k]).grid(
                row=n, column=0, sticky="w", pady=1)
            if k == "type":
                e = ttk.Combobox(self.corps_box, textvariable=self.v_box[k], width=29,
                                 state="readonly", height=20)
                e.bind("<MouseWheel>", lambda _: "break")  # la molette changerait la valeur
            else:
                e = ttk.Entry(self.corps_box, textvariable=self.v_box[k],
                              width=15 if k == "reservee" else 32)
            self.champs_box[k] = e
            e.grid(row=n, column=1, sticky="w", padx=(6, 0), pady=1)
            e.bind("<Return>", lambda _: None if self.occupe else self.configurer())
            # une valeur changée coche sa ligne ; revenue à celle d'avant, elle la décoche
            self.v_box[k].trace_add("write", lambda *_, k=k: self.coches_box[k].set(
                self.v_box[k].get().strip() != self.depart_box.get(k, "")))
            self.coches_box[k].trace_add("write", lambda *_: self._maj_envoi())
        n = [k for k, _ in self.LIGNES_BOX].index("reservee")
        self.bt_ip_box = ttk.Button(
            self.corps_box, text="Mettre l'actuelle",  # avec l'adresse : _maj_panneau
            command=lambda: self.v_box["reservee"].set(self.autres[self.cle_box]["ip"]))
        self.bt_ip_box.grid(row=n, column=1, sticky="e", padx=(6, 0), pady=1)
        ttk.Button(self.corps_box, text="Proposer une adresse libre",
                   command=self._proposer_adresse).grid(
            row=len(self.LIGNES_BOX), column=1, sticky="w", padx=(6, 0), pady=1)
        self.aide_box = ttk.Label(f, foreground="gray", wraplength=400)
        self.cle_box, self.lu_box = None, {}  # équipement montré, valeurs lues dans la box
        self.depart_box = {}  # valeurs inscrites au départ : sans réservation, l'adresse actuelle

    def _maj_panneau(self):
        """Formulaire de droite selon la sélection. Celui des Shelly n'est que caché : ses
        valeurs et ses cases sont intactes au retour."""
        autres, sel = self._autres_choisis(), self.liste.selection()
        if not autres:
            self.cle_box = None
            if not self.panneau_shelly.winfo_manager():
                self.panneau_box.pack_forget()
                self.panneau_shelly.pack(fill="both", expand=True)
            return
        if not self.panneau_box.winfo_manager():
            self._cale_box.configure(width=self.panneau_shelly.winfo_reqwidth(),
                                     height=self._modele_cale.winfo_reqheight() + 4)
            self.panneau_shelly.pack_forget()
            self.panneau_box.pack(fill="both", expand=True)
        self.aide_box.pack_forget()
        if len(sel) > 1:
            self.cle_box = None
            self.corps_box.pack_forget()
            self.titre_box.configure(text="Réglages à envoyer")
            self.aide_box.configure(text=(
                "Plusieurs équipements de la Livebox sont sélectionnés : choisis-en un seul "
                "pour changer ses réglages." if len(autres) == len(sel) else
                "La sélection mélange des Shelly et d'autres équipements de la Livebox : "
                "choisis seulement des Shelly, ou un seul autre équipement."))
            self.aide_box.pack(anchor="w")
            return
        e = self.autres[autres[0]]
        lu = {k: e.get(k) or "" for k in self.v_box}
        depart = dict(lu, reservee=lu["reservee"] or e["ip"] or "", dns=self._dns_de(e))
        if (self.cle_box != autres[0] or lu != self.lu_box  # autre ligne, ou box relue
                or depart != self.depart_box):
            garder = {k for k in lu if self.cle_box == autres[0] and self.coches_box[k].get()
                      and lu[k] == self.lu_box.get(k)}  # en cours de saisie
            self.cle_box, self.lu_box, self.depart_box = autres[0], lu, depart
            for k in lu:
                if k not in garder:
                    self.v_box[k].set(depart[k])
                    self.coches_box[k].set(False)
        self.titre_box.configure(text=f"Réglages à envoyer — {e['nom'] or 'sans nom'}")
        self.corps_box.pack(fill="x", anchor="w")
        # bouton utile seulement si la réservation n'est pas l'adresse actuelle
        if e["ip"] and lu["reservee"] and lu["reservee"] != e["ip"]:
            self.bt_ip_box.configure(text=f"Mettre {e['ip']}")
            self.bt_ip_box.grid()
        else:
            self.bt_ip_box.grid_remove()
        types = {t for g, t in TYPES_BOX.items() if g not in TYPES_REPETEUR}
        self.champs_box["type"].configure(
            values=sorted(types | ({e["type"]} - {""}), key=str.casefold),
            state="disabled" if e["genre"] in TYPES_REPETEUR else "readonly")
        self.aide_box.configure(text=(
            f"Adresse actuelle : {e['ip'] or 'aucune (absent)'}. "
            + (f"Adresse réservée : {lu['reservee']} ; champ vidé = réservation retirée. "
               if lu["reservee"] else
               "Pas de réservation : coche la case pour que la Livebox lui donne toujours "
               "l'adresse inscrite. " if e["ip"] else
               "Pas de réservation : tape une adresse, ou clique « Proposer une adresse libre ». ")
            + "Si elle est déjà prise, rien n'est envoyé et une adresse libre est proposée.\n"
            "Nom DNS : lettres sans accent, chiffres et tirets ; il marche avec ou sans .home.\n"
            "Ces réglages sont faits dans la box : l'équipement lui-même ne reçoit rien."))
        self.aide_box.pack(anchor="w", pady=(4, 0))

    def _proposer_adresse(self):
        """Bouton « Proposer une adresse libre » : la met dans le formulaire, sans rien envoyer.
        Sert surtout pour un équipement absent, qui n'a pas d'adresse actuelle."""
        if self.occupe:
            messagebox.showinfo("Livebox", "Une opération est en cours : attends qu'elle se "
                                           "termine.")
            return
        mdp = self._secret_session(
            "livebox", "Livebox", "Mot de passe administrateur de la Livebox :",
            sans_redemander=True)
        if mdp and self.cle_box:
            self._tache(self._chercher_adresse, self.cle_box, mdp)

    def _chercher_adresse(self, cle, mdp):
        self.log("Livebox : recherche d'une adresse libre…")
        box = self._connexion_box(mdp)
        try:
            equip, baux, plage = box.equipements(), box.baux_fixes(), box.plage_dhcp()
        finally:
            box.fermer()
        if baux is None:
            raise ErreurShelly("réservations non lues dans la Livebox : pas d'adresse proposée")
        reseau = {"base": "192.168.1", "baux": baux, "plage": plage,
                  "occupees": {x["ip"]: (x["nom"], x["mac"], x["actif"]) for x in equip
                               if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", x["ip"] or "")}}
        libre = adresse_libre(reseau, None)  # None : une autre que celle qu'il a déjà
        if not libre:
            self.log("  ✗ aucune adresse libre au-delà de la plage distribuée par la box")
            self.prevenir("Livebox", "Aucune adresse libre trouvée au-delà de la plage que la "
                                     "Livebox distribue automatiquement.")
            return
        self.log(f"  ✓ {libre} est libre : « Envoyer vers » la réservera (rien n'est encore changé)")
        self.ui(lambda: self.cle_box == cle and self.v_box["reservee"].set(libre))

    @staticmethod
    def _dns_pris(dns, ip, equip=(), cle=None):
        """Qui a déjà ce nom DNS (autre équipement de la box, ou autre adresse), "" si libre."""
        autre = next((x["nom"] or x["mac"] for x in equip
                      if x["cle"] != cle and x.get("dns") == dns), None)
        repond = _dns_box(dns, 1, "192.168.1.1", 2)
        return " et ".join(x for x in (autre, repond if repond != ip else None) if x)

    def _dns_de(self, e):
        """Nom DNS d'un équipement de la box : celui qu'elle a noté, sinon celui que son DNS
        répond pour son adresse actuelle."""
        return e.get("dns") or (self.dns.get(e["ip"], "") if e.get("actif") else "")

    def _coller_box(self):
        """« Envoyer vers » pour un équipement de la Livebox qui n'est pas un Shelly."""
        e = self.autres[self.cle_box]
        if not any(c.get() for c in self.coches_box.values()):
            messagebox.showinfo("Livebox", "Aucun réglage coché : change une valeur, sa case "
                                           "se coche toute seule.")
            return
        voulu = {k: self.v_box[k].get().strip() for k, c in self.coches_box.items() if c.get()}
        if voulu.get("nom") == "":
            messagebox.showinfo("Livebox", "Tape d'abord le nouveau nom.")
            return
        if "dns" in voulu:
            voulu["dns"] = nom_dns_valide(voulu["dns"])
            if not voulu["dns"]:
                messagebox.showinfo("Livebox", DNS_INVALIDE)
                return
        if voulu.get("type") == "":
            messagebox.showinfo("Livebox", "Choisis d'abord le type dans la liste.")
            return
        if voulu == {"reservee": ""} and not e.get("reservee"):
            messagebox.showinfo("Livebox", "Aucune adresse à réserver : le champ est vide. Tape "
                                           "l'adresse voulue" + (
                                               f" (adresse actuelle : {e['ip']})."
                                               if e["ip"] else "."))
            return
        if all(v == (self._dns_de(e) if k == "dns" else e.get(k) or "")
               for k, v in voulu.items()):
            messagebox.showinfo("Livebox", "Les réglages cochés ont déjà ces valeurs : rien à "
                                           "changer.")
            return
        mdp = self._secret_session(
            "livebox", "Livebox", "Mot de passe administrateur de la Livebox :",
            sans_redemander=True)
        if mdp:
            self._tache(self._envoyer_box, self.cle_box, dict(e), voulu, mdp)

    def _envoyer_box(self, cle, e, voulu, mdp):
        """Relit la box, vérifie l'adresse demandée, fait confirmer, puis écrit. Une adresse
        prise : rien n'est écrit (ni le nom)."""
        self.log(f"Livebox : réglages de {e['nom'] or e['cle']}…")
        box = self._connexion_box(mdp)
        try:
            equip, baux = box.equipements(), box.baux_fixes()
            actuel = next((x for x in equip if x["cle"] == e["cle"]), None)
            if actuel is None:
                self.log("  ✗ la Livebox ne connaît plus cet équipement : rien n'est changé")
                return
            mac, qui = actuel["mac"], actuel["nom"] or actuel["mac"]
            nom, ip = voulu.get("nom"), voulu.get("reservee")
            dns, dns_avant = voulu.get("dns"), self._dns_de(actuel)
            if dns == dns_avant:
                dns = None
            if dns:  # déjà le nom d'un autre : rien n'est écrit
                qui_ = self._dns_pris(dns, actuel["ip"], equip, actuel["cle"])
                if qui_:
                    self.log(f"  ✗ nom DNS « {dns} » déjà pris ({qui_}) : rien n'est changé")
                    self.prevenir("Livebox", f"Le nom DNS « {dns} » est déjà pris ({qui_}).\n\n"
                                             "Rien n'a été envoyé : choisis-en un autre.")
                    return
            if nom:
                demande, nom = nom, self._nom_libre(equip, actuel, nom)
                if nom != demande:  # autre nom choisi, ou renoncé : le formulaire suit
                    self.ui(lambda: self.cle_box == cle
                            and self.v_box["nom"].set(nom or self.lu_box["nom"]))
            lignes = [f"Nom : {actuel['nom'] or 'sans nom'}  →  {nom}"] if nom else []
            type_ = voulu.get("type")
            genre = next((g for g, t in TYPES_BOX.items() if t == type_), None)
            if type_ == actuel["type"] or actuel["genre"] in TYPES_REPETEUR:
                genre = None
            if dns:
                lignes.append(f"Nom DNS : {dns_avant or 'aucun'}  →  {dns}")
            if genre:
                lignes.append(f"Type : {actuel['type'] or 'aucun'}  →  {type_}")
            avis = ""
            if ip is not None:
                if baux is None:
                    self.log("  ✗ réservations non lues dans la Livebox : rien n'est changé")
                    self.prevenir("Livebox", "Les adresses réservées n'ont pas pu être lues dans "
                                             "la Livebox : rien n'est changé.")
                    return
                if re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip):
                    ip = ".".join(str(int(x)) for x in ip.split("."))  # 192.168.1.08 → .8
                deja = baux.get(mac, "")
                if ip == deja:
                    ip = None
            if ip:
                reseau = {"base": "192.168.1", "baux": baux, "plage": box.plage_dhcp(),
                          "occupees": {x["ip"]: (x["nom"], x["mac"], x["actif"]) for x in equip
                                       if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", x["ip"] or "")}}
                pb = probleme_adresse(ip, mac, reseau)
                if pb:
                    self.log(f"  ✗ {ip} : {pb} ; rien n'est changé")
                    libre = adresse_libre(reseau, mac)
                    if self.demander("Livebox", f"{ip} ne peut pas être réservée pour {qui} :\n"
                                     f"{pb}.\n\nRien n'a été envoyé.\n\n" + (
                                         f"Adresse libre : {libre}. La mettre dans le formulaire ?"
                                         if libre else "Aucune adresse libre trouvée : revenir à "
                                                       "la valeur d'avant ?")):
                        self.ui(lambda: self.cle_box == cle and self.v_box["reservee"].set(
                            libre or self.depart_box["reservee"]))
                    return
                if ip != actuel["ip"]:
                    avis = (f"Son adresse actuelle est {actuel['ip'] or 'inconnue'} : il FAUDRA "
                            "LE REDÉMARRER pour qu'il prenne la nouvelle (sinon, au "
                            "renouvellement de son adresse, au plus 24 h). Vérifie que rien "
                            "n'utilise l'ancienne (Jeedom, scripts, MQTT, raccourcis…).")
            elif ip == "":
                avis = (f"ATTENTION : le champ de l'adresse est vide, sa réservation ({deja}) va "
                        "donc être RETIRÉE.\nLa box efface aussi son adresse en cours : il faudra "
                        "le redémarrer pour qu'elle lui en redonne une, peut-être différente.")
            if ip is not None:
                lignes.append(f"Adresse IP réservée : {deja or 'aucune'}  →  {ip or 'aucune'}")
            if dns and dns_avant:
                avis += ("\n\n" if avis else "") + "ATTENTION : " + AVIS_DNS.format(dns_avant) + "."
            if not lignes:
                self.log("  · la Livebox a déjà ces valeurs : rien à changer")
                self.ui(self._lancer_noms_box)
                return
            if not self.demander("Livebox", f"Changer dans la Livebox, pour {qui} :\n\n"
                                 + "\n".join(lignes) + (f"\n\n{avis}" if avis else "")
                                 + ("\n\nRetirer la réservation ?" if ip == "" else
                                    "\n\nEnvoyer ?"),
                                 "warning" if ip == "" else "question"):
                self.log("  · annulé : rien n'est changé")
                if ip == "":  # champ vidé par erreur : l'adresse y revient
                    self.ui(lambda: self.cle_box == cle and self.v_box["reservee"].set(deja))
                return
            echecs, suite = [], ""
            if nom:
                try:
                    mis = self._renommer_box(box, e["cle"], nom)
                    self.log(f"  ✓ nom : {mis} (vérifié)" if mis else "  · nom inchangé")
                    if not mis:
                        self.ui(lambda: self.cle_box == cle
                                and self.v_box["nom"].set(self.lu_box["nom"]))
                except Exception as err:
                    echecs.append(f"Nom « {nom} » : {err}")
            if dns:
                try:
                    box.nommer_dns(e["cle"], dns)
                    self.log(f"  ✓ nom DNS : {dns} (vérifié)")
                except Exception as err:
                    echecs.append(f"Nom DNS « {dns} » : {err}")
            if genre:
                try:
                    box.changer_type(e["cle"], genre)
                    self.log(f"  ✓ type : {type_} (vérifié)")
                except Exception as err:
                    echecs.append(f"Type « {type_} » : {err}")
            if ip is not None:
                try:
                    if ip:
                        box.reserver(mac, ip)
                        self.log(f"  ✓ adresse {ip} réservée (vérifié)")
                        if ip != actuel["ip"] or deja:
                            suite = f"Redémarre {qui} maintenant, pour qu'il prenne l'adresse {ip}."
                    else:
                        box.liberer(mac)
                        self.log(f"  ✓ réservation de {deja} retirée (vérifié)")
                        suite = (f"Redémarre {qui} maintenant, pour que la Livebox lui redonne "
                                 "une adresse.")
                except Exception as err:
                    echecs.append(f"Adresse IP réservée : {err}")
                    if deja:
                        suite = (f"La box a pu effacer l'adresse en cours de {qui} : redémarre-le "
                                 "s'il ne répond plus.")
            for x in echecs:
                self.log(f"  ✗ {x}")
            if suite:
                self.log(f"  ! {suite}")
            self.ui(self._lancer_noms_box)  # tableau et formulaire à jour
            if echecs or suite:
                self.prevenir("Livebox", "\n\n".join(
                    (["La Livebox n'a pas fait ce changement :"] + echecs if echecs else [])
                    + ([suite] if suite else [])))
        finally:
            box.fermer()

    MAX_SUPPRIMER = 20  # équipements par confirmation : la liste doit tenir à l'écran

    def _supprimables(self):
        """Sélection à supprimer de la box : seulement des équipements absents qui ne sont pas
        des Shelly, sinon []."""
        sel = self.liste.selection()
        return list(sel) if all(c in self.autres and c in self.absent for c in sel) else []

    def supprimer_box(self):
        """Clic droit : efface de la Livebox des équipements absents et leur réservation."""
        cles = self._supprimables()
        if not cles:
            messagebox.showinfo("Livebox", "Seuls les équipements absents, et qui ne sont pas des "
                                           "Shelly, peuvent être supprimés de la Livebox.")
            return
        if len(cles) > self.MAX_SUPPRIMER:
            messagebox.showinfo("Livebox", f"{self.MAX_SUPPRIMER} équipements au plus à la fois.")
            return
        mdp = self._secret_session(
            "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour y supprimer "
                                  "des équipements :", sans_redemander=True)
        if mdp:
            self._tache(self._supprimer_box, [dict(self.autres[c]) for c in cles],
                        [self._texte_absence(self.absent[c]) for c in cles], mdp)

    @staticmethod
    def _refus_suppression(e, equip, baux):
        """Pourquoi ne pas supprimer cet équipement, d'après la box relue ; "" si possible."""
        x = next((x for x in equip if x["cle"] == e["cle"]), None)
        if x is None:
            return "la Livebox ne le connaît plus"
        if x["actif"] is not False:
            return "la Livebox le voit connecté"
        ip = x["ip"] or baux.get(x["mac"]) or ""
        if ip and mac_a_l_adresse(ip) == x["mac"]:
            return f"il répond sur {ip}"
        return ""

    def _supprimer_box(self, choix, absences, mdp):
        self.log(f"Livebox : suppression de {len(choix)} équipement(s)…")
        box = self._connexion_box(mdp)
        try:
            def relire():
                equip, baux = box.equipements(), box.baux_fixes()
                if baux is None:
                    raise ErreurShelly("réservations non lues dans la Livebox : rien n'est supprimé")
                return equip, baux

            equip, baux = relire()
            gardes, retenus, lignes = [], [], []
            for e, absence in zip(choix, absences):
                qui, mac = e["nom"] or e["mac"], e["mac"]
                refus = self._refus_suppression(e, equip, baux)
                if refus:
                    gardes.append(f"{qui} : {refus}")
                    continue
                retenus.append(e)
                lignes.append(f"• {qui} — " + ", ".join(x for x in (
                    mac_lisible(mac),
                    fabricant(mac) or "fabricant inconnu",
                    f"{baux[mac]} réservée" if baux.get(mac) else "",
                    "absent depuis " + ("une durée inconnue" if absence == "?" else absence))
                    if x))
            for x in gardes:
                self.log(f"  · gardé : {x}")
            if not retenus:
                self.prevenir("Livebox", "Rien n'est supprimé :\n\n" + "\n".join(gardes))
                self.ui(self._lancer_noms_box)
                return
            if not self.demander(
                    "Livebox", f"Supprimer de la Livebox ({len(retenus)}) :\n\n" + "\n".join(lignes)
                    + ("\n\nGardés :\n" + "\n".join(gardes) if gardes else "")
                    + "\n\nLeur nom, leur type et leur adresse réservée seront perdus. Un appareil "
                      "seulement débranché réapparaîtra à sa prochaine connexion, sans ces "
                      "réglages.\n\nSupprimer ?", "warning"):
                self.log("  · annulé : rien n'est supprimé")
                return
            echecs, partis = [], set()
            for e in retenus:
                qui, mac, liberee = e["nom"] or e["mac"], e["mac"], ""
                try:
                    equip, baux = relire()  # il a pu revenir pendant la question
                    refus = self._refus_suppression(e, equip, baux)
                    if refus:
                        raise ErreurShelly(refus)
                    if baux.get(mac):
                        box.liberer(mac)
                        liberee = baux[mac]
                    box.oublier(e["cle"])
                    partis.add(e["cle"])
                    self.log(f"  ✓ {qui} supprimé" + (
                        f", réservation de {liberee} retirée" if liberee else "") + " (vérifié)")
                except Exception as err:
                    texte = f"{qui} : {err}"
                    if liberee:  # toujours dans la box : sa réservation lui est rendue
                        try:
                            box.reserver(mac, liberee)
                            texte += f" ; sa réservation ({liberee}) est remise"
                        except Exception as err2:
                            texte += (f" ; ATTENTION, sa réservation ({liberee}) est retirée et "
                                      f"n'a pas pu être remise ({err2})")
                    echecs.append(texte)
                    self.log(f"  ✗ {texte}")

            def retirer():
                self.equip_box = [x for x in self.equip_box if x["cle"] not in partis]
                self._montrer_autres()
                self._lancer_noms_box()

            self.ui(retirer)
            if echecs:
                self.prevenir("Livebox", "Non supprimés :\n\n" + "\n\n".join(echecs))
        finally:
            box.fermer()

    def _preparer_copie(self, col):
        """Dernière ligne du clic droit : « Copier DNS », « Copier IP »… selon la colonne
        cliquée ; une ligne de texte par appareil sélectionné."""
        def valeur(cle):
            v = self.fw.get(cle, "") if col == "fw" else str(self.liste.set(cle, col))
            return v.split(" (réservée")[0].strip() if col == "ip" else v.strip()

        choisis = set(self.liste.selection())
        valeurs = [v for v in (valeur(c) for c in self.liste.get_children() if c in choisis) if v]

        def copier():
            self.clipboard_clear()
            self.clipboard_append("\n".join(valeurs))
            self.log("· copié : " + ", ".join(valeurs))

        texte = "Copier " + {"ip": "IP", "dns": "DNS", "etat": "genre de mot de passe"}.get(
            col, self.titres[col])
        if len(valeurs) > 1:
            texte += f" ({len(valeurs)} appareils)"
        elif valeurs:
            texte += " : " + (valeurs[0] if len(valeurs[0]) <= 40 else valeurs[0][:39] + "…")
        self.menu_liste.entryconfigure("end", label=texte, command=copier,
                                       state="normal" if valeurs else "disabled")

    def _construire_menu(self):
        def si_libre(cmd):
            def lancer():
                if self.occupe:
                    self.log("· une opération est en cours : attends qu'elle se termine")
                else:
                    cmd()
            return lancer

        # entrées (menu, position) qui ne concernent que les Shelly sélectionnés, et « Envoyer vers »,
        # qui sert aussi aux autres équipements de la box : grisées selon la sélection
        self.entrees_shelly, self.entrees_coller = [], []
        toujours = (self.chercher_neuves, self.chercher_reseau, self.ajouter_ip,
                    self.sauvegarder_tous, self.lire_pieces, self.liste.disposer,
                    self.memoriser_reseau, self.comparer_reseau,
                    self.changer_mdp_commun, self.mettre_a_jour,  # … : voir _maj_bouton_firmware
                    self.diagnostic)  # laisse de côté ce qui n'est pas un Shelly

        def noter(menu, commande):
            if commande == self.configurer:
                self.entrees_coller.append((menu, menu.index("end")))
            elif commande not in toujours:
                self.entrees_shelly.append((menu, menu.index("end")))

        # clic droit sur la liste : les actions les plus courantes sur l'appareil cliqué
        self.menu_liste = tk.Menu(self, tearoff=0)
        for e in (("Relire (remplace le formulaire)", self.lire),
                  ("Prendre comme modèle (copier)", self.prendre_modele),
                  ("Prendre comme modèle pour un appareil neuf",
                   lambda: self.prendre_modele(pour_neuf=True)),
                  ("Envoyer les réglages cochés vers cet appareil…", self.configurer),
                  None,
                  ("Diagnostic…", self.diagnostic),
                  ("Restaurer une sauvegarde sur cet appareil…", self.restaurer)):
            if e is None:
                self.menu_liste.add_separator()
            else:
                self.menu_liste.add_command(label=e[0], command=si_libre(e[1]))
                noter(self.menu_liste, e[1])

        self.menu_liste.add_separator()
        self.menu_liste.add_command(label="Supprimer de la Livebox…",
                                    command=si_libre(self.supprimer_box))
        i_supprimer = self.menu_liste.index("end")
        self.menu_liste.add_separator()
        self.menu_liste.add_command(label="Copier")  # toujours la dernière : selon la colonne

        def clic_droit(ev):
            ligne = self.liste.identify_row(ev.y)
            if not ligne:
                return
            col = (self.liste.fige if ev.widget is not self.liste else
                   self.liste.column(self.liste.identify_column(ev.x), "id"))
            if ligne not in self.liste.selection():
                self.liste.selection_set(ligne)
            self.liste.focus(ligne)
            self.menu_liste.entryconfigure(
                i_supprimer, state="normal" if self._supprimables() else "disabled")
            self._preparer_copie(col)
            self.menu_liste.tk_popup(ev.x_root, ev.y_root)

        self.liste.lier("<Button-3>", clic_droit)

        barre = self.barre_outils
        menus = (
            ("Appareils", (
                ("Chercher les appareils neufs", self.chercher_neuves),
                ("Scan du réseau", self.chercher_reseau),
                ("Ajouter une IP…", self.ajouter_ip),
                None,
                ("Sauvegarder la configuration de tous les appareils", self.sauvegarder_tous),
                ("Relire Jeedom (pièces, noms…)", self.lire_pieces),
                ("Mémoriser le réseau…", self.memoriser_reseau),
                ("Comparer le réseau…", self.comparer_reseau))),
            ("Appareil(s) sélectionné(s)", (
                ("Relire (remplace le formulaire)", self.lire),
                ("Prendre comme modèle (copier)", self.prendre_modele),
                ("Prendre comme modèle pour un appareil neuf",
                 lambda: self.prendre_modele(pour_neuf=True)),
                ("Diagnostic…", self.diagnostic),
                ("Envoyer les réglages cochés…", self.configurer),
                ("Restaurer une sauvegarde sur cet appareil…", self.restaurer),
                ("Mettre à jour le firmware", self.mettre_a_jour))),
            ("Mots de passe", (
                ("Mot de passe des appareils sélectionnés…", self.mot_de_passe_selection),
                ("Changer le mot de passe commun sur tous les appareils…",
                 self.changer_mdp_commun),
                ("Ne plus retenir le mot de passe des appareils sélectionnés entre deux "
                 "sessions…", self.effacer_mdp_propres),
                None)),
        )
        def deroulant(titre):
            b = ttk.Menubutton(barre, text=titre)
            b.pack(side="left", padx=(0, 6))
            m = tk.Menu(b, tearoff=0)
            b.configure(menu=m)
            return m

        def bouton(titre, commande):
            b = ttk.Button(barre, text=titre, command=commande)
            b.pack(side="left", padx=(0, 6))
            return b

        for titre_menu, entrees in menus:
            m = deroulant(titre_menu)
            for e in entrees:
                if e is None:
                    m.add_separator()
                else:
                    m.add_command(label=e[0], command=si_libre(e[1]))
                    noter(m, e[1])
                    if e[1] == self.mettre_a_jour:
                        self.menu_maj = (m, m.index("end"))
            if titre_menu == "Mots de passe":
                m.add_checkbutton(label="Retenir les mots de passe d'une ouverture à l'autre "
                                        "(commun, MQTT, Wi-Fi, propres, clé Jeedom, Livebox ; "
                                        "chiffrés par le mot de passe maître)",
                                  variable=self.v["memo_mdp"])
                m.add_command(label="Changer le mot de passe maître…",
                              command=si_libre(self.changer_maitre))
        # une seule commande chacune : un bouton, sans menu déroulant
        b = bouton("Jeedom…", si_libre(self.equipement_jeedom))
        if self.equipement_jeedom not in toujours:  # grisé comme les entrées Shelly
            self.entrees_shelly.append((BoutonEntree(b), 0))
        bouton("Livebox…", si_libre(self.noms_livebox))
        bouton("Bluetooth…", si_libre(self.capteurs_blu))
        m = deroulant("Affichage")
        m.configure(postcommand=lambda m=m: self._menu_affichage(m))
        m = deroulant("Configuration")
        m.add_command(label="Adresse de Jeedom…", command=si_libre(self._regler_jeedom))
        m.add_command(label="Bouton vers l'autre programme…", command=self._regler_autre)
        # vers Chauffage : à droite de Configuration, comme le bouton ShellyConfig de Chauffage
        self.b_autre = bouton(self.autre["libelle"], self._ouvrir_autre)

    # ---- menu Affichage : colonnes du tableau affichées ou non ---------------
    def _menu_affichage(self, m):
        """Refait à chaque ouverture. Cases dessinées, comme dans Chauffage : Windows n'en
        montre pas devant une ligne décochée."""
        m.delete(0, "end")
        m.add_command(label="Colonnes du tableau des appareils :", state="disabled")
        vues = set(self.liste.ordre())
        for c, _ in self.liste.origine:
            if c == self.liste.fige:
                m.add_command(label=f"☑  {self.titres[c]}   (toujours affichée)",
                              state="disabled")
                continue
            coche = c in vues
            m.add_command(label=f"{'☑' if coche else '☐'}  {self.titres[c]}",
                          command=lambda c=c, v=not coche: self.liste.montrer(c, v))
        m.add_separator()
        m.add_command(label="Tout afficher", state="normal" if self.liste.cachees() else "disabled",
                      command=lambda: [self.liste.montrer(c, True) for c in self.liste.cachees()])
        m.add_command(label="Remettre les colonnes d'origine (ordre, largeurs, toutes affichées)",
                      command=self.liste.disposer)
        m.add_command(label="Les colonnes se déplacent aussi en glissant leur titre, dans tous "
                            "les tableaux", state="disabled")

    # ---- bouton vers Chauffage -------------------------------------------
    @staticmethod
    def _lire_autre():
        try:
            with open(FICHIER_REGLAGES, encoding="utf-8") as f:
                return json.load(f).get("autre_programme")
        except (OSError, ValueError, AttributeError):
            return None

    @staticmethod
    def _autre_programme(memo):
        return autre_programme(memo, "Chauffage")

    def _ouvrir_autre(self):
        if self.autre["commande"]:
            ouvrir_programme(self, self.b_autre, self.autre, TITRE_CHAUFFAGE)
        elif not montrer_fenetre(TITRE_CHAUFFAGE):
            self._regler_autre()  # pas encore de commande

    def _regler_autre(self):
        voulu = regler_programme(self, self.autre, "Chauffage", "chauffage")
        if not voulu or not self._ecrire_reglage("autre_programme", voulu):
            return
        self.autre_memo, self.autre = voulu, self._autre_programme(voulu)
        self.b_autre.configure(text=self.autre["libelle"])

    def _ecrire_reglage(self, cle, valeur):
        """Enregistre cette ligne seulement : le reste l'est à la fermeture. False si refusé."""
        try:
            try:
                with open(FICHIER_REGLAGES, encoding="utf-8") as f:
                    memo = json.load(f)
            except FileNotFoundError:
                memo = {}
            memo[cle] = valeur
            with open(FICHIER_REGLAGES, "w", encoding="utf-8") as f:
                json.dump(memo, f, ensure_ascii=False, indent=2)
        except (OSError, ValueError) as e:
            messagebox.showwarning("Configuration", f"Pas enregistré : {e}", parent=self)
            return False
        return True

    # ---- adresse de Jeedom -----------------------------------------------
    def _demander_adresse_jeedom(self, parent=None):
        """Demande l'adresse de Jeedom et l'enregistre. False si on renonce."""
        propose = JEEDOM["hote"] or self.v["mqtt_hote"].get().strip()  # souvent la même machine
        erreur = ""
        while True:
            val = demander_secret(
                parent or self, "Adresse de Jeedom", erreur + "Nom ou adresse IP de Jeedom sur le "
                "réseau, comme dans le navigateur\n(exemples : jeedom.local, 192.168.1.20, "
                "192.168.1.20:8080) :", propose, masque="")
            if val is None:
                return False
            hote = adresse_jeedom(val)
            if hote:
                break
            erreur, propose = "Ce n'est pas une adresse.\n\n", val
        JEEDOM["hote"] = hote
        self._ecrire_reglage("jeedom_hote", hote)
        return True

    def _regler_jeedom(self):
        avant = JEEDOM["hote"]
        if self._demander_adresse_jeedom() and JEEDOM["hote"] != avant:
            self.log(f"✓ adresse de Jeedom : {JEEDOM['hote']}")
            self._lancer_pieces()  # la colonne « Pièce » se remplit, si la clé est connue

    # ---- outils ----------------------------------------------------------
    def _vider_journal(self):
        self.journal.configure(state="normal")
        self.journal.delete("1.0", "end")
        self.journal.configure(state="disabled")

    def log(self, texte):
        # date et heure prises au moment du message (pas à son affichage)
        self.file.put(("log", (time.strftime("%d/%m %H:%M:%S"), texte)))

    def ui(self, fonction):
        self.file.put(("ui", fonction))

    def _vider_file(self):
        try:
            while True:
                genre, x = self.file.get_nowait()
                if genre == "log":
                    quand, texte = x if isinstance(x, tuple) else ("", x)
                    self.journal.configure(state="normal")
                    self.journal.insert("end", quand + "  ", ("heure",), texte + "\n")
                    self.journal.see("end")
                    self.journal.configure(state="disabled")
                else:
                    x()
        except queue.Empty:
            pass
        self.after(100, self._vider_file)

    def _tache(self, fonction, *args):
        if self.occupe:
            self.log("✗ une opération est déjà en cours : attends qu'elle se termine, puis "
                     "recommence (rien n'a été fait)")
            return
        self.occupe = True
        for x in self.boutons:
            x.state(["disabled"])
        self._maj_envoi()

        def lancer():
            try:
                fonction(*args)
            except ErreurShelly as e:
                self.log(f"✗ {e}")
            except Exception as e:
                self.log(f"✗ Erreur : {e!r}")
            finally:
                self.ui(self._fin_tache)

        threading.Thread(target=lancer, daemon=True).start()

    def _fin_tache(self):
        self.occupe = False
        self.seuils.clear()  # une configuration ou une réparation a pu changer le seuil Wi-Fi
        self.prefixes.clear()  # … ou les topics MQTT (colonne « Pièce »)
        for x in self.boutons:
            x.state(["!disabled"])
        self._maj_voyant()

    def _mettre_prise(self, cle, ip, ssid=None, nom="", modele="", fw="", etat="", infos=None):
        existe = self.liste.exists(cle)
        sortie = self.liste.set(cle, "sortie") if existe else ""
        allume = self.liste.set(cle, "allume") if existe else ""
        absent = self.liste.set(cle, "absent") if existe else ""
        seuil = self.liste.set(cle, "seuil") if existe else ""
        signal = self.liste.set(cle, "signal") if existe else ""
        piece = self.liste.set(cle, "piece") if existe else self.pieces.get(cle, "")
        self.fw[cle] = fw
        ap = self.liste.set(cle, "ap") if existe else ""
        valeurs = (nom, modele, ip, self.dns.get(ip, ""), ap, sortie, fw, allume, absent, seuil, signal, piece,
                   etat or self._etat_mdp(cle, {**self.prises.get(cle, {}), **(infos or {})}),
                   mac_lisible(self._mac_de(cle)), fabricant(self._mac_de(cle)), self._systeme_de(self._mac_de(cle)))
        if cle in self.prises:
            self.liste.item(cle, values=valeurs)
        else:
            self.liste.insert("", "end", iid=cle, values=valeurs)
            self._trier(None)
        self.prises[cle] = {**self.prises.get(cle, {}), "ip": ip, "ssid": ssid, **(infos or {}),
                            "cle": cle}
        self._afficher_fw(cle)
        self._afficher_ip([cle])
        self._afficher_ap([cle])
        self._filtrer([cle])
        self._prevoir_dns()
        if self.autres:
            self._montrer_autres()  # il y figurait peut-être comme « autre équipement »

    # ---- colonne « Point d'accès » : box ou répéteur qui donne le Wi-Fi ---------
    def _nom_ap(self, cle):
        """Nom du point d'accès de l'appareil, "" si inconnu. Gen2+ : d'après ce qu'il
        annonce lui-même (à jour) ; Gen1 : d'après la Livebox (lue à chaque scan)."""
        bssid = self.bssid.get(cle)
        if bssid in self.ap_bssid:
            return self.ap_bssid[bssid]
        return self.ap_mac.get(self._mac_de(cle), "")

    @staticmethod
    def _mac_de(cle):
        """Adresse MAC d'un Shelly d'après sa clé (elle termine l'identifiant), ou ""."""
        mac = re.search(r"([0-9A-Fa-f]{12})$", cle)
        return mac.group(1).upper() if mac else ""

    def _afficher_ip(self, cles=None):
        """Colonne « Adresse IP » des Shelly, avec leur réservation dans la Livebox."""
        baux = {e["mac"]: e.get("reservee") for e in self.equip_box if e["mac"]}
        for cle in (cles if cles is not None else list(self.prises)):
            p = self.prises[cle]
            # un Shelly neuf (ssid) est encore sur son propre Wi-Fi, pas sur celui de la box
            reservee = baux.get(self._mac_de(cle)) if p["ssid"] is None else ""
            v = adresse_affichee({"ip": p["ip"], "reservee": reservee}, True)
            if self.liste.exists(cle) and self.liste.set(cle, "ip") != v:
                self.liste.set(cle, "ip", v)

    def _baux_lus(self, baux):
        """Réservations relues dans la Livebox après un changement (None : illisibles)."""
        if baux is None:
            return
        for e in self.equip_box:
            e["reservee"] = baux.get(e["mac"], "")
        self._montrer_autres()
        self._afficher_ip()

    def _afficher_ap(self, cles=None):
        change = []
        for cle in (cles if cles is not None else list(self.prises)):
            nom = self._nom_ap(cle)
            if self.liste.exists(cle) and self.liste.set(cle, "ap") != nom:
                self.liste.set(cle, "ap", nom)
                change.append(cle)
        if change:
            self._filtrer(change)

    # ---- colonne « Fabricant » : d'après le début de l'adresse MAC ---------------
    def _lancer_fabricants(self):
        """Charge la liste des fabricants (téléchargée au besoin) sans bloquer la fenêtre,
        puis remplit la colonne des lignes déjà affichées."""
        def charger():
            try:
                charger_fabricants(self.log)
            finally:
                self.ui(self._afficher_fabricants)

        threading.Thread(target=charger, daemon=True).start()

    def _afficher_fabricants(self):
        """Colonnes « Fabricant » et « Système » de toutes les lignes (après le chargement
        de la liste des fabricants ou une lecture de la Livebox)."""
        for cle in [*self.prises, *self.autres]:
            if self.liste.exists(cle):
                mac = self.autres[cle]["mac"] if cle in self.autres else self._mac_de(cle)
                for col, v in (("fabricant", fabricant(mac)), ("systeme", self._systeme_de(mac))):
                    if self.liste.set(cle, col) != v:
                        self.liste.set(cle, col, v)

    # ---- colonne « Nom DNS » : nom de l'appareil pour le DNS de la box -------------
    def _prevoir_dns(self, delai=800):
        """Relit les noms DNS un peu plus tard : une seule fois pour toutes les lignes qu'un
        scan ajoute à la suite."""
        if self._dns_prevu:
            self.after_cancel(self._dns_prevu)
        self._dns_prevu = self.after(delai, self._lancer_dns)

    def _ip_dns(self, cle):
        """Adresse actuelle de la ligne ; "" si absent (elle a pu être donnée à un autre) ou
        pas encore sur le réseau."""
        if cle in self.autres:
            return "" if cle in self.absent else self.autres[cle]["ip"]
        p = self.prises.get(cle) or {}
        return p.get("ip", "") if p.get("ssid") is None else ""

    def _lancer_dns(self):
        self._dns_prevu = None
        if self._dns_en_cours:
            self._prevoir_dns()
            return
        ips = sorted({self._ip_dns(c) for c in [*self.prises, *self.autres]} - {""})
        if ips:
            self._dns_en_cours = True
            threading.Thread(target=self._lire_dns, args=(ips,), daemon=True).start()

    def _lire_dns(self, ips):
        try:
            with ThreadPoolExecutor(8) as ex:
                lus = dict(zip(ips, ex.map(nom_dns, ips)))
            # pas de réponse : le nom d'avant est gardé
            self.ui(lambda: (self.dns.update({k: v for k, v in lus.items() if v is not None}),
                             self._afficher_dns()))
        finally:
            self._dns_en_cours = False

    def _afficher_dns(self):
        for cle in [*self.prises, *self.autres]:
            # équipement de la box : même valeur que son formulaire, aussi quand il est absent
            v = (self._dns_de(self.autres[cle]) if cle in self.autres
                 else self.dns.get(self._ip_dns(cle), ""))
            if self.liste.exists(cle) and self.liste.set(cle, "dns") != v:
                self.liste.set(cle, "dns", v)
        if self.cle_box in self.autres:
            self._maj_panneau()  # le formulaire montre aussi ce nom
        elif self._cle_dns:
            self._maj_ligne_dns(self._cle_dns)
        if self.v_filtre.get().strip():
            self._filtrer()

    def _systeme_de(self, mac):
        """Système de l'appareil d'après la dernière lecture de la Livebox, "" si inconnu."""
        return next((e.get("systeme", "") for e in self.equip_box if e["mac"] == mac), "")

    # ---- autres équipements de la Livebox, affichés sur demande ------------------
    def _autres_choisis(self):
        """Lignes sélectionnées qui ne sont pas des Shelly."""
        return [c for c in self.liste.selection() if c in self.autres]

    def _basculer_autres(self):
        if not self.v_autres.get() or self.equip_box:
            self._montrer_autres()
            return
        mdp = self._secret_session(
            "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour lire ses "
                                  "équipements :", sans_redemander=True)
        if not mdp:
            self.v_autres.set(False)
            return
        self.log("Lecture des équipements de la Livebox…")
        self._lancer_noms_box()

    def _valeurs_autre(self, e, absence):
        """Colonnes de la liste pour un équipement de la box (sauf « Nom DNS » : _dns_de)."""
        la = absence is None
        return {"nom": e["nom"], "ip": adresse_affichee(e, la),
                "modele": " ".join(x for x in (
                    e["type"], "(MAC privée)" if mac_privee(e["mac"]) else "") if x),
                "ap": self.ap_mac.get(e["mac"], "") if la else "",
                "absent": self._texte_absence(absence),
                "mac": mac_lisible(e["mac"]),
                "fabricant": fabricant(e["mac"]), "systeme": e.get("systeme", ""),
                # signal vu par la box (ces appareils ne sont pas interrogés)
                "signal": "" if not la else (
                    "câble" if not e.get("wifi") else
                    f"{e['signal']} dBm" if e.get("signal") is not None else "")}

    def _montrer_autres(self):
        """Met à jour les lignes des autres équipements (aucune si la case est décochée)."""
        voulus = {}
        if self.v_autres.get():
            installes = [(c, p) for c, p in self.prises.items() if p["ssid"] is None]
            macs = {self._mac_de(c) for c, _ in installes}
            ips = {p["ip"] for _, p in installes}
            for e in self.equip_box:
                if e["mac"] and e["mac"] not in macs and not (e["actif"] and e["ip"] in ips):
                    voulus["box:" + e["mac"]] = e
        for cle in [c for c in self.autres if c not in voulus]:
            del self.autres[cle]
            self.absent.pop(cle, None)
            self.caches.discard(cle)
            self.liste.delete(cle)
        absences = {cle: self._absence(e) for cle, e in voulus.items()}
        # les équipements connectés d'abord ; cet ordre est repris par _filtrer
        voulus = dict(sorted(voulus.items(), key=lambda x: (absences[x[0]] is not None,
                                                            x[1]["nom"].casefold())))
        for cle, e in voulus.items():
            la = absences[cle] is None
            self._noter_absence(cle, absences[cle])
            valeurs = self._valeurs_autre(e, absences[cle])
            if cle not in self.autres:
                self.liste.insert("", "end", iid=cle, values=("",) * len(self.titres))
            tags = () if la else ("absent",)
            if tuple(self.liste.item(cle, "tags")) != tags:
                self.liste.item(cle, tags=tags)
            for col, v in valeurs.items():
                if self.liste.set(cle, col) != v:
                    self.liste.set(cle, col, v)
        self.autres = voulus
        self._afficher_dns()
        self._prevoir_dns()
        self._filtrer()
        self._maj_voyant()

    # ---- présence sur le réseau (colonne « Absent depuis ») -----------------------
    RATES_ABSENT = 3  # vérifications sans réponse avant « absent » (un téléphone en veille
    #                   peut en manquer une)

    RELECTURE_BOX = 300  # secondes entre deux lectures de la Livebox pour les équipements
    #                      qu'elle dit présents sans adresse IP (invérifiables par ARP)

    def _absence(self, e):
        """None si l'équipement de la box est là, sinon ses secondes d'absence (inf : durée
        inconnue). La vérification ARP l'emporte sur ce que la box disait à sa lecture."""
        p = self.presence.get(e["mac"])
        if p and not p["rates"]:
            return None
        if e["actif"] and (not p or p["rates"] < self.RATES_ABSENT):
            return None
        if p and p["vu"] and not e["actif"] and p["rates"] < self.RATES_ABSENT:
            return None
        # la box le croit là alors qu'il ne répond pas : depuis sa dernière réponse, sinon
        # depuis la première vérification ratée
        dates = [d for d in ([p["vu"] or p["rate"]] if e["actif"] else
                             [p and p["vu"], e.get("vu")]) if d]
        return max(0, time.time() - max(dates)) if dates else float("inf")

    @staticmethod
    def _texte_absence(s):
        return "" if s is None else "?" if s == float("inf") else duree_courte(s)

    def _noter_absence(self, cle, s):
        if s is None:
            self.absent.pop(cle, None)
        else:
            self.absent[cle] = s

    def _verifier_presence(self):
        """Chaque minute, si les autres équipements sont affichés : qui est là ?"""
        self.after(60000, self._verifier_presence)
        self._relire_sans_adresse()
        self._lancer_presence()

    def _relire_sans_adresse(self):
        """Équipement présent selon la box, mais sans adresse à vérifier : seule une nouvelle
        lecture de la Livebox dit s'il est parti ou s'il a reçu une adresse."""
        if (not self.occupe and time.monotonic() - self._box_lue >= self.RELECTURE_BOX
                and any(e["actif"] and not e["ip"] and not e.get("reservee")
                        for e in self.autres.values())):
            self._lancer_noms_box()

    def _lancer_presence(self):
        if self._presence_en_cours or not self.autres:
            return
        # l'ARP ne sort pas du réseau local (Wi-Fi invité : on s'en tient à la box)
        try:
            base = ip_locale().rpartition(".")[0]
        except OSError:
            return  # PC sans réseau
        cibles = [(e["mac"], ip) for e in self.autres.values()
                  for ip in [e["ip"] or e.get("reservee") or ""]
                  if base and ip.rpartition(".")[0] == base]
        if cibles:
            self._presence_en_cours = True
            threading.Thread(target=self._verifier_adresses, args=(cibles,),
                             daemon=True).start()

    def _verifier_adresses(self, cibles):
        try:
            with ThreadPoolExecutor(16) as ex:
                vues = list(ex.map(mac_a_l_adresse, [ip for _, ip in cibles]))
            self.ui(lambda: self._presences_lues([(m, vue) for (m, _), vue in zip(cibles, vues)]))
        finally:
            self._presence_en_cours = False

    def _presences_lues(self, resultats):
        repeteurs = {e["mac"] for e in self.equip_box if e["genre"] in TYPES_REPETEUR}
        if not any(vue for _, vue in resultats):
            return  # personne ne répond : c'est le PC qui a perdu le réseau
        actifs = {e["mac"] for e in self.equip_box if e["actif"]}
        for mac, vue in resultats:
            if vue and vue != mac:
                if mac in actifs:
                    # ex. un Raspberry branché en câble et en Wi-Fi : sa carte filaire répond
                    # aussi pour l'adresse de l'autre. On s'en tient à la box, qui le voit là
                    self.presence.pop(mac, None)
                    continue
                if vue in repeteurs:
                    continue  # un répéteur a répondu à sa place : on ne sait pas
            p = self.presence.setdefault(mac, {"vu": None, "rates": 0, "rate": None})
            if vue == mac:
                p.update(vu=time.time(), rates=0)
            else:
                if not p["rates"]:
                    p["rate"] = time.time()
                p["rates"] += 1
        self._montrer_autres()

    def _absence_shelly(self, cle, joignable):
        """Colonne « Absent depuis » d'un Shelly, après chaque interrogation."""
        maintenant, s = time.time(), None
        if joignable:
            self.shelly_vus[cle] = maintenant
        else:
            vu = self.shelly_vus.get(cle) or next(
                (e.get("vu") for e in self.equip_box if e["mac"] == self._mac_de(cle)), None)
            s = maintenant - vu if vu else float("inf")
            if s < 60:
                s = None  # une seule réponse manquée n'est pas une absence
        self._noter_absence(cle, s)
        if self.liste.set(cle, "absent") != self._texte_absence(s):
            self.liste.set(cle, "absent", self._texte_absence(s))

    # ---- réseaux mémorisés et comparés --------------------------------------------
    ACTUEL = "État actuel"

    def _faire_apres_box(self):
        suites, self._apres_box = self._apres_box, []
        for suite in suites:
            suite()

    def _box_a_jour(self, suite):
        """Relit la Livebox en tâche de fond, puis appelle suite (même si elle n'a pas pu être
        lue : le journal le dit). Sans son mot de passe, suite est appelée aussitôt."""
        if not self.session.get("livebox"):
            suite()
            return
        self._apres_box.append(suite)
        self._lancer_noms_box()

    def _reseau_actuel(self):
        """Photo du réseau : les Shelly du tableau et les équipements connus de la Livebox,
        affichés ou non."""
        box, appareils = {e["mac"]: e for e in self.equip_box if e["mac"]}, {}
        for mac, e in box.items():
            absence = self._absence(e)
            appareils[mac] = {
                "nom": e["nom"] or e.get("dhcp") or "", "nom_box": e["nom"], "modele": e["type"],
                "ip": e["ip"], "reservee": e.get("reservee") or "",
                "ap": self.ap_mac.get(mac, ""), "fw": "", "present": absence is None,
                "shelly": False,
                "cols": {**self._valeurs_autre(e, absence), "dns": self._dns_de(e)}}
        for cle, p in self.prises.items():
            if p["ssid"] is not None or not self.liste.exists(cle):
                continue  # Shelly neuf, pas encore sur le réseau
            mac = self._mac_de(cle) or cle
            e = box.get(mac) or {}
            appareils[mac] = {
                "nom": self.liste.set(cle, "nom") or e.get("nom") or "",
                "nom_box": e.get("nom") or "", "modele": self.liste.set(cle, "modele"),
                "ip": p["ip"], "reservee": e.get("reservee") or "",
                "ap": self.liste.set(cle, "ap"), "fw": self.fw.get(cle, ""),
                "present": cle not in self.absent, "shelly": True,
                "cols": {c: str(self.liste.set(cle, c)).strip() for c in self.titres}}
        return {"date": time.strftime("%Y-%m-%d %H:%M"), "nom": "", "box": bool(box),
                "appareils": appareils}

    def _reseaux(self):
        """Réseaux mémorisés, ou None (dit à l'écran) si le fichier ne peut pas être lu."""
        try:
            return lire_reseaux()
        except (OSError, ValueError) as e:
            messagebox.showwarning("Réseau", f"{os.path.basename(FICHIER_RESEAUX)} ne peut pas "
                                   f"être lu ({e}).\n\nRien n'y est écrit, pour ne pas perdre "
                                   "les réseaux mémorisés.", parent=self)
            return None

    def memoriser_reseau(self):
        if self._reseaux() is None:
            return
        if not self.session.get("livebox"):
            self._secret_session(
                "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour mémoriser "
                "aussi ses équipements\n(Annuler : seulement les Shelly) :",
                boutons=("OK", "Seulement les Shelly"))
        nom = demander_secret(self, "Mémoriser le réseau", "Un nom pour s'y retrouver "
                              "(facultatif),\npar exemple « avant la nouvelle box » :",
                              boutons=("Mémoriser", "Annuler"), masque="")
        if nom is not None:
            self._box_a_jour(lambda: self._ecrire_reseau(nom.strip()))

    def _ecrire_reseau(self, nom):
        tout, photo = self._reseaux(), self._reseau_actuel()
        if tout is None:
            return
        if not photo["appareils"]:
            messagebox.showinfo("Réseau", "Aucun appareil à mémoriser : lance d'abord « Scan du "
                                          "réseau ».", parent=self)
            return
        photo["nom"] = nom
        try:
            ecrire_reseaux(tout + [photo])
        except OSError as e:
            messagebox.showwarning("Réseau", f"Réseau non mémorisé : {e}", parent=self)
            return
        self.log(f"✓ réseau mémorisé : {self._titre_reseau(photo)}")

    @staticmethod
    def _titre_reseau(r):
        a, m, j = r["date"][:10].split("-")
        return (f"{j}/{m}/{a} {r['date'][11:]}" + (f" — {r['nom']}" if r.get("nom") else "")
                + f" ({len(r['appareils'])} appareils" + ("" if r.get("box") else ", Shelly seuls")
                + ")")

    def comparer_reseau(self):
        tout = self._reseaux()
        if tout is None:
            return
        if not tout:
            messagebox.showinfo("Réseau", "Aucun réseau mémorisé : clique d'abord sur « Mémoriser "
                                          "le réseau… ». La comparaison montrera ensuite ce qui a "
                                          "changé.", parent=self)
            return
        self._fenetre_comparer(tout)

    @staticmethod
    def _colonnes_comparees(mac, x, y):
        """Textes des colonnes de la liste principale pour une ligne de la comparaison : état le
        plus récent, ou l'ancien s'il n'y en a plus. x, y : états avant et après, ou None."""
        d = y or x
        cols = dict(d.get("cols") or {
            "modele": d["modele"] + (" (MAC privée)" if not d["shelly"] and mac_privee(mac)
                                     else ""),
            "ap": d["ap"], "fw": d["fw"], "fabricant": fabricant(mac)})
        cols["nom"] = d["nom"]
        if x and y and x["shelly"] and not y["shelly"]:
            # un Shelly éteint n'est plus connu que par la box : ce qui ne dépend pas de son
            # état vient de l'ancien
            vieux = x.get("cols") or {}
            cols.update(nom=x["nom"], modele=x["modele"], fw=x["fw"],
                        piece=vieux.get("piece", ""))
        cols["nom"] = cols["nom"] or "sans nom"
        cols["ip"] = adresse_affichee(d, d["present"])
        cols["mac"] = mac_lisible(mac) if len(mac) == 12 else mac
        return cols

    def _fenetre_comparer(self, tout):
        f = tk.Toplevel(self)
        f.title("Comparer le réseau")
        f.geometry(f"{min(1500, self.winfo_screenwidth() - 60)}x600")
        cadre = ttk.Frame(f, padding=10)
        cadre.pack(fill="both", expand=True)
        haut = ttk.Frame(cadre)
        haut.pack(fill="x")
        choix, etat = {}, {"tout": tout, "actuel": self._reseau_actuel()}
        for k, texte in (("avant", "Avant :"), ("apres", "Après :")):
            ttk.Label(haut, text=texte).pack(side="left", padx=(0, 4))
            c = choix[k] = ttk.Combobox(haut, state="readonly", width=48)
            c.pack(side="left", padx=(0, 12))
        bas = ttk.Frame(cadre)
        bas.pack(side="bottom", fill="x", pady=(8, 0))
        v_tous = tk.BooleanVar(master=f, value=False)
        resume = ttk.Label(cadre, wraplength=1020, justify="left")
        resume.pack(anchor="w", pady=8)
        zone = ttk.Frame(cadre)
        zone.pack(fill="both", expand=True)
        # le nom (figé), ce qui a changé, puis les colonnes de la liste principale : celles qui
        # y sont affichées, dans le même ordre et avec les mêmes largeurs
        cols = [("nom", self.titres["nom"], self.liste.column("nom", "width")),
                ("quoi", "Changement", 125), ("detail", "Détail", 330)]
        cols += [(c, self.titres[c], self.liste.column(c, "width")) for c in self.liste.ordre()]
        arbre = TableauFige(zone, [c for c, _, _ in cols], [n for _, _, n in cols])
        for c, titre, _ in cols:
            arbre.heading(c, text=titre, anchor="w")
        for quoi, couleur in (("Nouveau", "#d9f2d9"), ("Plus dans la liste", "#f8d0d0"),
                              ("Devenu absent", "#fde3cf"), ("Revenu", "#dcebfa"),
                              ("Modifié", "#fff5cc")):
            arbre.tag_configure(quoi, background=couleur)

        def choisi(k):
            """Réseau choisi. Les listes montrent le plus récent d'abord."""
            i = choix[k].current() - (k == "apres")
            return etat["actuel"] if i < 0 else etat["tout"][-1 - i]

        def montrer(*_):
            avant, apres = choisi("avant"), choisi("apres")
            inverse = avant["date"] > apres["date"]
            if inverse:  # toujours du plus ancien au plus récent
                avant, apres = apres, avant
            lignes = comparer_reseaux(avant, apres)
            arbre.delete(*arbre.get_children())
            nombres, incomplet = {}, False
            for quoi, mac, x, y, detail in lignes:
                nombres[quoi] = nombres.get(quoi, 0) + 1
                if quoi == "Inchangé" and not v_tous.get():
                    continue
                incomplet = incomplet or not (y or x).get("cols")
                valeurs = dict(self._colonnes_comparees(mac, x, y), quoi=quoi, detail=detail)
                arbre.insert("", "end", tags=(quoi,),
                             values=[valeurs.get(c, "") for c, _, _ in cols])
            textes = [", ".join(f"{q} : {nombres[q]}" for q in CHANGEMENTS_RESEAU if q in nombres)
                      or "Rien à comparer."]
            if inverse:
                textes.append("Les deux dates étaient à l'envers : la comparaison va de la plus "
                              "ancienne à la plus récente.")
            if not (avant.get("box") and apres.get("box")):
                textes.append("L'un des deux ne contient pas les équipements de la Livebox : seuls "
                              "les Shelly sont comparés.")
            if incomplet:
                textes.append("Colonnes vides : certains réseaux ont été mémorisés avant que le "
                              "programme garde toutes les colonnes.")
            resume.configure(text="\n".join(textes))

        def remplir():
            titres = [self._titre_reseau(r) for r in reversed(etat["tout"])]
            choix["avant"].configure(values=titres)
            choix["apres"].configure(values=[
                f"{self.ACTUEL} ({len(etat['actuel']['appareils'])} appareils)"] + titres)
            choix["avant"].current(0)
            choix["apres"].current(0)
            montrer()

        def relu():
            if f.winfo_exists():
                etat["actuel"] = self._reseau_actuel()
                i = choix["apres"].current()
                valeurs = list(choix["apres"]["values"])
                valeurs[0] = f"{self.ACTUEL} ({len(etat['actuel']['appareils'])} appareils)"
                choix["apres"].configure(values=valeurs)
                choix["apres"].current(i)
                montrer()

        def copier():
            lignes = ["\t".join(t for _, t, _ in cols)]
            lignes += ["\t".join(map(str, arbre.item(i, "values"))) for i in arbre.get_children()]
            self.clipboard_clear()
            self.clipboard_append("\n".join(lignes))

        def supprimer():
            r = choisi("avant")
            if not messagebox.askyesno("Réseau", "Supprimer ce réseau mémorisé ?\n\n"
                                       + self._titre_reseau(r), default="no", parent=f):
                return
            actuels = self._reseaux()  # relu : un autre a pu être mémorisé entre-temps
            if actuels is None:
                return
            reste = list(actuels)
            if r in reste:
                reste.remove(r)
            try:
                ecrire_reseaux(reste)
            except OSError as e:
                messagebox.showwarning("Réseau", f"Non supprimé : {e}", parent=f)
                return
            etat["tout"] = reste
            if reste:
                remplir()
            else:
                f.destroy()

        for c in choix.values():
            c.bind("<<ComboboxSelected>>", montrer)
        ttk.Checkbutton(bas, text="Montrer aussi les appareils inchangés", variable=v_tous,
                        command=montrer).pack(side="left")
        ttk.Button(bas, text="Fermer", command=f.destroy).pack(side="right")
        ttk.Button(bas, text="Copier le tableau", command=copier).pack(side="right", padx=4)
        ttk.Button(bas, text="Supprimer le réseau « Avant »…", command=supprimer).pack(side="right")
        ttk.Button(bas, text="Relire l'état actuel",
                   command=lambda: self._box_a_jour(relu)).pack(side="right", padx=4)
        remplir()
        self._box_a_jour(relu)
        return f, arbre, choix, resume

    def _maj_actions(self):
        """Grise ce qui ne concerne que les Shelly quand un autre équipement est sélectionné,
        et montre le formulaire qui convient."""
        self._maj_panneau()
        autres = self._autres_choisis()
        un_seul = bool(autres) and len(self.liste.selection()) == 1
        for entrees, actif in ((self.entrees_shelly, not autres),
                               (self.entrees_coller, not autres or un_seul)):
            for menu, i in entrees:
                menu.entryconfigure(i, state="normal" if actif else "disabled")
        if not self.occupe:
            for b in self.boutons_shelly:
                b.state(["disabled" if autres else "!disabled"])
        self._maj_envoi()

    # ---- tri de la liste ---------------------------------------------------
    def _cle_tri(self, iid, col):
        v = self.liste.set(iid, col)
        if col == "ip":
            return tuple(int(x) if x.isdigit() else 0 for x in v.split(" ")[0].split("."))
        if col == "absent":
            return self.absent.get(iid, -1)
        if col == "allume":
            return self.allume.get(iid) if self.allume.get(iid) is not None else -1
        if col in ("seuil", "signal"):
            return int(v.split()[0]) if v[:1] == "-" else -999
        if col == "fw":
            v = self.fw.get(iid, "")
            return tuple(int(x) if x.isdigit() else 0 for x in re.split(r"[.-]", v)[:3])
        return v.strip().casefold()

    # ---- filtre de la liste ----------------------------------------------------
    def _correspond(self, cle):
        texte = self.v_filtre.get().strip().casefold()
        if not texte:
            return True
        ip = (self.prises.get(cle) or {}).get("ip", "")
        return any(texte in (x or "").casefold() for x in (
            self.liste.set(cle, "nom"), self.liste.set(cle, "modele"), self.liste.set(cle, "piece"),
            self.liste.set(cle, "ap"), self.liste.set(cle, "fabricant"), self.liste.set(cle, "dns"),
            self.liste.set(cle, "mac"), self.liste.set(cle, "mac").replace(":", ""),
            self.noms_box.get(ip)))

    def _filtrer(self, cles=None):
        """Masque (détache) les lignes qui ne correspondent pas au filtre, remet les autres."""
        for cle in (cles if cles is not None else [*self.prises, *self.autres]):
            if not self.liste.exists(cle):
                self.caches.discard(cle)
                continue
            if self._correspond(cle):
                if cle in self.caches:
                    self.caches.discard(cle)
                    self.liste.move(cle, "", "end")
            elif cle not in self.caches:
                self.caches.add(cle)
                self.liste.selection_remove(cle)
                self.liste.detach(cle)
        if cles is None:
            if self.tri is None:  # pas de tri choisi : ordre d'arrivée des appareils
                for n, cle in enumerate(c for c in [*self.prises, *self.autres] if c not in self.caches
                                        and self.liste.exists(c)):
                    self.liste.move(cle, "", n)
            self._trier(None)
        n = len(self.liste.get_children())
        self.texte_filtre.configure(
            text=f"{n} / {n + len(self.caches)}" if self.v_filtre.get().strip() else "")

    def _trier(self, col=None, inverser=True):
        """Clic sur un titre : trie par cette colonne ; un 2e clic inverse l'ordre."""
        if col is not None:
            if col == "absent":  # les plus anciens absents d'abord
                desc = not (inverser and self.tri == (col, True))
            else:
                desc = inverser and self.tri is not None and self.tri == (col, False)
            self.tri = (col, desc)
        if self.tri is None:
            return
        col, desc = self.tri
        lignes = sorted(self.liste.get_children(), key=lambda i: self._cle_tri(i, col),
                        reverse=desc)
        for n, iid in enumerate(lignes):
            self.liste.move(iid, "", n)
        for c, texte in self.titres.items():
            self.liste.heading(c, text=texte + ((" ▼" if desc else " ▲") if c == col else ""))

    # ---- état des sorties, relu toutes les 5 s ----------------------------
    def _rafraichir_sorties(self):
        if not self._sondage_en_cours:
            r = {"ancien_mdp": self.v["ancien_mdp"].get(), "mdp": self.v["mdp"].get()}
            cibles = [(c, dict(p), self._mdp_de(p, r)) for c, p in self.prises.items()
                      if p["ssid"] is None]
            if cibles:
                self._sondage_en_cours = True
                # repli sur le commun seulement si c'est le mot de passe propre qui est essayé
                propres = {c: m for c, m in self.mdp_propres.items()} if not r["ancien_mdp"] \
                    else {}
                threading.Thread(target=self._sonder, args=(cibles, r["mdp"], propres),
                                 daemon=True).start()
        self.after(5000, self._rafraichir_sorties)

    def _sonder(self, cibles, commun="", propres=None):
        propres = propres or {}

        def une(cible):
            cle, p, mdp = cible
            canaux, maj, nom, allume, acces = None, None, None, None, None
            try:
                try:
                    canaux, maj, allume, signal, bssid = etat_appareil(
                        p, mdp, avec_signal=True)
                except ErreurShelly as e:
                    # mot de passe propre refusé : l'appareil a peut-être reçu le commun
                    # ailleurs (page web, remise à zéro) ; simple lecture avec le commun
                    if not ("mot de passe" in str(e).lower() and commun
                            and propres.get(cle) == mdp and mdp != commun):
                        raise
                    canaux, maj, allume, signal, bssid = etat_appareil(
                        p, commun, avec_signal=True)
                    mdp = commun
                    self.ui(lambda: self._passer_au_commun(cle))
                texte = texte_sorties(canaux)
                self.ui(lambda: self.liste.exists(cle) and self.liste.set(
                    cle, "signal", f"{signal} dBm" if signal is not None else ""))
                if bssid and bssid != self.bssid.get(cle):
                    self.bssid[cle] = bssid
                    self.ui(lambda: self._afficher_ap([cle]))
                if p.get("gen") == 1 and cle not in self.noms_gen1:
                    se = Shelly1(p["ip"], mdp).get("/settings", 3)
                    nom = se.get("name") or (se.get("device") or {}).get("hostname", "")
                    self.noms_gen1[cle] = nom
                # seuil Wi-Fi : relu toutes les minutes (il ne change qu'après un réglage)
                quand, _ = self.seuils.get(cle, (0, None))
                if time.time() - quand > 60:
                    try:
                        s_ = seuil_roaming(p, mdp)
                        self.seuils[cle] = (time.time(), s_)
                        self.ui(lambda: self.liste.exists(cle) and self.liste.set(
                            cle, "seuil", f"{s_} dBm" if s_ is not None else DESACTIVE))
                    except Exception:
                        pass
                acces = "commun" if mdp == commun else "propre"
            except ErreurShelly as e:
                texte = "mot de passe ?" if "mot de passe" in str(e).lower() else "?"
                acces = "refusé" if texte == "mot de passe ?" else None
            except Exception:
                texte = "injoignable"
            return cle, texte, canaux, maj, nom, allume, acces

        try:
            with ThreadPoolExecutor(8) as ex:
                res = list(ex.map(une, cibles))
            self.ui(lambda: [self._maj_sortie(*x) for x in res])
        finally:
            self._sondage_en_cours = False

    def _poser(self, fonction):
        """Depuis une tâche de fond : exécute fonction dans la fenêtre et attend son résultat."""
        fini, rep = threading.Event(), {}

        def poser():
            try:
                rep["val"] = fonction()
            finally:
                fini.set()

        self.ui(poser)
        fini.wait()
        return rep.get("val")

    def demander(self, titre, texte, icone="question"):
        """Depuis une tâche de fond : question Oui / Non posée dans la fenêtre, réponse
        attendue (Non par défaut)."""
        return bool(self._poser(lambda: messagebox.askyesno(titre, texte, default="no",
                                                            icon=icone, parent=self)))

    def demander_nom(self, titre, texte, initial, boutons):
        """Depuis une tâche de fond : fait saisir un nom ; None si on renonce."""
        val = self._poser(lambda: demander_secret(self, titre, texte, initial, boutons, ""))
        return (val or "").strip() or None

    def prevenir(self, titre, texte):
        """Depuis une tâche de fond : avertissement dans la fenêtre, sans attendre."""
        self.ui(lambda: messagebox.showwarning(titre, texte, parent=self))

    # ---- nom d'un équipement dans la Livebox : elle n'en accepte pas deux pareils et
    # change d'elle-même un nom déjà pris
    def _nom_libre(self, equip, moi, nom):
        """nom s'il n'est pas déjà pris dans la box, sinon celui choisi à la place ; None si
        on renonce à changer le nom."""
        while nom and nom != moi["nom"]:
            autre = next((x for x in equip if x["cle"] != moi["cle"]
                          and x["nom"].casefold() == nom.casefold()), None)
            if autre is None:
                return nom
            self.log(f"  ! nom « {nom} » déjà pris dans la Livebox")
            nom = self.demander_nom(
                "Nom déjà pris dans la Livebox",
                f"« {nom} » est déjà le nom d'un autre équipement de la Livebox :\n"
                f"{autre['ip'] or 'sans adresse IP'}, MAC {autre['cle']}"
                + ("" if autre["actif"] else ", absent en ce moment") + ".\n\n"
                "Elle n'accepte pas deux noms pareils : elle y ajouterait un numéro.\n\n"
                f"Autre nom pour {moi['nom'] or moi['ip'] or moi['cle']} :",
                nom, ("Prendre ce nom", "Annuler : ne pas changer le nom"))
        return None

    def _renommer_box(self, box, cle, nom):
        """Renomme un équipement dans la Livebox. Nom déjà pris, ou changé par la box : fait
        choisir un autre nom ou renoncer (l'ancien est alors remis). Rend le nom qu'il porte
        ensuite, vérifié par relecture, ou None si rien n'a changé. ErreurShelly si refusé."""
        def relire():
            equip = box.equipements()
            return equip, next((x for x in equip if x["cle"] == cle), None)

        equip, moi = relire()
        if moi is None:
            raise ErreurShelly("la Livebox ne connaît plus cet équipement")
        ancien, nom = moi["nom"], self._nom_libre(equip, moi, nom)
        while nom:
            avant = moi["nom"]
            box.renommer(cle, nom)
            equip, moi = relire()
            if moi and moi["nom"] == avant:  # pas encore pris en compte ?
                time.sleep(1)
                equip, moi = relire()
            if moi is None or moi["nom"] == avant:
                raise ErreurShelly(f"la Livebox n'a pas pris le nom « {nom} »"
                                   + (f" : il s'appelle toujours « {avant} »" if avant else ""))
            mis = moi["nom"]
            if mis == nom:
                return nom
            self.log(f"  ! la Livebox a enregistré « {mis} » au lieu de « {nom} »")
            choix = self.demander_nom(
                "Nom changé par la Livebox",
                f"La Livebox a enregistré « {mis} » au lieu de « {nom} »\n"
                "(nom déjà pris, ou qu'elle n'accepte pas).\n\n"
                f"Garde « {mis} », ou tape un autre nom :", mis,
                ("Prendre ce nom", f"Annuler : remettre « {ancien} »" if ancien else "Annuler"))
            if choix == mis or (choix is None and not ancien):
                return mis
            nom = self._nom_libre(equip, moi, choix)
            if nom is None:
                if not ancien:
                    return mis
                box.renommer(cle, ancien)
                moi = relire()[1]
                if not moi or moi["nom"] != ancien:
                    raise ErreurShelly(f"ancien nom « {ancien} » non remis : il s'appelle "
                                       f"« {moi['nom'] if moi else '?'} »")
                return None
        return None

    def _risque_coupure(self, p, mdp):
        """Ce qu'un redémarrage couperait : sorties allumées, volets en mouvement ; ""
        si rien."""
        try:
            canaux, _, _ = etat_appareil(p, mdp)
        except Exception:
            return ""
        if p.get("gen") == 1:
            se = Shelly1(p["ip"], mdp).get("/settings")
            retour = {i: x.get("default_state") for i, x in enumerate(se.get("relays") or [])}
        else:
            dev = Shelly(p["ip"], mdp)
            retour = {c["id"]: dev.rpc("Switch.GetConfig", {"id": c["id"]}).get("initial_state")
                      for c in canaux if c["type"] == "switch"}
        lignes = []
        for c in canaux:
            nom = ("volet" if c["type"] == "cover" else "sortie") + f" {c['id'] + 1}"
            if c["type"] == "cover" and c.get("mouv"):
                lignes.append(f"{nom} en mouvement : il s'arrêtera")
            elif c["type"] == "switch" and c.get("on"):
                garde = retour.get(c["id"]) in ("last", "on", "restore_last")
                lignes.append(f"{nom} ALLUMÉE ({c.get('w') or 0:.0f} W) : coupée quelques "
                              "secondes" + ("" if garde else ", puis elle RESTERA ÉTEINTE "
                                            "(réglage « retour du courant »)"))
        return "\n".join(lignes)

    def _redemarrage_accepte(self, p, mdp, pourquoi):
        """Rend True si l'appareil peut redémarrer : rien d'allumé, ou accord donné."""
        risque = self._risque_coupure(p, mdp)
        if not risque:
            return True
        nom = self.liste.set(p["cle"], "nom") if self.liste.exists(p["cle"]) else p["ip"]
        return self.demander("Shelly", f"{nom} va redémarrer ({pourquoi}).\n\n{risque}\n\n"
                                       "Redémarrer quand même ?")

    def _passer_au_commun(self, cle):
        if cle not in self.mdp_propres:
            return
        nom = self.liste.set(cle, "nom") if self.liste.exists(cle) else cle
        self.mdp_propres.pop(cle, None)
        coffre_effacer("mdp/" + cle[3:])
        self.log(f"✓ {nom} : son mot de passe propre est refusé mais il accepte le mot de "
                 "passe commun ; le programme utilise désormais le commun pour lui.")

    def _sonder_un(self, cle, p, mdp):
        try:
            canaux, maj, allume = etat_appareil(p, mdp)
            self.ui(lambda: self._maj_sortie(
                cle, texte_sorties(canaux), canaux, maj, allume=allume,
                acces="commun" if mdp == self.v["mdp"].get() else "propre"))
        except Exception:
            pass

    def _etat_mdp(self, cle, p, acces=None):
        """Colonne « Mot de passe » : « commun », « propre », « refusé », « aucun », ou « ? »
        tant qu'aucun n'a été essayé. acces : résultat d'un essai, sinon celui d'avant."""
        if acces != "refusé" and not p.get("auth"):
            return "aucun"
        avant = self.liste.set(cle, "etat") if self.liste.exists(cle) else ""
        return acces or (avant if avant in ("commun", "propre", "refusé") else "?")

    def _maj_sortie(self, cle, texte, canaux, maj=None, nom=None, allume=None, acces=None):
        if not self.liste.exists(cle):
            return
        if acces:
            self.liste.set(cle, "etat", self._etat_mdp(cle, self.prises.get(cle) or {}, acces))
        self.liste.set(cle, "sortie", texte)
        self._absence_shelly(cle, texte != "injoignable")
        self.allume[cle] = allume
        self.liste.set(cle, "allume", duree_courte(allume))
        self.canaux[cle] = canaux
        self.maj_dispo[cle] = maj
        if nom and self.liste.set(cle, "nom") != nom:  # nom tout juste relu sur l'appareil
            self.liste.set(cle, "nom", nom)
            self._filtrer([cle])
        self._afficher_fw(cle)
        self._maj_voyant()

    def _afficher_fw(self, cle):
        """Firmware en rouge, avec ▲, quand une version plus récente existe ; suivi de ✓, ✗ ou ?
        après une mise à jour. Pendant celle-ci : la version en cours d'installation.
        Ligne en gris si l'appareil est absent."""
        if not self.liste.exists(cle):
            return
        fw, suivi = self.fw.get(cle, ""), self.suivi_fw.get(cle, "")
        if suivi.startswith("→"):
            self.liste.set(cle, "fw", suivi)
            self.liste.item(cle, tags=())
            return
        fw = f"{fw} {suivi}".strip()
        maj = self.maj_dispo.get(cle)
        self.liste.set(cle, "fw", f"▲ {fw}" if maj else fw)
        self.liste.item(cle, tags=("absent",) if cle in self.absent else ("maj",) if maj else ())

    def _maj_bouton_firmware(self):
        if self.occupe:
            return
        dispo = [] if self._autres_choisis() else [
            self.maj_dispo.get(c) for c in self.liste.selection() if self.maj_dispo.get(c) and c not in self.en_maj]
        m, n = self.menu_maj
        m.entryconfigure(n, state="normal" if dispo else "disabled",
                         label="Mettre à jour le firmware"
                         + (f" ({dispo[0]})" if len(set(dispo)) == 1 else ""))

    def _canal(self, cle=None):
        """Sortie choisie dans la liste déroulante, pour l'appareil sélectionné."""
        sel = self.liste.selection()
        cle = cle or (sel[0] if sel else None)
        canaux = self.canaux.get(cle) or []
        i = self.choix_canal.current()
        return canaux[i] if 0 <= i < len(canaux) else (canaux[0] if canaux else None)

    def _maj_voyant(self):
        """Selon l'appareil et la sortie choisis : liste des sorties, boutons et voyant."""
        self._maj_bouton_firmware()
        self._maj_actions()
        sel = self.liste.selection()
        if sel and sel[0] != self.sortie_de:
            self.sortie_de = sel[0]
            garder = [self.lignes[k].get() for k in ("bouton", "auto_off")]  # cochés exprès
            if ((self.v["bouton"].get() != INCHANGE and not garder[0])
                    or (self.v["auto_off"].get().strip() and not garder[1])):
                self._sans_suivi(lambda: (garder[0] or self.v["bouton"].set(INCHANGE),
                                          garder[1] or self.v["auto_off"].set("")))
                self.log("· « Bouton » et « Arrêt automatique » remis à « ne pas changer » "
                         "(autre appareil sélectionné)")
        canaux = (self.canaux.get(sel[0]) if sel else None) or []
        noms = [("Volet" if c["type"] == "cover" else "Sortie") + f" {c['id'] + 1}"
                for c in canaux]
        if list(self.choix_canal["values"]) != noms:
            self.choix_canal["values"] = noms
            if noms:
                self.choix_canal.current(0)
            else:
                self.choix_canal.set("")
        canal = self._canal()
        volet = bool(canal) and canal["type"] == "cover"
        self.bt_haut.configure(text="Ouvrir" if volet else "Allumer")
        self.bt_bas.configure(text="Fermer" if volet else "Éteindre")
        if not self.occupe:
            self.bt_stop.state(["!disabled"] if volet else ["disabled"])
        self.choix_canal.state(["!disabled"] if len(noms) > 1 else ["disabled"])
        if canal is None:
            texte, fond = "—", "gray"
        elif canal["type"] == "switch":
            texte, fond = ("ON", "#2e9e44") if canal["on"] else ("OFF", "#c0392b")
        elif canal["mouv"]:
            texte, fond = ("▲" if canal["mouv"] == "monte" else "▼"), "#e67e22"
        elif canal["pos"] is None:
            texte, fond = "ARRÊT", "#7f8c8d"
        elif canal["pos"] >= 100:
            texte, fond = "OUVERT", "#2e9e44"
        elif canal["pos"] <= 0:
            texte, fond = "FERMÉ", "#c0392b"
        else:
            texte, fond = f"{canal['pos']} %", "#2471a3"
        self.voyant.configure(text=texte, bg=fond)

    def _double_clic(self, evenement):
        """Double clic sur une prise = « Relire (remplace le formulaire) » ; sur un autre
        équipement de la box = aller au champ de son nom."""
        ligne = self.liste.identify_row(evenement.y)
        if ligne and not self.occupe:
            self.liste.selection_set(ligne)
            if ligne in self.autres:
                self._maj_panneau()
                self.champs_box["nom"].focus_set()
                self.champs_box["nom"].select_range(0, "end")
            else:
                self.lire()

    def _mdp_de(self, p, r):
        """Mot de passe à essayer pour cet appareil : l'« Ancien mot de passe » s'il est
        rempli, sinon son mot de passe propre, sinon le mot de passe commun."""
        return r["ancien_mdp"] or self.mdp_propres.get(p.get("cle")) or r["mdp"]

    def _oublier_mdp_propre(self, cle):
        """L'appareil a reçu le mot de passe commun : son mot de passe propre ne sert plus."""
        if self.mdp_propres.pop(cle, None) is not None:
            coffre_effacer("mdp/" + cle[3:])
            self.log("  ✓ mot de passe propre oublié : l'appareil utilise le mot de passe commun")

    def changer_mdp_commun(self):
        cibles = [(c, dict(p)) for c, p in self.prises.items()
                  if p["ssid"] is None and p.get("auth") and c not in self.mdp_propres
                  and c not in self.en_maj]
        if not cibles:
            messagebox.showinfo("Shelly", "Aucun appareil protégé par le mot de passe commun "
                                          "dans la liste : lance d'abord « Scan du réseau ».")
            return
        actuel = demander_secret(self, "Shelly",
                                 "Mot de passe commun ACTUEL\n(vide = celui du formulaire) :")
        if actuel is None:
            return
        actuel = actuel.strip() or self.v["mdp"].get().strip()
        nouveau = (demander_secret(self, "Shelly", "NOUVEAU mot de passe commun :")
                   or "").strip()
        if not nouveau:
            return
        if (demander_secret(self, "Shelly", "Retape le nouveau mot de passe commun :")
                or "").strip() != nouveau:
            messagebox.showwarning("Shelly", "Les deux saisies sont différentes : rien n'a été "
                                             "changé.")
            return
        noms = sorted((self.liste.set(c, "nom") or p["ip"] for c, p in cibles), key=str.casefold)
        exclus = [self.liste.set(c, "nom") or p["ip"] for c, p in self.prises.items()
                  if p["ssid"] is None and (not p.get("auth") or c in self.mdp_propres)]
        if not messagebox.askyesno(
                "Shelly", f"Changer le mot de passe de {len(cibles)} appareil(s) ?\n\n"
                          + ", ".join(noms)
                          + (f"\n\nNon concernés (mot de passe propre, ou sans mot de passe) : "
                             + ", ".join(exclus) if exclus else "")):
            return
        self._tache(self._ecrire_mdp_commun, cibles, actuel, nouveau, self.v["memo_mdp"].get())

    def _ecrire_mdp_commun(self, cibles, actuel, nouveau, memo):
        self.log(f"Changement du mot de passe commun sur {len(cibles)} appareil(s)…")
        ok, refus, echecs = 0, [], []
        for cle, p in cibles:
            nom = self.liste.set(cle, "nom") or p["ip"]
            try:
                if p.get("gen") == 1:
                    Shelly1(p["ip"], actuel).get("/settings", 5)  # l'actuel est-il accepté ?
                else:
                    dev = Shelly(p["ip"], actuel)
                    ident = dev.rpc("Shelly.GetDeviceInfo")["id"]
                    dev.rpc("Sys.GetConfig")
            except ErreurShelly as e:
                if "mot de passe" in str(e).lower():
                    refus.append(nom)
                    self.log(f"  ✗ {nom} : mot de passe actuel refusé, rien changé")
                else:
                    echecs.append(nom)
                    self.log(f"  ✗ {nom} : {e}")
                continue
            except Exception:
                echecs.append(nom)
                self.log(f"  ✗ {nom} : ne répond pas, rien changé")
                continue
            try:
                if p.get("gen") == 1:
                    definir_mdp_gen1(Shelly1(p["ip"], actuel), nouveau)
                    Shelly1(p["ip"], nouveau).get("/settings", 5)
                else:
                    dev.definir_mot_de_passe(nouveau, ident)
                    Shelly(p["ip"], nouveau).rpc("Sys.GetConfig")
                ok += 1
                self.log(f"  ✓ {nom}")
            except Exception as e:
                # il a sans doute gardé l'actuel : on le retient comme son mot de passe propre
                self.mdp_propres[cle] = actuel
                self.non_retenus.discard(cle)
                if memo:
                    coffre_ecrire("mdp/" + cle[3:], actuel)
                echecs.append(nom)
                self.log(f"  ✗ {nom} : échec ({e}) ; l'ancien mot de passe est retenu comme son "
                         "mot de passe propre")
        self.log(f"Terminé : {ok} changé(s), {len(refus)} refus du mot de passe actuel, "
                 f"{len(echecs)} échec(s).")
        if refus:
            self.log("  Pour ceux qui ont refusé : clic droit › « Il a déjà un mot de passe "
                     "différent du commun : le saisir… », ou « Changer le mot de passe… ».")
        if ok:
            def formulaire():
                self._sans_suivi(lambda: (self.v["mdp"].set(nouveau),
                                          self.v["ancien_mdp"].set("")))
                self._sauver_reglages()
            self.ui(formulaire)
            self.log("  Le formulaire contient maintenant le nouveau mot de passe commun"
                     + (" (mémorisé dans Windows)." if memo else "."))

    # ---- sauvegardes des configurations ------------------------------------
    def _sauvegarder(self, p, mdp, cfg=None, silencieux=False):
        """Sauvegarde la configuration de cet appareil (sans mots de passe) ; rend True si
        c'est fait."""
        cle = p["cle"]
        mac = mac_de(cle) or mac_de(p.get("id") or "")
        if not mac:
            return False
        try:
            s = {"date": time.strftime("%Y-%m-%d %H:%M"), "ip": p["ip"],
                 "modele": self.liste.set(cle, "modele") if self.liste.exists(cle) else ""}
            if p.get("gen") == 1:
                dev = Shelly1(p["ip"], mdp)
                s["gen"] = 1
                s["formulaire"] = cfg or lire_config_gen1(dev)
                s.update(sauvegarde_complete_gen1(dev))
            else:
                dev = Shelly(p["ip"], mdp)
                info = dev.rpc("Shelly.GetDeviceInfo")
                s["gen"] = info.get("gen", 2)
                s["app"] = info.get("app", "")
                s["formulaire"] = cfg or lire_config(dev)
                s.update(sauvegarde_complete_gen2(dev))
            s["nom"] = s["formulaire"].get("nom") or ""
            ecrire_sauvegarde(mac, s)
            self.log(f"  ✓ configuration sauvegardée ({s['nom'] or p['ip']})")
            return True
        except Exception as e:
            if not silencieux:
                self.log(f"  ! sauvegarde de {p['ip']} impossible : {e}")
            return False

    def _sauvegarder_plus_tard(self, ip, mots_de_passe):
        """Après « Envoyer vers » : attend que l'appareil réponde de nouveau (redémarrage,
        mise à jour), puis sauvegarde sa configuration. En arrière-plan, sans bloquer."""
        def travail():
            fin = time.time() + 300
            time.sleep(10)
            while time.time() < fin:
                d = attendre_prise(ip, 30)
                if d:
                    try:
                        cle, *_, infos = decrire(ip, d)
                    except Exception:
                        break
                    p = {"ip": ip, "cle": cle, "ssid": None, **infos}
                    for mdp in dict.fromkeys(m for m in mots_de_passe if m is not None):
                        if self._sauvegarder(p, mdp, silencieux=True):
                            return
                time.sleep(15)
            self.log(f"! {ip} : sauvegarde après configuration impossible ; fais « Lire sa "
                     "configuration » quand l'appareil répond")

        threading.Thread(target=travail, daemon=True).start()

    def sauvegarder_tous(self):
        cibles = [(c, dict(p)) for c, p in self.prises.items()
                  if p["ssid"] is None and c not in self.en_maj]
        if not cibles:
            messagebox.showinfo("Shelly", "Aucun appareil installé dans la liste : lance "
                                          "d'abord « Scan du réseau ».")
            return
        r = self._formulaire()
        self._tache(self._sauvegarder_tous, [(p, self._mdp_de(p, r)) for _, p in cibles])

    def _sauvegarder_tous(self, cibles):
        self.log(f"Sauvegarde des configurations de {len(cibles)} appareil(s)…")
        for p, mdp in cibles:
            self._sauvegarder(p, mdp)
        self.log(f"Sauvegardes dans {os.path.basename(FICHIER_SAUVEGARDES)} "
                 "(sans mots de passe).")

    @shelly_seulement
    def restaurer(self):
        cle, p = self._selection()
        if not p:
            return
        tout = lire_sauvegardes()
        if not tout:
            messagebox.showinfo("Shelly", "Aucune sauvegarde : menu Appareils › « Sauvegarder la "
                                          "configuration de tous les appareils ».")
            return
        mac = mac_de(p["ssid"]) if p["ssid"] else mac_de(cle)
        f = tk.Toplevel(self)
        f.title("Restaurer une sauvegarde")
        f.transient(self)
        cadre = ttk.Frame(f, padding=10)
        cadre.pack(fill="both", expand=True)
        cible = self.liste.set(cle, "nom") or p["ssid"] or p["ip"]
        ttk.Label(cadre, text=f"Sauvegarde à appliquer à : {cible}\n(même appareil remis à "
                              "zéro, ou nouvel appareil qui le remplace)").pack(anchor="w")
        cols = ("nom", "modele", "gen", "date", "mac")
        arbre = ttk.Treeview(cadre, columns=cols, show="headings", height=14,
                             selectmode="browse")
        colonnes_deplacables(arbre, "restauration")
        for c, titre, w in zip(cols, ("Nom", "Modèle", "Gén.", "Sauvegardée le", "MAC"),
                               (190, 140, 45, 120, 120)):
            arbre.heading(c, text=titre)
            arbre.column(c, width=w)
        arbre.pack(fill="both", expand=True, pady=6)
        for m, s in sorted(tout.items(), key=lambda x: (x[1].get("nom") or "").casefold()):
            arbre.insert("", "end", iid=m, values=(s.get("nom") or "?", s.get("modele", ""),
                                                   s.get("gen", ""), s.get("date", ""), m))
        if mac in tout:
            arbre.selection_set(mac)
            arbre.see(mac)

        def valider():
            sel = arbre.selection()
            if not sel:
                return
            f.destroy()
            self._preparer_restauration(cle, p, tout[sel[0]], sel[0] == mac)

        b = ttk.Frame(cadre)
        b.pack(anchor="e")
        ttk.Button(b, text="Remplir le formulaire avec cette sauvegarde",
                   command=valider).pack(side="left", padx=4)
        ttk.Button(b, text="Annuler", command=f.destroy).pack(side="left")
        arbre.bind("<Double-1>", lambda e: valider())
        f.grab_set()

    def _preparer_restauration(self, cle, p, s, meme_appareil):
        gen_cible = p.get("gen") if p["ssid"] is None else (
            1 if p["ssid"].lower().startswith(("shelly1-", "shelly1pm-", "shellyswitch",
                                               "shellyplug-", "shellyplug-s-")) else 2)
        gen_cible = 1 if gen_cible == 1 else 2
        gen_save = 1 if s.get("gen") == 1 else 2
        self._sans_suivi(lambda: (self.v["bouton"].set(INCHANGE), self.v["auto_off"].set("")))
        cfg = {k: v for k, v in (s.get("formulaire") or {}).items() if k in self.v}
        self._remplir(cfg)
        self._origine_formulaire(f"sauvegarde de {s.get('nom') or '?'} du {s.get('date')}",
                                 cle)
        self.donneur = (cle, s.get("nom") or "?")
        self.sortie_de = cle  # bouton / arrêt automatique : ceux de la sauvegarde
        self.modele = None  # la sauvegarde remet elle-même tous les autres réglages
        self._montrer_reglages()
        self._cocher(self.lignes, False)
        self._cocher([x for x, champs in LIGNES_VALEURS.items() if champs[0] in cfg], True)
        self._oublier_neuf()
        if p["ssid"] is not None:  # remis à zéro ou neuf : mots de passe et Wi-Fi aussi
            self._cocher_neuf()
        self.restauration = None
        self.log(f"Sauvegarde de {s.get('nom') or '?'} du {s.get('date')} dans le formulaire "
                 f"(nom, MQTT et topics, retour du courant, bouton, arrêt automatique).")
        if gen_cible == gen_save and (s.get("config") or s.get("brut")):
            self.restauration = {"cle": cle, "sauvegarde": s}
            self.log("  · « Envoyer vers » restaurera aussi tout le reste de la sauvegarde ("
                     + ("LED, protections, options MQTT, fuseau horaire, sorties, volets, "
                        "actions (URL)…" if gen_save == 1 else
                        "tous les composants, scripts, actions (webhooks), KVS, plannings…")
                     + "), puis le formulaire.")
            if gen_save == 1 and s.get("brut", {}).get("rollers"):
                self.log("  · volet : le calibrage ne se restaure pas ; à relancer après")
            modele_cible = (self.prises.get(cle) or {}).get("app") or self.liste.set(cle, "modele")
            if s.get("modele") and modele_cible and s.get("modele") != modele_cible:
                self.log("  ! modèle différent : seuls les réglages acceptés par cet appareil "
                         "seront repris")
        elif gen_cible == 2 and s.get("reglages"):
            # ancienne sauvegarde (avant la sauvegarde complète)
            reglages = dict(s["reglages"], id="sauvegarde")
            self.restauration = {"cle": cle, "modele": reglages}
            self.log("  · ancienne sauvegarde : « Envoyer vers » recopiera aussi LED, "
                     "protections, options MQTT, fuseau horaire, plannings (refais une "
                     "sauvegarde pour avoir tout)")
        if gen_cible != gen_save:
            self.log(f"  ! génération différente (sauvegarde Gen{gen_save}, appareil "
                     f"Gen{gen_cible}) : les topics MQTT n'ont pas la même forme. Après "
                     "« Envoyer vers », ouvre « Équipement Jeedom… » pour adapter ses commandes "
                     "(elles sont modifiées sur place, les scénarios continuent de marcher).")
        elif not meme_appareil:
            self.log("  · autre appareil : son nom et ses topics reprennent ceux de l'ancien, "
                     "Jeedom n'a rien à changer")
        self.log("  → vérifie le formulaire, puis « Envoyer vers ».")
        self._maj_envoi()

    @shelly_seulement
    def mot_de_passe_selection(self):
        cles = [c for c in self.liste.selection() if self.prises[c]["ssid"] is None]
        if not cles:
            messagebox.showinfo("Shelly", "Sélectionne d'abord, dans la liste, un ou plusieurs "
                                          "appareils installés (Ctrl+clic, Maj+clic).")
            return
        noms = ", ".join(self.liste.set(c, "nom") or self.prises[c]["ip"] for c in cles)
        f = tk.Toplevel(self)
        f.title("Mot de passe")
        f.transient(self)
        f.attributes("-topmost", True)
        f.resizable(False, False)
        cadre = ttk.Frame(f, padding=12)
        cadre.pack(fill="both")
        ttk.Label(cadre, text=f"Appareil(s) : {noms}", wraplength=460,
                  font=("Segoe UI", 9, "bold")).grid(row=0, column=0, columnspan=3, sticky="w")
        choix = tk.StringVar(value="commun")
        options = (
            ("commun", "Leur donner le mot de passe commun (celui du formulaire)"),
            ("changer", "Leur donner un nouveau mot de passe, propre à eux"),
            ("saisir", "Indiquer au programme leur mot de passe actuel, différent du commun\n"
                       "(rien n'est changé sur l'appareil)"),
        )
        for i, (val, texte) in enumerate(options, 1):
            ttk.Radiobutton(cadre, text=texte, value=val, variable=choix).grid(
                row=i, column=0, columnspan=3, sticky="w", pady=2)
        va, v1, v2, voir = tk.StringVar(), tk.StringVar(), tk.StringVar(), tk.BooleanVar()
        la = ttk.Label(cadre, text="")
        ea = ttk.Entry(cadre, textvariable=va, show="•", width=32)
        aide = ttk.Label(cadre, text="vide = celui que le programme connaît déjà",
                         foreground="gray")
        l1 = ttk.Label(cadre, text="Nouveau mot de passe")
        e1 = ttk.Entry(cadre, textvariable=v1, show="•", width=32)
        l2 = ttk.Label(cadre, text="Retape-le")
        e2 = ttk.Entry(cadre, textvariable=v2, show="•", width=32)
        la.grid(row=6, column=0, sticky="w", pady=(8, 0))
        ea.grid(row=6, column=1, sticky="w", pady=(8, 0))
        aide.grid(row=7, column=1, sticky="w")
        l1.grid(row=8, column=0, sticky="w", pady=(6, 2))
        e1.grid(row=8, column=1, sticky="w", pady=(6, 2))
        l2.grid(row=9, column=0, sticky="w")
        e2.grid(row=9, column=1, sticky="w")
        cv = ttk.Checkbutton(cadre, text="Afficher", variable=voir, command=lambda: [
            e.configure(show="" if voir.get() else "•") for e in (ea, e1, e2)])
        cv.grid(row=6, column=2, sticky="w", padx=(6, 0), pady=(8, 0))

        def maj(*_):
            c = choix.get()
            aide.grid() if c in ("commun", "changer") else aide.grid_remove()
            la.configure(text="Leur mot de passe actuel" if c == "saisir"
                         else "Mot de passe actuel")
            for w in (l1, e1, l2, e2):
                w.grid() if c == "changer" else w.grid_remove()

        choix.trace_add("write", maj)
        maj()

        def valider():
            c = choix.get()
            actuel, mdp = va.get().strip(), v1.get().strip()
            r = self._formulaire()
            if c == "saisir":
                if not actuel:
                    messagebox.showwarning("Shelly", "Mets leur mot de passe actuel.", parent=f)
                    return
                f.destroy()
                self._tache(self._saisir_mdp_propres, [(cle, dict(self.prises[cle]))
                                                       for cle in cles], actuel, r["memo_mdp"])
                return
            if c == "changer":
                if not mdp:
                    messagebox.showwarning("Shelly", "Mets le nouveau mot de passe.", parent=f)
                    return
                if v2.get().strip() != mdp:
                    messagebox.showwarning("Shelly", "Les deux saisies sont différentes.",
                                           parent=f)
                    return
            else:
                mdp = r["mdp"]
                if not mdp:
                    messagebox.showwarning("Shelly", "Le champ « Mot de passe » du formulaire "
                                                     "est vide.", parent=f)
                    return
            if not messagebox.askyesno(
                    "Shelly", f"Changer le mot de passe sur l'appareil : {noms} ?", parent=f):
                return
            f.destroy()
            if actuel:  # mot de passe actuel inconnu du programme : celui-ci pour se connecter
                r = dict(r, ancien_mdp=actuel)
            self._tache(self._changer_mdp_plusieurs,
                        [(cle, dict(self.prises[cle])) for cle in cles], r, mdp)

        def tous():
            f.destroy()
            self.changer_mdp_commun()

        ttk.Separator(cadre).grid(row=11, column=0, columnspan=3, sticky="ew", pady=(12, 6))
        ttk.Label(cadre, text="Pour TOUS les appareils qui utilisent le mot de passe commun "
                              "(pas seulement ceux sélectionnés) :", foreground="gray").grid(
            row=12, column=0, columnspan=3, sticky="w")
        ttk.Button(cadre, text="Changer le mot de passe commun sur tous les appareils…",
                   command=tous).grid(row=13, column=0, columnspan=3, sticky="w", pady=(4, 0))
        b = ttk.Frame(cadre)
        b.grid(row=10, column=0, columnspan=3, sticky="e", pady=(12, 0))
        ttk.Button(b, text="OK", command=valider).pack(side="left", padx=4)
        ttk.Button(b, text="Annuler", command=f.destroy).pack(side="left")
        f.bind("<Return>", lambda e: valider())
        f.bind("<Escape>", lambda e: f.destroy())
        ea.focus_set()
        f.grab_set()

    @shelly_seulement
    def effacer_mdp_propres(self):
        """Le mot de passe propre des appareils sélectionnés sert jusqu'à la fermeture du
        programme, mais n'est plus gardé dans le coffre Windows."""
        cles = [c for c in self.liste.selection() if c in self.mdp_propres]
        if not cles:
            messagebox.showinfo("Shelly", "Aucun des appareils sélectionnés n'a de mot de passe "
                                          "propre : ils utilisent le mot de passe commun.")
            return
        noms = ", ".join(self.liste.set(c, "nom") or self.prises[c]["ip"] for c in cles)
        if not messagebox.askyesno(
                "Shelly", f"Ne plus retenir le mot de passe de : {noms} ?\n\n"
                          "Il est effacé du coffre Windows tout de suite, mais reste utilisé "
                          "jusqu'à la fermeture du programme. Rien n'est changé sur "
                          "l'appareil. À la prochaine ouverture, le programme essaiera le "
                          "mot de passe commun : si l'appareil a toujours son propre mot de "
                          "passe, il sera « refusé » jusqu'à ce que tu le redonnes "
                          "(Mot de passe des appareils sélectionnés… › « Indiquer au "
                          "programme leur mot de passe actuel »).", default="no"):
            return
        for c in cles:
            self.non_retenus.add(c)
            coffre_effacer("mdp/" + c[3:])
        self.log(f"Mot de passe non retenu entre deux sessions (effacé du coffre Windows) : "
                 f"{noms}.")

    def _saisir_mdp_propres(self, cibles, mdp, memo):
        for cle, p in cibles:
            try:
                self._verifier_mdp_propre(cle, p, mdp, memo)
            except Exception as e:
                self.log(f"✗ {self.liste.set(cle, 'nom') or p['ip']} : {e}")

    def _changer_mdp_plusieurs(self, cibles, r, nouveau):
        for cle, p in cibles:
            try:
                self._ecrire_mdp_appareil(cle, p, r, nouveau)
            except ErreurShelly as e:
                self.log(f"✗ {self.liste.set(cle, 'nom') or p['ip']} : {e} Rien changé.")
            except Exception:
                self.log(f"✗ {self.liste.set(cle, 'nom') or p['ip']} : ne répond pas. "
                         "Rien changé.")

    def _ecrire_mdp_appareil(self, cle, p, r, nouveau):
        nom = self.liste.set(cle, "nom") or p["ip"]
        actuel = self._mdp_de(p, r)
        if p.get("gen") == 1:
            definir_mdp_gen1(Shelly1(p["ip"], actuel), nouveau)
            Shelly1(p["ip"], nouveau).get("/settings", 5)  # relecture avec le nouveau
        else:
            dev = Shelly(p["ip"], actuel)
            dev.definir_mot_de_passe(nouveau, dev.rpc("Shelly.GetDeviceInfo")["id"])
            Shelly(p["ip"], nouveau).rpc("Sys.GetConfig")
        self.log(f"✓ {nom} : mot de passe changé et vérifié")
        if nouveau == r["mdp"]:
            self._oublier_mdp_propre(cle)
            self.log("  (c'est le mot de passe commun)")
        else:
            self.mdp_propres[cle] = nouveau
            self.non_retenus.discard(cle)
            if r["memo_mdp"]:
                coffre_ecrire("mdp/" + cle[3:], nouveau)
            self.log("  ✓ retenu comme mot de passe propre à cet appareil"
                     + (" (mémorisé dans Windows)" if r["memo_mdp"] else ""))

    def _verifier_mdp_propre(self, cle, p, mdp, memo):
        nom = self.liste.set(cle, "nom") or p["ip"]
        try:  # lecture protégée : le mot de passe est-il accepté ?
            if p.get("gen") == 1:
                Shelly1(p["ip"], mdp).get("/settings", 5)
            else:
                Shelly(p["ip"], mdp).rpc("Sys.GetConfig")
        except ErreurShelly as e:
            self.log(f"✗ {nom} : {e} Mot de passe non retenu.")
            return
        if mdp == self.v["mdp"].get().strip():
            self.log(f"✓ {nom} : il accepte le mot de passe commun ; rien à retenir de plus.")
            self._oublier_mdp_propre(cle)
            self._sonder_un(cle, p, mdp)
            return
        self.mdp_propres[cle] = mdp
        self.non_retenus.discard(cle)
        if memo:
            coffre_ecrire("mdp/" + cle[3:], mdp)
        self.log(f"✓ {nom} : mot de passe propre accepté par l'appareil"
                 + (", mémorisé dans Windows." if memo else " (gardé jusqu'à la fermeture)."))
        self._sonder_un(cle, p, mdp)

    def _selection(self):
        sel = self.liste.selection()
        if not sel:
            messagebox.showinfo("Shelly", "Sélectionne d'abord un appareil dans la liste.")
            return None, None
        return sel[0], self.prises[sel[0]]

    def _formulaire(self):
        r = {k: v.get() for k, v in self.v.items()}
        for k, v in r.items():
            if isinstance(v, str):
                r[k] = v.strip()
                if k.endswith("mdp") and r[k] != v:
                    # espace ou retour à la ligne emporté par un copier-coller : jamais voulu
                    self._sans_suivi(lambda k=k: self.v[k].set(r[k]))
                    self.log(f"· espace ou retour à la ligne enlevé au début ou à la fin du "
                             f"champ « {NOMS_MDP.get(k, k)} »")
        r["demarrage_texte"] = r["demarrage"]
        r["demarrage"] = ETATS_DEMARRAGE[r["demarrage"]]
        return r

    # ---- recherche -------------------------------------------------------
    def chercher_neuves(self):
        self._tache(self._chercher_neuves)

    def _chercher_neuves(self):
        self.log("Recherche des Wi-Fi Shelly autour du PC…")
        code, sortie, noms = reseaux_shelly()
        if code != 0:
            self.log("✗ Windows refuse la liste des réseaux Wi-Fi :\n" + sortie.strip())
            self.log("  Si le message parle de localisation : Paramètres > Confidentialité > "
                     "Localisation, à activer pour les applications de bureau.")
            return
        if not noms:
            self.log("Aucun appareil neuf vu. Ouvre la liste Wi-Fi de Windows pour la rafraîchir, "
                     "puis recommence.")
            return
        for n in noms:
            self.ui(lambda n=n: self._mettre_prise("wifi:" + n, IP_USINE, ssid=n, nom=n,
                                                   modele=n.split("-")[0], etat="aucun (neuf)"))
        self.log(f"{len(noms)} appareil(s) neuf(s) : " + ", ".join(noms))

    def chercher_reseau(self):
        self._tache(self._chercher_reseau)

    def _chercher_reseau(self):
        self.log("Recherche des Shelly sur ton réseau…")
        self.noms_gen1.clear()  # noms des Gen1 relus sur les appareils au prochain sondage
        base, trouves = scanner_reseau()
        for ip, d in trouves:
            self.ui(lambda ip=ip, d=d: self._ajouter_ligne(ip, d))
        n1 = sum(1 for _, d in trouves if d.get("gen", 1) == 1)
        self.log(f"{len(trouves)} Shelly trouvée(s) sur {base}.x"
                 + (f", dont {n1} de 1re génération" if n1 else ""))
        # par la file de l'interface : passe après l'ajout des lignes (aussi en file), sinon
        # la liste des appareils est encore vide et aucune pièce n'est cherchée
        if self.session.get("jeedom"):
            self.ui(self._lancer_pieces)
        if self.session.get("livebox"):
            self.ui(self._lancer_noms_box)

    def _lancer_noms_box(self):
        """Noms des équipements dans la Livebox (pour le filtre) et point d'accès Wi-Fi de
        chacun (pour la colonne), en tâche de fond."""
        if self._noms_box_en_cours or not self.session.get("livebox"):
            return
        self._noms_box_en_cours = True
        self._box_lue = time.monotonic()
        threading.Thread(target=self._lire_noms_box, args=(self.session["livebox"],),
                         daemon=True).start()

    def _lire_noms_box(self, mdp):
        try:
            box = self._connexion_box(mdp)
            try:
                equip = box.equipements()
                baux = box.baux_fixes() or {}
                for e in equip:
                    e["reservee"] = baux.get(e["mac"], "")
                try:
                    macs, bssids = box.points_acces()
                    self.ui(lambda: self._ap_lus(macs, bssids))
                except Exception as e:
                    self.log(f"  ! points d'accès Wi-Fi non lus dans la Livebox ({e})")
            finally:
                box.fermer()
            noms = {e["ip"]: e["nom"] for e in equip if e.get("ip") and e.get("nom")}
            self.ui(lambda: self._equipements_lus(equip, noms))
        except Exception as e:
            self.log(f"  ! noms de la Livebox non lus pour le filtre ({e})")
        finally:
            self._noms_box_en_cours = False
            self.ui(self._faire_apres_box)

    def _equipements_lus(self, equip, noms):
        self.noms_box.update(noms)
        self.equip_box[:] = equip
        self._montrer_autres()
        self._afficher_ip()
        self._afficher_fabricants()
        self._lancer_presence()

    def _ap_lus(self, macs, bssids):
        self.ap_mac, self.ap_bssid = macs, bssids
        self._afficher_ap()

    def _ajouter_ligne(self, ip, d):
        cle, nom, modele, fw, infos = decrire(ip, d)
        if cle not in self.en_maj:
            self.suivi_fw.pop(cle, None)
        self._mettre_prise(cle, ip, nom=nom or self.noms_gen1.get(cle, ""), modele=modele, fw=fw,
                           infos=infos)

    def _secret_session(self, genre, titre, texte, parent=None, sans_redemander=False,
                        boutons=("OK", "Annuler")):
        """Demande la clé API Jeedom ou le mot de passe de la Livebox, pré-rempli avec la
        valeur gardée pour cette session (Entrée suffit). Rend None si Annuler.
        sans_redemander : valeur déjà connue dans la session rendue sans rien demander."""
        if sans_redemander and self.session[genre]:
            if genre == "jeedom" and not JEEDOM["hote"] and not self._demander_adresse_jeedom(
                    parent):
                return None
            return self.session[genre]
        # titre sans ambiguïté : ce n'est jamais le mot de passe maître qu'on attend ici
        titre = {"jeedom": "Clé API JEEDOM", "livebox": "Mot de passe de la LIVEBOX"}.get(
            genre, titre) + " (pas le mot de passe maître)"
        texte += "\n\nDemandé une seule fois : ensuite gardé chiffré (si « Retenir les mots " \
                 "de passe » est coché)."
        val = demander_secret(parent or self, titre, texte, self.session[genre], boutons)
        if val is None:
            return None
        val = val.strip()
        if genre == "jeedom" and val and not JEEDOM["hote"] and not self._demander_adresse_jeedom(
                parent):
            return None
        nouvelle = val and val != self.session[genre]
        if nouvelle:
            self._garder_session(genre, val)
        if genre == "jeedom" and nouvelle:
            self._lancer_pieces()  # la colonne « Pièce » se remplit
        return val

    def _connexion_box(self, mdp):
        """Connexion à la Livebox ; mot de passe refusé : oublié pour la session, pour qu'il
        soit redemandé la prochaine fois."""
        try:
            box = Livebox(mdp)
            # mot de passe tout juste donné : la colonne « Point d'accès » se remplit
            if not self.ap_mac and not self._noms_box_en_cours:
                self.ui(self._lancer_noms_box)
            return box
        except ErreurShelly as e:
            if "refusé" in str(e) and self.session.get("livebox"):
                self.session["livebox"] = ""
                coffre_effacer("livebox")
                self.log("  ! mot de passe de la Livebox refusé : il sera redemandé")
            raise

    # ---- colonne « Pièce » : objet Jeedom de l'équipement jMQTT ----------------
    def lire_pieces(self):
        """Menu : remplit la colonne « Pièce » depuis Jeedom (clé demandée si besoin)."""
        cle_api = self._secret_session(
            "jeedom", "Jeedom", "Clé API générale de Jeedom\n(Réglages › Système › Configuration "
                      "› API), pour lire la pièce de chaque appareil :", sans_redemander=True)
        if cle_api:
            self._lancer_pieces(bavard=True)

    def _lancer_pieces(self, bavard=False):
        """Lecture en tâche de fond (les autres actions restent possibles)."""
        if self._pieces_en_cours or not self.session.get("jeedom") or not JEEDOM["hote"]:
            return
        self._pieces_en_cours = True
        r = self._formulaire()
        cibles = [(c, dict(p)) for c, p in self.prises.items() if p["ssid"] is None]
        threading.Thread(target=self._lire_pieces, args=(self.session["jeedom"], cibles, r,
                                                         bavard), daemon=True).start()

    def _lire_pieces(self, cle_api, cibles, r, bavard):
        try:
            jd = JeedomLecture(cle_api)
            try:
                eqs = jd.appel("eqLogic::byType", type="jMQTT")
                objets = {str(o["id"]): o["name"] for o in jd.appel("jeeObject::all")}
            except Exception as e:
                if "autoris" in str(e):
                    self.session["jeedom"] = ""
                    coffre_effacer("jeedom")
                self.log(f"  ! pièces non lues dans Jeedom ({e})")
                return
            par_topic = {}  # préfixe des topics -> équipement
            for e in eqs:
                topic = abonnement(e)
                if topic.endswith("/#"):
                    par_topic.setdefault(topic[:-2], resume_equipement(e, objets))

            def une(cible):
                cle, p = cible
                if cle not in self.prefixes:
                    try:
                        self.prefixes[cle] = self._acces_mqtt(dict(p, cle=cle), r)["prefixe"]
                    except Exception:
                        return cle, None
                return cle, par_topic.get(self.prefixes[cle], {})

            with ThreadPoolExecutor(8) as ex:
                res = list(ex.map(une, cibles))
            lus = {cle: e for cle, e in res if e is not None}

            def montrer():
                self.objets_jeedom = objets
                self.choix_piece.configure(values=sorted(objets.values(), key=str.casefold))
                for cle, e in lus.items():
                    self._noter_jeedom(cle, e or None)
                self._maj_jeedom()
                self._filtrer()

            self.ui(montrer)
            if bavard:
                n = sum(1 for e in lus.values() if e)
                self.log(f"Pièces lues dans Jeedom : {n} appareil(s) sur {len(res)} ont un "
                         "équipement jMQTT (« — » : aucun)")
        finally:
            self._pieces_en_cours = False

    def _noter_jeedom(self, cle, e):
        """Équipement jMQTT lu (None : aucun) : retenu, et colonne « Pièce » à jour."""
        self.equip_jeedom[cle] = e
        self.pieces[cle] = (e or {}).get("jeedom_piece") or "—"
        if self.liste.exists(cle):
            self.liste.set(cle, "piece", self.pieces[cle])

    # ---- nom, pièce, catégorie : lignes « Jeedom » du formulaire ----------------
    def _cle_pour_jeedom(self, r, coches):
        """Clé API pour les lignes « Jeedom » cochées ; False : ne pas continuer."""
        r["jeedom_cle"] = None
        if not coches & set(LIGNES_JEEDOM):
            return True
        r["jeedom_cle"] = self._secret_session(
            "jeedom", "Jeedom", "Clé API générale de Jeedom\n(Réglages › Système › Configuration "
                                "› API), pour les lignes « Jeedom » cochées :",
            sans_redemander=True)
        if not r["jeedom_cle"]:
            self.log("· pas de clé API Jeedom : rien n'est envoyé (décoche les lignes « Jeedom » "
                     "pour envoyer le reste)")
            return False
        return True

    def _contexte_jeedom(self, cle_api):
        """Équipements jMQTT et pièces, pour le récapitulatif (lecture seule)."""
        try:
            jd = JeedomLecture(cle_api)
            return {"eqs": jd.appel("eqLogic::byType", type="jMQTT"),
                    "objets": {str(o["id"]): o["name"] for o in jd.appel("jeeObject::all")}}
        except Exception as e:
            if "autoris" in str(e):
                self.session["jeedom"] = ""
                coffre_effacer("jeedom")
            self.log(f"  ! Jeedom non lu ({e})")
            return {"erreur": str(e)}

    def _apercu_jeedom(self, prefixe, r, plusieurs, ctx):
        """(envois, alertes, à écrire) des lignes « Jeedom » cochées, d'après l'équipement qui
        écoute les topics de l'appareil. à écrire : {"id", "objets", "voulu"} ou None."""
        if "erreur" in ctx:
            return [], [f"Jeedom non lu ({ctx['erreur']}) : rien n'y sera changé"], None
        trouves = [e for e in ctx["eqs"] if abonnement(e) == prefixe + "/#"]
        if not trouves:
            return [], [f"aucun équipement Jeedom n'écoute {prefixe}/# : rien à y changer. Coche "
                        "« Ouvrir « Équipement Jeedom » après l'envoi » pour le créer avec ce nom "
                        "et cette pièce"], None
        alertes = []
        if len(trouves) > 1:
            alertes.append(f"plusieurs équipements Jeedom écoutent {prefixe}/# : "
                           + ", ".join(f"{e['name']} (n° {e['id']})" for e in trouves)
                           + " ; seul le premier est changé")
        lu = resume_equipement(trouves[0], ctx["objets"])
        envois, voulu = [], {}
        for k, libelle in LIGNES_JEEDOM.items():
            if k not in r["coches"] or (plusieurs and k == "jeedom_nom"):
                continue
            v = r[k]
            if v == "":
                alertes.append(f"{libelle} : rien de choisi, non envoyé")
            elif v != lu[k]:
                voulu[k] = v
                envois.append((libelle, *(("oui" if x else "non") if isinstance(x, bool) else
                                          x or "(aucune)" for x in (lu[k], v))))
        return envois, alertes, {"id": lu["id"], "objets": ctx["objets"], "voulu": voulu}

    def _envoyer_jeedom(self, cle, r):
        """Écrit les lignes « Jeedom » gardées dans le récapitulatif, puis vérifie."""
        a = r.get("jeedom_envoi") or {}
        voulu = {k: v for k, v in (a.get("voulu") or {}).items() if LIGNES_JEEDOM[k] in r["choix"]}
        if not voulu:
            return
        self.log(f"Jeedom, équipement n° {a['id']} :")
        try:
            e, perdues = regler_equipement(Jeedom(r["jeedom_cle"]), a["id"], voulu, a["objets"])
        except Exception as err:
            self.log(f"  ✗ {err}")
            self.prevenir("Jeedom", f"Jeedom n'a pas fait ce changement :\n\n{err}")
            return
        for k, v in voulu.items():
            montre = ("oui" if e[k] else "non") if isinstance(v, bool) else e[k] or "aucune"
            self.log(f"  {'✓' if e[k] == v else '✗'} {LIGNES_JEEDOM[k]} : {montre}"
                     + (" (vérifié)" if e[k] == v else f" (demandé : {v})"))
        if perdues:
            self.log("  ✗ disparu, à vérifier dans Jeedom : " + ", ".join(perdues))

        def noter():
            self._noter_jeedom(cle, e)
            for k, v in voulu.items():  # envoyé : décoché, comme un appareil relu
                if e[k] == v and self.v[k].get() == v:
                    self.lignes[k].set(False)
            self._maj_jeedom()

        self.ui(noter)

    # ---- équipement jMQTT dans Jeedom -----------------------------------------
    @shelly_seulement
    def equipement_jeedom(self):
        cle, p = self._selection()
        if not p:
            return
        cle_api = self._secret_session(
            "jeedom", "Jeedom", "Clé API générale de Jeedom\n(Réglages › Système › Configuration "
                      "› API) :\n\nLaisse vide pour une "
                      "simple fiche à recopier à la main dans jMQTT, sans Jeedom.",
            sans_redemander=True)
        r = self._formulaire()
        r["coches"] = self._coches()
        self._tache(self._lire_jeedom, cle, p, r, (cle_api or "").strip())

    def _appareil_jeedom(self, p, r):
        """Topics et sorties de l'appareil : lus sur lui, ou d'après le formulaire s'il est
        encore neuf (génération devinée d'après le nom de son Wi-Fi)."""
        if p["ssid"] is None:
            a = self._acces_mqtt(p, r)
            canaux, _, _ = etat_appareil(p, self._mdp_de(p, r))
            a["origine"] = "lu sur l'appareil"
        else:
            ssid = p["ssid"]
            bas = ssid.lower()
            gen = 2 if any(x in bas for x in ("plus", "pro", "mini", "g3", "g4")) else 1
            if gen == 1:
                prefixe = "shellies/" + (mqtt_id_gen1(r["mqtt_prefixe"], r["nom"], ssid) or ssid)
            else:
                prefixe = prefixe_reel(r["mqtt_prefixe"], r["nom"] or bas) or bas
            a = {"gen": gen, "nom": r["nom"] or ssid, "prefixe": prefixe,
                 "origine": "d'après le formulaire (appareil pas encore configuré)"}
            canaux = [{"type": "switch", "id": 0, "w": 0}]
        a["volet"] = any(c["type"] == "cover" for c in canaux)
        a["canaux"] = canaux
        return a, canaux

    def _lire_jeedom(self, cle, p, r, cle_api):
        a, canaux = self._appareil_jeedom(p, r)
        # nom et pièce cochés dans le formulaire : proposés si l'équipement est à créer
        a["nom_voulu"], a["piece_voulue"] = (
            r[k] if k in r.get("coches", ()) else "" for k in ("jeedom_nom", "jeedom_piece"))

        def fiche():
            self.ui(lambda: self._fenetre_equipement(a, canaux, None, {}, [], [], None, None))

        if not cle_api:
            self.log(f"Jeedom : fiche à recopier pour {a['nom']}, {a['origine']}")
            return fiche()
        jd = Jeedom(cle_api)
        self.log(f"Lecture de Jeedom ({JEEDOM['hote']})…")
        try:
            eqs = jd.appel("eqLogic::byType", type="jMQTT")
            objets = {str(o["id"]): o["name"] for o in jd.appel("jeeObject::all")}
        except Exception as e:
            if "autoris" in str(e) and self.session.get("jeedom"):
                self.session["jeedom"] = ""
                coffre_effacer("jeedom")
                self.log("  ! clé API de Jeedom refusée : elle sera redemandée")
            self.log(f"  ! Jeedom non lu ({e}) : fiche à recopier à la main")
            return fiche()
        brokers = [e for e in eqs if (e.get("configuration") or {}).get("type") == "broker"]
        cible = a["prefixe"] + "/#"
        trouves = [e for e in eqs
                   if ((e.get("configuration") or {}).get("auto_add_topic") or "").strip() == cible]
        if len(trouves) > 1:
            self.log("  ! plusieurs équipements écoutent " + cible + " : "
                     + ", ".join(f"{e['name']} (n° {e['id']})" for e in trouves)
                     + " ; le premier est pris")
        eq = jd.appel("eqLogic::fullById", id=trouves[0]["id"]) if trouves else None
        autres = sorted(((e["name"], e["id"], (e.get("configuration") or {}).get(
            "auto_add_topic") or "") for e in eqs
            if (e.get("configuration") or {}).get("type") == "eqpt"), key=lambda x: x[0].casefold())
        self.log(f"  {len(eqs)} équipement(s) jMQTT ; "
                 + (f"équipement trouvé : {eq['name']} (n° {eq['id']})" if eq
                    else f"aucun équipement n'écoute {cible}"))
        try:
            usages = usages_jeedom(jd, self.log)
        except ErreurShelly as e:
            usages = None
            self.log(f"  ! usages des commandes non lus ({e}) : la suppression le signalera")
        self.ui(lambda: self._fenetre_equipement(a, canaux, eq, objets, brokers, autres, cle_api,
                                                 usages))

    def _fenetre_equipement(self, a, canaux, eq, objets, brokers, autres, cle_api,
                            usages=None):
        fiche = cle_api is None  # sans Jeedom : fiche à recopier à la main dans jMQTT
        w = tk.Toplevel(self)
        w.title(f"Jeedom : {a['nom']}" + (" (fiche à recopier)" if fiche else ""))
        w.transient(self)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        etat = {"eq": eq, "usages": usages}

        def copier(texte):
            self.clipboard_clear()
            self.clipboard_append(texte or "")

        haut = ttk.Frame(f)
        haut.pack(fill="x")
        ttk.Label(haut, text=f"Shelly {a['nom']}, topics {a['prefixe']}/…"
                  + (f" ({a['origine']})" if a.get("origine") else "")).grid(
            row=0, column=0, columnspan=3, sticky="w")
        ttk.Button(haut, text=f"Copier l'abonnement {a['prefixe']}/#",
                   command=lambda: copier(a["prefixe"] + "/#")).grid(
            row=0, column=3, sticky="e")
        ttk.Label(haut, text="Équipement jMQTT :").grid(row=1, column=0, sticky="w", pady=4)
        choix_eq = ["(créer un nouvel équipement)"] + [
            f"{n} (n° {i}) — {t}" for n, i, t in autres]
        # sans variable Tk : une variable locale non gardée est effacée par Python à la fin
        # de cette fonction, et la liste s'affichait vide
        cb_eq = ttk.Combobox(haut, values=choix_eq, state="readonly", width=70)
        cb_eq.grid(row=1, column=1, columnspan=3, sticky="w")
        ttk.Label(haut, text="Nom :").grid(row=2, column=0, sticky="w")
        v_nom = tk.StringVar(value=a.get("nom_voulu") or a["nom"])
        ttk.Entry(haut, textvariable=v_nom, width=30).grid(row=2, column=1, sticky="w")
        ttk.Label(haut, text="Objet parent :").grid(row=2, column=2, sticky="e", padx=(10, 2))
        noms_objets = sorted(objets.values(), key=str.casefold)
        v_obj = tk.StringVar(value=a["piece_voulue"] if a.get("piece_voulue") in noms_objets
                             else "")
        ttk.Combobox(haut, textvariable=v_obj, values=noms_objets, state="readonly",
                     width=22).grid(row=2, column=3, sticky="w")
        ttk.Label(haut, text="Broker :").grid(row=3, column=0, sticky="w", pady=4)
        noms_brokers = [f"{b['name']} (n° {b['id']})" for b in brokers]
        v_brk = tk.StringVar(value=noms_brokers[0] if noms_brokers else "")
        ttk.Combobox(haut, textvariable=v_brk, values=noms_brokers, state="readonly",
                     width=30).grid(row=3, column=1, sticky="w")
        info = ttk.Label(haut, text="", foreground="gray")
        info.grid(row=3, column=2, columnspan=2, sticky="w", padx=(10, 0))
        v_lier = tk.BooleanVar(value=True)
        ttk.Checkbutton(haut, variable=v_lier, text="Relier les boutons à leur état (On/Off/"
                        "Toggle → Etat ; volets → Position) : le widget affiche l'état sur le "
                        "bouton").grid(row=4, column=0, columnspan=4, sticky="w")

        if fiche:
            for x in haut.grid_slaves():
                if int(x.grid_info()["row"]) > 0:
                    x.grid_remove()  # équipement, objet, broker : seulement avec Jeedom
            aide = ("Fiche à recopier dans le plugin jMQTT (sans clé API, rien n'est envoyé à "
                    f"Jeedom) : crée un équipement abonné à {a['prefixe']}/#, puis chaque "
                    "commande (nom, type · sous-type, topic, valeur ou chemin JSON).\n"
                    "Copier : clic droit sur une ligne, ou Ctrl+C (copie le topic).\n"
                    + commandes_jeedom(a["gen"], a["prefixe"], canaux)[1])
        else:
            aide = ("Sélectionne les lignes à appliquer (Ctrl+clic, Maj+clic). Les "
                    "commandes existantes sont modifiées sur place.\n"
                    "Équipement existant (même d'une autre marque) : double clic sur une "
                    "ligne « absente » ou « à adapter » pour choisir la commande existante "
                    "qui doit devenir celle du Shelly.\n"
                    "Retirer des commandes existantes : sélectionne-les puis « Retirer / "
                    "garder » (touche Suppr) ; double clic sur « Utilisée par » pour le "
                    "détail. Copier : clic droit sur une ligne, ou Ctrl+C (copie le topic).")
        ttk.Label(f, text=aide, foreground="gray", justify="left",
                  wraplength=1000).pack(anchor="w", pady=(8, 0))
        zone = ttk.Frame(f)
        zone.pack(fill="both", expand=True, pady=6)
        cols = ("statut", "catalogue", "jeedom", "usage", "detail")
        haut_ligne = int(ttk.Style().lookup("Treeview", "rowheight") or 0) or (
            tkfont.nametofont("TkDefaultFont").metrics("linespace") + 6)
        arbre = ttk.Treeview(zone, columns=cols, show="headings", selectmode="extended",
                             height=max(8, min(24, (self.winfo_screenheight() - 380)
                                               // haut_ligne)))
        colonnes_deplacables(arbre, "jeedom")
        selection_clavier(arbre)
        for c, titre, larg in zip(cols, ("Statut", "Commande (catalogue)", "Commande Jeedom",
                                         "Utilisée par", "Topic et chemin JSON / message"),
                                  (110, 260 if fiche else 160, 170, 110, 470)):
            arbre.heading(c, text=titre)
            arbre.column(c, width=larg)
        arbre.tag_configure("ok", foreground="gray")
        arbre.tag_configure("hors", foreground="#777777")
        arbre.tag_configure("corriger", foreground="#b35c00")
        arbre.tag_configure("retirer", foreground="#c0392b")
        defil = ttk.Scrollbar(zone, orient="vertical", command=arbre.yview)
        arbre.configure(yscrollcommand=defil.set)
        defil.pack(side="right", fill="y")
        arbre.pack(side="left", fill="both", expand=True)
        # Commandes qui citent une commande supprimée : les deux réparations, en boutons
        cadre_rep = ttk.Frame(f)
        cadre_rep.pack(fill="x", before=zone, pady=(4, 0))
        lignes = {}
        existe = {}  # iid -> commande Jeedom existante affichée sur la ligne
        retirer = {}  # iid -> commande marquée « à retirer »

        def usage(c):
            if c is None or etat["eq"] is None:
                return ""
            if etat["usages"] is None:
                return "?"
            n = len(usage_commande(etat["usages"], c, etat["eq"], objets))
            return f"{n} usage(s)" if n else "—"

        def detail(e=None, c=None):
            if c is not None:
                cf = c.get("configuration") or {}
                v = cf.get("jsonPath") if c["type"] == "info" else cf.get("request")
                return f"{cf.get('topic') or ''}  {v or ''}"
            return f"{e['topic']}  {e.get('json') if e['type'] == 'info' else e.get('req')}"

        def masquee(c):
            return " (masquée)" if str(c.get("isVisible", "1")) == "0" else ""

        def remplir():
            arbre.delete(*arbre.get_children())
            for x in cadre_rep.winfo_children():
                x.destroy()
            lignes.clear()
            existe.clear()
            retirer.clear()
            cat = catalogue_jeedom(a["gen"], a["prefixe"], canaux)
            eq_ = etat["eq"]
            if eq_ is None:
                info.configure(text="Nouvel équipement : toutes les commandes sont à créer.")
                for i, e in enumerate(cat):
                    iid = f"n{i}"
                    nom_cat = e["nom"]
                    if fiche:
                        nom_cat += (f"  ({e['type']} · "
                                    f"{SOUS_TYPES_JEEDOM.get(e['sous_type'], e['sous_type'])}"
                                    + (f", {e['unite']}" if e["unite"] else "") + ")")
                    arbre.insert("", "end", iid=iid, values=(
                        "à créer" + (" (base)" if e["base"] else ""), nom_cat, "", "",
                        detail(e)))
                    lignes[iid] = ("creer", e, None)
                    if e["base"]:
                        arbre.selection_add(iid)
                return
            cf = eq_.get("configuration") or {}
            ancien = (cf.get("auto_add_topic") or "").strip()
            prefixe_eq = ancien[:-2] if ancien.endswith("/#") else ancien
            # appareil Zigbee2MQTT d'origine : gardé après l'écriture (abonnement changé)
            z2m = z2m_depuis_topic(ancien)
            if z2m:
                etat["z2m"] = (eq_["id"], z2m)
            elif etat.get("z2m") and etat["z2m"][0] != eq_["id"]:
                etat["z2m"] = None
            if etat.get("z2m") and not fiche:
                ligne_z2m()
            cat_actuel = catalogue_jeedom(a["gen"], prefixe_eq or a["prefixe"], canaux)
            ids = (etat["usages"] or {}).get("ids")
            conf, corr, abs_, hors = comparer_jeedom(cat, cat_actuel, eq_.get("cmds") or [], ids)
            adapt, abs_, hors = proposer_adaptations(abs_, hors)
            etat["hors"] = [c for _, c in hors] + [c for _, c in adapt]
            par_cle = {e["cle"]: c for e, c in conf}
            a_lier = sum(1 for e, c in conf if e.get("lien") in par_cle
                         and str(c.get("value") or "") != str(par_cle[e["lien"]]["id"]))
            # pour le résumé d'« Appliquer » : boutons et états déjà présents, boutons non reliés
            etat["liens"] = {e["cle"]: e["lien"] for e in cat_actuel if e.get("lien")}
            etat["presents"] = set(par_cle)
            etat["non_lies"] = {e["cle"] for e, c in conf if e.get("lien") in par_cle
                                and str(c.get("value") or "") != str(par_cle[e["lien"]]["id"])}
            info.configure(text=f"{len(conf)} conforme(s), {len(corr)} à corriger, "
                                f"{len(adapt)} à adapter, {len(abs_)} absente(s), "
                                f"{len(hors)} hors catalogue, {a_lier} bouton(s) non relié(s)")
            if ancien != a["prefixe"] + "/#":
                arbre.insert("", "end", iid="abo", tags=("corriger",), values=(
                    "à corriger", "Abonnement", eq_["name"], "",
                    f"{ancien or '(vide)'}  →  {a['prefixe']}/#"))
                lignes["abo"] = ("abonnement", None, None)
            for i, (e, c) in enumerate(corr):
                iid = f"c{i}"
                cassees = references_cassees(c, ids)
                arbre.insert("", "end", iid=iid, tags=("corriger",), values=(
                    "à corriger" + (" (cite " + ", ".join(f"#{r}#" for r in cassees)
                                    + " : supprimée)" if cassees else ""),
                    e["nom"], c["name"], usage(c), f"{detail(c=c)}  →  {detail(e)}"))
                lignes[iid] = ("corriger", e, c)
                existe[iid] = c
                if cassees and not fiche:
                    ligne_reparation(iid, e, c, cassees)
            for i, (e, c) in enumerate(adapt):
                iid = f"d{i}"
                arbre.insert("", "end", iid=iid, tags=("corriger",), values=(
                    "à adapter", e["nom"], c["name"], usage(c),
                    f"{detail(c=c)}  →  {detail(e)}"))
                lignes[iid] = ("adapter", e, c)
            for i, (e, _) in enumerate(abs_):
                iid = f"a{i}"
                arbre.insert("", "end", iid=iid, values=(
                    "absente" + (" (base)" if e["base"] else ""), e["nom"], "", "", detail(e)))
                lignes[iid] = ("ajouter", e, None)
            for i, (e, c) in enumerate(conf):
                arbre.insert("", "end", iid=f"o{i}", tags=("ok",),
                             values=("conforme" + masquee(c), e["nom"], c["name"], usage(c),
                                     detail(c=c)))
                existe[f"o{i}"] = c
            for i, (_, c) in enumerate(hors):
                arbre.insert("", "end", iid=f"h{i}", tags=("hors",),
                             values=("hors catalogue" + masquee(c), "", c["name"], usage(c),
                                     detail(c=c)))
                existe[f"h{i}"] = c

        def ligne_z2m():
            """Équipement repris d'un appareil Zigbee2MQTT : bouton pour retirer celui-ci."""
            base, nom_z = etat["z2m"][1]
            ligne = ttk.Frame(cadre_rep)
            ligne.pack(fill="x", pady=1)
            ttk.Label(ligne, foreground="#1f5fa8", text=(
                f"Équipement repris de l'appareil Zigbee2MQTT « {nom_z} » : une fois les "
                "commandes appliquées, il peut être retiré de Zigbee2MQTT.")).pack(side="left")

            def retirer_z2m():
                if self.occupe:
                    messagebox.showinfo("Zigbee2MQTT", "Une opération est en cours : attends "
                                        "qu'elle se termine.", parent=w)
                    return
                if messagebox.askyesno(
                        "Zigbee2MQTT", f"Retirer « {nom_z} » de Zigbee2MQTT ?\n\n"
                        "Zigbee2MQTT lui demande de quitter le réseau Zigbee et l'efface de sa "
                        "liste ; pour revenir, il faudra le réappairer.\nJeedom n'est pas "
                        "touché.", icon="warning", default="no", parent=w):
                    self._tache(self._retirer_z2m, base, nom_z, self._formulaire())

            ttk.Button(ligne, text=f"Retirer « {nom_z} » de Zigbee2MQTT…",
                       command=retirer_z2m).pack(side="left", padx=(10, 0))

        def ligne_reparation(iid, e, c, cassees):
            """Commande qui envoie la valeur d'une commande supprimée : la corriger ou la
            supprimer (chaque bouton passe par la confirmation habituelle)."""
            ligne = ttk.Frame(cadre_rep)
            ligne.pack(fill="x", pady=1)
            ttk.Label(ligne, foreground="#c0392b", text=(
                f"⚠ « {c['name']} » envoie "
                + ", ".join(f"#{r}#" for r in cassees)
                + " : commande supprimée de Jeedom, le Shelly ne reçoit plus la bonne valeur.")
            ).pack(side="left")

            def corriger():
                if iid in retirer:  # marquée « à retirer » puis annulée : on change d'avis
                    arbre.selection_set(iid)
                    basculer_retrait()
                arbre.selection_set(iid)
                arbre.see(iid)
                appliquer()

            def supprimer():
                arbre.selection_set(iid)
                arbre.see(iid)
                if iid not in retirer:
                    basculer_retrait()
                appliquer()

            ttk.Button(ligne, text="Modifier la commande (" + (
                f"curseur {e['options'].get('minValue', 0)} à {e['options'].get('maxValue', 100)}"
                f", envoie #slider#" if e.get("sous_type") == "slider" else detail(e)) + ")…",
                       command=corriger).pack(side="left", padx=(10, 0))
            ttk.Button(ligne, text="Supprimer la commande…",
                       command=supprimer).pack(side="left", padx=(6, 0))

        def basculer_retrait(*_):
            sel = [i for i in arbre.selection() if i in existe]
            if not sel:
                messagebox.showinfo("Jeedom", "Sélectionne une ou plusieurs commandes qui "
                                              "existent déjà dans Jeedom.", parent=w)
                return "break"
            marquer = any(i not in retirer for i in sel)
            for i in sel:
                if marquer and i not in retirer:
                    retirer[i] = (arbre.item(i, "values"), arbre.item(i, "tags"))
                    v = list(arbre.item(i, "values"))
                    v[0] = "✖ À RETIRER"
                    arbre.item(i, values=v, tags=("retirer",))
                elif not marquer and i in retirer:
                    v, tg = retirer.pop(i)
                    arbre.item(i, values=v, tags=tg)
            arbre.selection_remove(*sel)
            return "break"

        def touche_suppr(*_):
            # toute la fenêtre (le tableau n'a pas toujours le focus), sauf dans un champ texte
            if (self.focus_get() or w).winfo_class() in ("TEntry", "Entry"):
                return None
            return basculer_retrait()

        for touche in ("<Delete>", "<KP_Delete>"):
            w.bind(touche, touche_suppr)

        def associer(evenement):
            iid = arbre.identify_row(evenement.y)
            if iid in existe and (arbre.column(arbre.identify_column(evenement.x), "id") == "usage"
                                  or iid not in lignes or lignes[iid][0] != "adapter"):
                c = existe[iid]
                ou = usage_commande(etat["usages"], c, etat["eq"], objets) if etat["usages"] else None
                messagebox.showinfo(
                    "Jeedom", f"Commande « {c['name']} » (n° {c['id']}) :\n\n" + (
                        "usages non lus" if ou is None else
                        "utilisée par :\n• " + "\n• ".join(ou) if ou else
                        "utilisée par aucun scénario ni aucune autre commande."), parent=w)
                return
            if not iid or iid not in lignes or lignes[iid][0] not in ("ajouter", "adapter"):
                return
            if etat["eq"] is None:
                return
            _, e, actuelle = lignes[iid]
            pris = {l[2]["id"] for k, l in lignes.items()
                    if k != iid and l[0] == "adapter" and l[2]}
            candidats = [c for c in etat.get("hors", [])
                         if c["type"] == e["type"] and c["id"] not in pris]
            d = tk.Toplevel(w)
            d.title(f"Commande à adapter pour « {e['nom']} »")
            d.transient(w)
            ttk.Label(d, padding=8, text=f"Quelle commande existante doit devenir « {e['nom']} » "
                                         f"({e['type']}) ?\nElle garde son identifiant : les "
                                         "scénarios qui l'utilisent continuent de marcher.").pack()
            lb = tk.Listbox(d, width=70, height=min(15, len(candidats) + 1))
            lb.insert("end", "(aucune : créer une nouvelle commande)")
            for c in candidats:
                cf = c.get("configuration") or {}
                lb.insert("end", f"{c['name']}   —   {cf.get('topic') or ''}")
            lb.pack(padx=8, fill="both", expand=True)
            if actuelle in candidats:
                lb.selection_set(1 + candidats.index(actuelle))
            else:
                lb.selection_set(0)

            def valider(*_):
                s = lb.curselection()
                if not s:
                    return
                if s[0] == 0:
                    lignes[iid] = ("ajouter", e, None)
                    arbre.item(iid, tags=(), values=(
                        "absente" + (" (base)" if e["base"] else ""), e["nom"], "", "",
                        detail(e)))
                    existe.pop(iid, None)
                else:
                    c = candidats[s[0] - 1]
                    lignes[iid] = ("adapter", e, c)
                    arbre.item(iid, tags=("corriger",), values=(
                        "à adapter", e["nom"], c["name"], usage(c),
                        f"{detail(c=c)}  →  {detail(e)}"))
                    existe[iid] = c
                arbre.selection_add(iid)
                d.destroy()

            lb.bind("<Double-1>", valider)
            ttk.Button(d, text="Valider", command=valider).pack(pady=8)

        arbre.bind("<Double-1>", associer)

        def morceaux(iid):
            """(nom, topic, valeur ou chemin JSON) de la ligne, pour les copier."""
            if iid in lignes and lignes[iid][1] is not None:
                e = lignes[iid][1]
                return e["nom"], e["topic"], e.get("json") if e["type"] == "info" else e.get("req")
            if iid in existe:
                c = existe[iid]
                cf = c.get("configuration") or {}
                return (c["name"], cf.get("topic"),
                        cf.get("jsonPath") if c["type"] == "info" else cf.get("request"))
            return None

        menu_copie = tk.Menu(w, tearoff=0)

        def clic_droit(evenement):
            iid = arbre.identify_row(evenement.y)
            m = morceaux(iid) if iid else None
            if not m:
                return
            arbre.selection_set(iid)
            menu_copie.delete(0, "end")
            for texte, val in (("Copier le topic", m[1]),
                               ("Copier la valeur / le chemin JSON", m[2]),
                               ("Copier le nom", m[0])):
                menu_copie.add_command(label=texte + (f" : {val}" if val else " (vide)"),
                                       state="normal" if val else "disabled",
                                       command=lambda v=val: copier(v))
            menu_copie.tk_popup(evenement.x_root, evenement.y_root)

        def ctrl_c(*_):
            m = next((morceaux(i) for i in arbre.selection() if morceaux(i)), None)
            if m:
                copier(m[1])
            return "break"

        arbre.bind("<Button-3>", clic_droit)
        arbre.bind("<Control-c>", ctrl_c)
        arbre.bind("<Control-C>", ctrl_c)

        def choisir_eq(*_):
            i = cb_eq.current()
            if i <= 0:
                etat["eq"] = None
                v_nom.set(a.get("nom_voulu") or a["nom"])
                remplir()
                return
            n, ident, _ = autres[i - 1]
            self._tache(charger_eq, ident)

        def charger_eq(ident):
            e = Jeedom(cle_api).appel("eqLogic::fullById", id=ident)

            def maj():
                etat["eq"] = e
                v_nom.set(e["name"])
                v_obj.set(objets.get(str(e.get("object_id")), ""))
                remplir()
            self.ui(maj)

        if eq is not None:
            ident = int(eq["id"])
            cb_eq.current(1 + next(i for i, x in enumerate(autres) if int(x[1]) == ident))
            v_obj.set(objets.get(str(eq.get("object_id")), ""))
            v_nom.set(eq["name"])  # renommer seulement si on change ce champ
        else:
            cb_eq.current(0)
        cb_eq.bind("<<ComboboxSelected>>", choisir_eq)
        remplir()

        def relu(e, us):
            """Après écriture : équipement et usages relus dans Jeedom, fenêtre mise à jour."""
            if not w.winfo_exists():
                return
            etat["eq"], etat["usages"] = e, us
            entree = (e["name"], e["id"], (e.get("configuration") or {}).get("auto_add_topic")
                      or "")
            k = next((i for i, x in enumerate(autres) if int(x[1]) == int(e["id"])), None)
            if k is None:
                autres.append(entree)
                autres.sort(key=lambda x: x[0].casefold())
            else:
                autres[k] = entree
            cb_eq["values"] = ["(créer un nouvel équipement)"] + [
                f"{n} (n° {i}) — {t_}" for n, i, t_ in autres]
            cb_eq.current(1 + next(i for i, x in enumerate(autres) if int(x[1]) == int(e["id"])))
            v_nom.set(e["name"])
            v_obj.set(objets.get(str(e.get("object_id")), ""))
            remplir()

        def appliquer():
            if self.occupe:
                messagebox.showinfo("Jeedom", "Une opération est en cours : attends qu'elle se "
                                              "termine.", parent=w)
                return
            choix = [lignes[i] for i in arbre.selection() if i in lignes and i not in retirer]
            eq_ = etat["eq"]
            nom = v_nom.get().strip()
            a_retirer = {existe[i]["id"]: existe[i] for i in retirer}
            mode = None
            if a_retirer:
                lignes_r = []
                utilisees = []
                for c in a_retirer.values():
                    ou = usage_commande(etat["usages"], c, eq_, objets) if etat["usages"] else None
                    if ou:
                        utilisees.append(c["name"])
                    lignes_r.append(f"• {c['name']} (n° {c['id']}) — " + (
                        "usages non lus" if ou is None else
                        ("utilisée par : " + ", ".join(ou[:3]) + ("…" if len(ou) > 3 else ""))
                        if ou else "utilisée nulle part"))
                mode = choisir(
                    w, "Jeedom", "Commandes à retirer :\n" + "\n".join(lignes_r[:15])
                    + "\n\nMasquer : réversible ; elles existent toujours et les scénarios "
                      "continuent de marcher.\nSupprimer : définitif.",
                    [("Masquer", "masquer"), ("Supprimer définitivement", "supprimer"),
                     ("Annuler", None)])
                if mode is None:
                    return
                if mode == "supprimer" and (utilisees or etat["usages"] is None) and not messagebox.askyesno(
                        "Jeedom", ("Ces commandes sont UTILISÉES : " + ", ".join(utilisees)
                                   if utilisees else "Les usages n'ont pas pu être lus.")
                        + "\n\nLes supprimer cassera ce qui les utilise (scénarios, "
                          "virtuels).\n\nSupprimer quand même ?", icon="warning",
                        default="no", parent=w):
                    return
            # boutons qui seront vraiment reliés à leur état : bouton et état présents après
            # l'application, bouton pas encore relié (ou créé / modifié maintenant)
            touches = {e["cle"] for _, e, _ in choix if e}
            presents = (etat.get("presents") or set()) | touches
            a_relier = [b for b, l in (etat.get("liens") or {}).items()
                        if b in presents and l in presents
                        and (b in touches or b in (etat.get("non_lies") or set()))]
            lier = v_lier.get() and bool(a_relier)
            if (not choix and not a_retirer and (eq_ is None or nom == eq_["name"])
                    and not lier):
                messagebox.showinfo("Jeedom", "Rien à appliquer dans la sélection.", parent=w)
                return
            if eq_ is None and not v_obj.get():
                messagebox.showwarning("Jeedom", "Choisis l'objet parent.", parent=w)
                return
            resume = []
            if eq_ is None:
                resume.append(f"Créer l'équipement « {nom} » ({v_obj.get()}), "
                              f"abonné à {a['prefixe']}/#")
            elif nom != eq_["name"]:
                resume.insert(0, f"⚠ RENOMMER l'équipement : {eq_['name']} → {nom}")
            for genre, e, c in choix:
                resume.append({"creer": "créer", "ajouter": "ajouter", "corriger": "corriger",
                               "adapter": "adapter", "abonnement": "corriger"}[genre] + " : "
                              + (e["nom"] if e else "abonnement")
                              + (f" (commande « {c['name']} », même identifiant)" if c else ""))
            for c in a_retirer.values():
                resume.append(("MASQUER" if mode == "masquer" else "⚠ SUPPRIMER") + " : "
                              + c["name"])
            if lier:
                resume.append(f"relier {len(a_relier)} bouton(s) à leur état (décocher la case "
                              "« Relier les boutons… » pour ne pas le faire)")
            if not messagebox.askyesno("Jeedom", "Appliquer dans Jeedom ?\n\n"
                                       + "\n".join(resume[:25])
                                       + ("\n…" if len(resume) > 25 else ""), parent=w):
                return
            vus = [c["id"] for g, _, c in choix if g in ("corriger", "adapter") and c]
            if len(vus) != len(set(vus)):
                messagebox.showwarning("Jeedom", "Une même commande Jeedom est choisie pour deux "
                                                 "commandes du catalogue.", parent=w)
                return
            obj_id = next((i for i, n in objets.items() if n == v_obj.get()), None)
            brk = next((b for b in brokers if f"{b['name']} (n° {b['id']})" == v_brk.get()),
                       None)
            self._tache(self._ecrire_et_relire, relu, a, eq_, nom, obj_id, brk, choix, cle_api,
                        lier, a_retirer, mode)

        bas = ttk.Frame(f)
        bas.pack(fill="x")
        if not fiche:
            ttk.Button(bas, text="Appliquer la sélection dans Jeedom",
                       command=appliquer).pack(side="left")
            ttk.Button(bas, text="Retirer / garder les commandes sélectionnées (touche Suppr)",
                       command=basculer_retrait).pack(side="left", padx=(10, 0))
        else:
            for touche in ("<Delete>", "<KP_Delete>"):
                w.unbind(touche)
        ttk.Button(bas, text="Fermer", command=w.destroy).pack(side="right")

    def _retirer_z2m(self, base, nom, r, force=False):
        """Retire un appareil de Zigbee2MQTT (accord déjà donné). Appareil qui ne répond
        pas : retrait forcé proposé."""
        self.log(f"Zigbee2MQTT : retrait de « {nom} »" + (" (forcé)" if force else "") + "…")
        if not force:
            d = z2m_appareil(r, base, nom)
            if d is None:
                self.log(f"  · « {nom} » n'est pas (ou plus) dans Zigbee2MQTT : rien à faire")
                return
            df = d.get("definition") or {}
            self.log(f"  appareil trouvé : {df.get('vendor', '?')} {df.get('model', '?')} "
                     f"({d.get('ieee_address', '?')})")
        ok, erreur = z2m_retirer(r, base, nom, force)
        if ok:
            self.log(f"  ✓ « {nom} » retiré de Zigbee2MQTT")
            return
        self.log(f"  ! retrait refusé par Zigbee2MQTT : {erreur}")
        if not force:
            self.ui(lambda: self.after(300, lambda: self._forcer_z2m(base, nom, r, erreur)))

    def _forcer_z2m(self, base, nom, r, erreur):
        if messagebox.askyesno(
                "Zigbee2MQTT", f"« {nom} » n'a pas pu être retiré :\n{erreur}\n\n"
                "Il ne répond sans doute pas (débranché). Le retrait forcé l'efface de la liste "
                "de Zigbee2MQTT sans lui demander de quitter le réseau Zigbee : s'il est "
                "rebranché un jour, il faudra le réinitialiser avant de le réappairer.\n\n"
                "Forcer le retrait ?", icon="warning", default="no", parent=self):
            self._tache(self._retirer_z2m, base, nom, r, True)

    def _ecrire_jeedom(self, a, eq, nom, obj_id, brk, choix, cle_api, lier=False,
                       retirer=None, mode=None):
        jd = Jeedom(cle_api)
        retirer = retirer or {}
        if eq is not None and not choix and not retirer and nom == eq["name"]:
            self._lier_boutons(jd, a, eq["id"]) if lier else None
            return eq["id"]
        existantes = sorted((eq or {}).get("cmds") or [], key=lambda c: int(c.get("order") or 0))
        noms_pris = {c["name"].casefold() for c in existantes}
        corrections = {c["id"]: correction_jeedom(e, c) for g, e, c in choix
                       if g in ("corriger", "adapter")}
        # Toutes les commandes existantes sont renvoyées (par leur identifiant) : Jeedom
        # supprime celles qu'on ne lui renvoie pas. Seules les corrigées changent.
        cmds = []
        for c in existantes:
            if c["id"] in retirer and mode == "supprimer":
                continue  # non renvoyée : Jeedom la supprime
            entree = corrections.get(c["id"], {"id": c["id"]})
            if c["id"] in retirer:
                entree = dict(entree, isVisible=0)
            cmds.append(entree)
        nouvelles = []
        for g, e, _ in choix:
            if g in ("creer", "ajouter"):
                n = e["nom"]
                if n.casefold() in noms_pris:
                    n = f"{n} (Shelly)"
                    self.log(f"  · une commande « {e['nom']} » existe déjà : nouvelle commande "
                             f"nommée « {n} »")
                noms_pris.add(n.casefold())
                nouvelles.append(commande_jeedom(e, n))
        params = {"eqType_name": "jMQTT", "name": nom, "cmd": cmds + nouvelles}
        if eq is None:
            params.update(isEnable=1, isVisible=1, object_id=obj_id, configuration={
                "type": "eqpt", "eqLogic": str(brk["id"]) if brk else "",
                "auto_add_topic": a.get("abonnement") or a["prefixe"] + "/#",
                "auto_add_cmd": "0", "Qos": "0",
                "icone": a.get("icone", "volet" if a.get("volet") else "prise")})
        else:
            params["id"] = eq["id"]
            if obj_id is not None:
                params["object_id"] = obj_id
            if any(g == "abonnement" for g, _, _ in choix):
                params["configuration"] = {"auto_add_topic": a["prefixe"] + "/#"}
        self.log(("Création" if eq is None else "Mise à jour") + f" de l'équipement {nom} "
                 "dans Jeedom…")
        res = jd.appel("eqLogic::save", **params)
        apres = jd.appel("eqLogic::fullById", id=res["id"])
        ids_apres = {c["id"] for c in apres.get("cmds") or []}
        perdues = [c["name"] for c in existantes if c["id"] not in ids_apres
                   and not (c["id"] in retirer and mode == "supprimer")]
        par_id = {c["id"]: c for c in apres.get("cmds") or []}
        for ident, c in retirer.items():
            if mode == "supprimer":
                ok = ident not in ids_apres
                self.log(f"  {'✓ supprimée' if ok else '✗ toujours présente'} : {c['name']} "
                         f"(n° {ident})")
            else:
                ok = str((par_id.get(ident) or {}).get("isVisible")) == "0"
                self.log(f"  {'✓ masquée' if ok else '✗ toujours visible'} : {c['name']} "
                         f"(n° {ident} ; réversible dans Jeedom)")
        for g, e, c in choix:
            if g in ("corriger", "adapter"):
                self.log(f"  ✓ {'corrigée' if g == 'corriger' else 'adaptée'} : {c['name']} "
                         f"→ {e['nom']} du Shelly (même identifiant {c['id']}, nom conservé)")
        for n in nouvelles:
            ok = any(c["name"] == n["name"] for c in apres.get("cmds") or [])
            self.log(f"  {'✓' if ok else '✗'} {'créée' if ok else 'absente après création'} : "
                     f"{n['name']}")
        if any(g == "abonnement" for g, _, _ in choix):
            self.log(f"  ✓ abonnement : {a['prefixe']}/#")
        if perdues:
            self.log("  ✗ commandes disparues (à vérifier dans Jeedom) : " + ", ".join(perdues))
        else:
            self.log(f"  ✓ vérifié : équipement n° {apres['id']}, {len(ids_apres)} commande(s), "
                     + ("aucune autre commande supprimée." if retirer and mode == "supprimer"
                        else "aucune commande existante supprimée."))
        if lier:
            self._lier_boutons(jd, a, res["id"])
        return res["id"]

    def _ecrire_et_relire(self, relu, a, eq, nom, obj_id, brk, choix, cle_api, *suite):
        """Écrit dans Jeedom puis relit l'équipement : la fenêtre reste ouverte et à jour,
        même si l'écriture a échoué en partie."""
        ident = eq["id"] if eq else None
        try:
            ident = self._ecrire_jeedom(a, eq, nom, obj_id, brk, choix, cle_api, *suite) or ident
        finally:
            if ident:
                jd = Jeedom(cle_api)
                try:
                    e = jd.appel("eqLogic::fullById", id=ident)
                    try:
                        us = usages_jeedom(jd, self.log)
                    except ErreurShelly:
                        us = None
                    self.ui(lambda: relu(e, us))
                    self.log("  fenêtre Jeedom mise à jour")
                except Exception as x:
                    self.log(f"  ! équipement non relu ({x}) : rouvre la fenêtre")

    def _lier_boutons(self, jd, a, ident):
        """Relie chaque bouton du catalogue à son état (champ « valeur » de la commande)."""
        eq = jd.appel("eqLogic::fullById", id=ident)
        cmds = sorted(eq.get("cmds") or [], key=lambda c: int(c.get("order") or 0))
        cat = catalogue_jeedom(a["gen"], a["prefixe"], a.get("canaux") or [])
        conf, _, _, _ = comparer_jeedom(cat, cat, cmds)
        par_cle = {e["cle"]: c for e, c in conf}
        liens = {}
        for e, c in conf:
            info = par_cle.get(e.get("lien"))
            if info and str(c.get("value") or "") != str(info["id"]):
                liens[c["id"]] = (str(info["id"]), c["name"], info["name"])
        if not liens:
            self.log("  ✓ boutons déjà reliés à leur état")
            return
        # toutes les commandes renvoyées (par identifiant) : aucune n'est supprimée
        envoi = [{"id": c["id"], "value": liens[c["id"]][0]} if c["id"] in liens
                 else {"id": c["id"]} for c in cmds]
        jd.appel("eqLogic::save", eqType_name="jMQTT", id=ident, name=eq["name"], cmd=envoi)
        apres = {c["id"]: c for c in jd.appel("eqLogic::fullById", id=ident).get("cmds") or []}
        for ident_c, (valeur, bouton, etat) in liens.items():
            ok = str((apres.get(ident_c) or {}).get("value") or "") == valeur
            self.log(f"  {'✓' if ok else '✗'} bouton « {bouton} » relié à « {etat} »")
        perdues = [c["name"] for c in cmds if c["id"] not in apres]
        if perdues:
            self.log("  ✗ commandes disparues (à vérifier dans Jeedom) : " + ", ".join(perdues))

    # ---- capteurs Bluetooth ---------------------------------------------------
    def capteurs_blu(self):
        """Menu « Bluetooth… » : capteurs relayés par les appareils de la liste."""
        cibles = [dict(p, nom=self.liste.set(c, "nom").strip() or p["ip"])
                  for c, p in self.prises.items() if p["ssid"] is None and p.get("gen", 1) != 1]
        if not cibles:
            messagebox.showinfo("Bluetooth", "Aucun Shelly de 2e génération ou plus récent dans la "
                                             "liste : lance d'abord « Scan du réseau ».")
            return
        self._tache(self._lire_capteurs_blu, cibles, self._formulaire())

    def _lire_capteurs_blu(self, cibles, r):
        self.log(f"Bluetooth : lecture de {len(cibles)} appareil(s) Gen2 et plus…")

        def une(p):
            dev = Shelly(p["ip"], self._mdp_de(p, r))
            try:
                return p, (capteurs_bluetooth(dev) if relais_possible(dev) else None), ""
            except Exception as e:
                return p, None, str(e) or repr(e)

        with ThreadPoolExecutor(8) as ex:
            lus = list(ex.map(une, cibles))
        for p, _, erreur in lus:
            if erreur:
                self.log(f"  ! {p['nom']} non lu : {erreur}")
        relais = [(p, c) for p, c, _ in lus if c is not None]
        non = [p["nom"] for p, c, erreur in lus if c is None and not erreur]
        self.log(f"  {len(relais)} appareil(s) peuvent relayer un capteur ; "
                 f"{sum(len(c) for _, c in relais)} capteur(s) associé(s)")
        if non:
            self.log("  ne savent pas relayer (Gen2 « Plus ») : " + ", ".join(sorted(non)))
        if relais:
            self.ui(lambda: self._fenetre_blu(relais, r))
        else:
            self.prevenir("Bluetooth", "Aucun appareil de la liste ne peut relayer un capteur "
                                       "Bluetooth : il faut un Shelly Gen3 (ou Pro).")

    def _fenetre_blu(self, relais, r):
        """relais : [(appareil, ses capteurs)], tenu à jour par montrer()."""
        w = tk.Toplevel(self)
        w.title("Capteurs Bluetooth")
        w.transient(self)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        ttk.Label(f, justify="left", wraplength=1000, text=(
            "Un capteur Bluetooth émet sans se connecter à personne. Un Shelly Gen3 à portée, son "
            "relais, l'écoute et transmet ses mesures à Jeedom par MQTT. Un capteur peut avoir "
            "plusieurs relais (une ligne pour chacun). Rien n'est écrit dans le capteur.")).pack(
            anchor="w", pady=(0, 6))
        colonnes = (("nom", "Capteur", 150), ("mesures", "Mesures", 270), ("pile", "Pile", 55),
                    ("signal", "Signal", 70), ("vu", "Dernier message", 115),
                    ("relais", "Relais", 190), ("mac", "Adresse", 125),
                    ("secu", "Sécurité", 90))
        arbre = ttk.Treeview(f, columns=[c for c, _, _ in colonnes], show="headings", height=8,
                             selectmode="browse")
        colonnes_deplacables(arbre, "bluetooth")
        for c, titre, largeur in colonnes:
            arbre.heading(c, text=titre)
            arbre.column(c, width=largeur, anchor="center" if c in ("pile", "signal") else "w")
        arbre.pack(fill="both", expand=True)
        vide = ttk.Label(f, foreground="gray", text="Aucun capteur associé : « Associer un "
                                                    "capteur… » pour commencer.")
        attente = ttk.Label(f, foreground="#b35c00")  # association en cours
        attente.pack(anchor="w", pady=(4, 0))
        lignes = {}  # ligne -> (relais, capteur)
        etat = {"lecture": False, "version": 0}

        def montrer(cle_relais=None, capteurs=None):
            if not w.winfo_exists():
                return
            if cle_relais is not None:
                relais[:] = [(p, capteurs if p["cle"] == cle_relais else c) for p, c in relais]
                etat["version"] += 1
            choisi = arbre.selection()
            lignes.clear()
            arbre.delete(*arbre.get_children())
            for p, c in sorted(((p, c) for p, cs in relais for c in cs),
                               key=lambda x: (x[1]["nom"].casefold(), x[1]["mac"],
                                              x[0]["nom"].casefold())):
                iid = f"{p['cle']}|{c['mac']}"
                lignes[iid] = (p, c)
                pile = next((m["valeur"] for (o, _), m in c["mesures"].items()
                             if o == PILE_BLU and m["valeur"] is not None), None)
                arbre.insert("", "end", iid=iid, values=(
                    c["nom"] or "(sans nom)", texte_mesures_blu(c),
                    "" if pile is None else f"{pile:g} %",
                    "" if c["signal"] is None else f"{c['signal']} dBm",
                    time.strftime("%d/%m %H:%M:%S", time.localtime(c["vu"])) if c["vu"] else
                    "aucun", p["nom"], c["mac"],
                    ", ".join(c["erreurs"]) or ("chiffré" if c["cle"] else "non chiffré")))
            garde = [i for i in choisi if i in lignes]
            arbre.selection_set(garde or (list(lignes) if len(lignes) == 1 else []))
            if lignes:
                vide.pack_forget()
            else:
                vide.pack(anchor="w", after=arbre, pady=4)

        def relire():
            """Toutes les 3 s, les relais qui ont un capteur, sans bloquer la fenêtre."""
            if not w.winfo_exists():
                return
            if not self.occupe:
                attente.configure(text="")
            actifs = [p for p, cs in relais if cs]
            if actifs and not etat["lecture"] and not self.occupe:
                etat["lecture"], version = True, etat["version"]

                def fini(lus):
                    etat["lecture"] = False
                    # association ou retrait pendant la lecture : elle est dépassée
                    if etat["version"] == version and not self.occupe:
                        for cle, cs in lus:
                            montrer(cle, cs)

                def lire():
                    lus = []
                    for p in actifs:
                        try:
                            lus.append((p["cle"], capteurs_bluetooth(
                                Shelly(p["ip"], self._mdp_de(p, r)))))
                        except Exception:
                            pass  # absent un instant : dernières valeurs gardées
                    self.ui(lambda: fini(lus))

                threading.Thread(target=lire, daemon=True).start()
            w.after(3000, relire)

        def libre():
            if self.occupe:
                messagebox.showinfo("Bluetooth", "Une opération est en cours : attends qu'elle se "
                                                 "termine.", parent=w)
            return not self.occupe

        def choisi():
            sel = arbre.selection()
            if libre() and not sel:
                messagebox.showinfo("Bluetooth", "Choisis d'abord un capteur dans le tableau.",
                                    parent=w)
            return lignes[sel[0]] if sel and not self.occupe else None

        def retirer():
            x = choisi()
            if x and messagebox.askyesno(
                    "Bluetooth", f"{x[0]['nom']} n'écoutera plus le capteur "
                                 f"« {x[1]['nom'] or x[1]['mac']} ».\n\nS'il n'a pas d'autre "
                                 "relais, Jeedom ne recevra plus rien de lui. L'équipement Jeedom "
                                 "n'est pas supprimé, et le capteur lui-même n'est pas modifié."
                                 "\n\nRetirer ?", icon="warning", default="no", parent=w):
                self._tache(self._retirer_blu, x[0], x[1], r, montrer)

        def jeedom():
            x = choisi()
            if not x:
                return
            cle_api = self._secret_session(
                "jeedom", "Jeedom", "Clé API générale de Jeedom\n(Réglages › Système › "
                          "Configuration › API) :", parent=w, sans_redemander=True)
            if cle_api:
                self._tache(self._jeedom_blu, x[0], x[1], r, cle_api, w)

        bas = ttk.Frame(f)
        bas.pack(fill="x", pady=(8, 0))
        ttk.Button(bas, text="Associer un capteur…", command=lambda: libre() and
                   self._fenetre_associer_blu(w, relais, r, montrer, attente)).pack(side="left")
        ttk.Button(bas, text="Retirer de ce relais…", command=retirer).pack(side="left", padx=10)
        ttk.Button(bas, text="Équipement Jeedom…", command=jeedom).pack(side="left")
        ttk.Button(bas, text="Fermer", command=w.destroy).pack(side="right")
        montrer()
        w.after(3000, relire)

    def _fenetre_associer_blu(self, parent, relais, r, apres, attente):
        w = tk.Toplevel(parent)
        w.title("Associer un capteur Bluetooth")
        w.transient(parent)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        f.columnconfigure(1, weight=1)
        ttk.Label(f, text="Relais :").grid(row=0, column=0, sticky="w")
        cb = ttk.Combobox(f, values=[p["nom"] for p, _ in relais], state="readonly", width=34)
        cb.current(0)
        cb.grid(row=0, column=1, sticky="w", pady=3)
        b_chercher = ttk.Button(f, text="Chercher les capteurs (30 s)")
        b_chercher.grid(row=0, column=2, padx=(8, 0))
        aide = ttk.Label(f, foreground="gray", wraplength=580, justify="left", text=(
            "1. Choisis comme relais un Shelly proche du capteur.\n"
            "2. Mets le capteur en mode découverte : tiens son bouton plus de 10 secondes (il y "
            "reste une minute).\n3. Lance aussitôt la recherche.\n"
            "Ouvrir et fermer ne suffit pas pour qu'il soit trouvé. Si tu connais son adresse, "
            "tape-la ci-dessous : ni bouton ni recherche."))
        aide.grid(row=1, column=0, columnspan=3, sticky="w", pady=(2, 6))
        arbre = ttk.Treeview(f, columns=("mac", "modele", "signal", "etat"), show="headings",
                             height=5, selectmode="browse")
        colonnes_deplacables(arbre, "bluetooth_associer")
        for c, titre, largeur in (("mac", "Adresse", 140), ("modele", "Modèle", 270),
                                  ("signal", "Signal", 80), ("etat", "État", 110)):
            arbre.heading(c, text=titre)
            arbre.column(c, width=largeur)
        arbre.grid(row=2, column=0, columnspan=3, sticky="ew")
        ttk.Label(f, text="Adresse :").grid(row=3, column=0, sticky="w", pady=(8, 3))
        e_mac = ttk.Entry(f, width=24)
        e_mac.grid(row=3, column=1, sticky="w", pady=(8, 3))
        ttk.Label(f, text="Nom du capteur :").grid(row=4, column=0, sticky="w", padx=(0, 6))
        e_nom = ttk.Entry(f, width=34)
        e_nom.grid(row=4, column=1, sticky="w")
        vus = {}  # adresse -> annonce du capteur

        def connu(mac):
            return next((c for _, cs in relais for c in cs if c["mac"] == mac), None)

        def trouve(d):
            mac = adresse_blu(d.get("addr"))
            if not mac or not w.winfo_exists():
                return
            modele = d.get("local_name") or vus.get(mac, {}).get("local_name") or ""
            vus[mac] = dict(d, local_name=modele)
            texte = next((f"{modele} : {t}" for debut, (t, _) in MODELES_BLU.items()
                          if modele.upper().startswith(debut)), modele or "inconnu")
            valeurs = (mac, texte, f"{d.get('rssi')} dBm", "chiffré" if d.get("encrypted") else
                       "déjà associé" if connu(mac) else "")
            if arbre.exists(mac):
                arbre.item(mac, values=valeurs)
            else:
                arbre.insert("", "end", iid=mac, values=valeurs)
                if len(arbre.get_children()) == 1:
                    arbre.selection_set(mac)

        def choix(*_):
            if arbre.selection():
                mac = arbre.selection()[0]
                e_mac.delete(0, "end")
                e_mac.insert(0, mac)
                if not e_nom.get().strip() and connu(mac):
                    e_nom.insert(0, connu(mac)["nom"])

        arbre.bind("<<TreeviewSelect>>", choix)

        def fin(texte):
            if w.winfo_exists():
                b_chercher.state(["!disabled"])
                aide.configure(text=texte)

        def chercher():
            if self.occupe:
                return
            arbre.delete(*arbre.get_children())
            vus.clear()
            b_chercher.state(["disabled"])
            aide.configure(text="Recherche en cours pendant 30 s. Si ce n'est pas fait, tiens "
                                "maintenant le bouton du capteur plus de 10 secondes…")
            self._tache(self._chercher_blu, relais[cb.current()][0], r,
                        lambda d: self.ui(lambda: trouve(d)), lambda x: self.ui(lambda: fin(x)))

        def associer():
            mac, nom = adresse_blu(e_mac.get()), e_nom.get().strip()
            manque = (
                "Une opération est en cours : attends qu'elle se termine." if self.occupe else
                "Choisis un capteur trouvé, ou tape son adresse (ex. aa:bb:cc:dd:ee:ff)."
                if not mac else
                "Donne un nom au capteur (ex. Porte garage)." if not nom else
                "Ce capteur est chiffré : le programme ne sait pas encore donner sa clé au relais."
                if vus.get(mac, {}).get("encrypted") else "")
            if manque:
                messagebox.showinfo("Bluetooth", manque, parent=w)
                return
            p = relais[cb.current()][0]
            w.destroy()
            attente.configure(text=f"Association de « {nom} » à {p['nom']} en cours : cela peut "
                                   "prendre une minute, le capteur apparaîtra à la fin…")
            self._tache(self._associer_blu, p, mac, nom, vus.get(mac, {}).get("local_name") or "",
                        r, apres)

        b_chercher.configure(command=chercher)
        bas = ttk.Frame(f)
        bas.grid(row=5, column=0, columnspan=3, sticky="e", pady=(10, 0))
        ttk.Button(bas, text="Associer", command=associer).pack(side="left", padx=8)
        ttk.Button(bas, text="Annuler", command=w.destroy).pack(side="left")

    def _chercher_blu(self, p, r, trouve, fin, duree=30):
        """Le relais cherche les capteurs autour de lui et les annonce en MQTT."""
        dev, mq, vus = Shelly(p["ip"], self._mdp_de(p, r)), None, set()
        texte = "Recherche impossible (voir le journal) : tape l'adresse du capteur à la main."
        self.log(f"Bluetooth : recherche de capteurs autour de {p['nom']} ({duree} s)…")
        try:
            cf = dev.rpc("Mqtt.GetConfig")
            if not (cf.get("enable") and cf.get("rpc_ntf")
                    and dev.rpc("Mqtt.GetStatus").get("connected")):
                raise ErreurShelly(f"{p['nom']} n'est pas relié au serveur MQTT, ou ses "
                                   "notifications RPC sont coupées : recherche impossible")
            mq = _mqtt_formulaire(r)
            mq.abonner(cf["topic_prefix"] + "/events/rpc")
            dev.rpc("BTHome.StartDeviceDiscovery", {"duration": duree})
            finie = False
            for _, message in mq.messages(duree + 5):
                try:
                    evenements = (json.loads(message).get("params") or {}).get("events") or []
                except (ValueError, AttributeError):
                    continue
                for e in evenements:
                    d = e.get("device") or {}
                    if e.get("event") == "device_discovered" and d.get("addr"):
                        if d["addr"] not in vus:
                            self.log(f"  ✓ {d.get('local_name') or 'capteur'} {d['addr']}, "
                                     f"{d.get('rssi')} dBm")
                        vus.add(d["addr"])
                        trouve(d)
                    finie = finie or e.get("event") == "discovery_done"
                if finie:
                    break
            texte = (f"{len(vus)} capteur(s) trouvé(s) : choisis-en un, donne-lui un nom, puis "
                     "« Associer »." if vus else
                     "Aucun capteur trouvé. Il faut le mettre en mode découverte juste avant : "
                     "bouton tenu plus de 10 secondes, près du relais. Sinon, tape son adresse à "
                     "la main.")
            self.log(f"  recherche finie : {len(vus)} capteur(s)")
        finally:
            fin(texte)
            if mq:
                mq.fermer()

    def _associer_blu(self, p, mac, nom, modele, r, apres):
        self.log(f"Bluetooth : association de « {nom} » à {p['nom']}…")
        dev = Shelly(p["ip"], self._mdp_de(p, r))
        try:
            associer_capteur(dev, mac, nom, modele, self.log)
            self.log("  ✓ vérifié ; aucun redémarrage nécessaire")
        except Exception as e:
            self.prevenir("Bluetooth", f"Association incomplète avec {p['nom']} :\n{e}.\n\nTu peux "
                                       "recommencer : ce qui est déjà fait ne sera pas doublé.")
            raise
        finally:
            self._montrer_blu(dev, p, apres)

    def _retirer_blu(self, p, c, r, apres):
        self.log(f"Bluetooth : retrait de « {c['nom'] or c['mac']} » de {p['nom']}…")
        dev = Shelly(p["ip"], self._mdp_de(p, r))
        try:
            retirer_capteur(dev, c["mac"])
            self.log("  ✓ retiré (vérifié)")
        except Exception as e:
            self.prevenir("Bluetooth", f"Retrait incomplet sur {p['nom']} :\n{e}")
            raise
        finally:
            self._montrer_blu(dev, p, apres)

    def _montrer_blu(self, dev, p, apres):
        try:
            capteurs = capteurs_bluetooth(dev)
        except Exception as e:
            self.log(f"  ! {p['nom']} non relu : {e}")
            return
        self.ui(lambda: apres(p["cle"], capteurs))

    def _jeedom_blu(self, p, c, r, cle_api, parent):
        """Équipement jMQTT d'un capteur : cherche celui qui existe, puis ouvre la fenêtre."""
        dev = Shelly(p["ip"], self._mdp_de(p, r))
        cf = dev.rpc("Mqtt.GetConfig")
        if not (cf.get("enable") and cf.get("rpc_ntf")):
            raise ErreurShelly(f"{p['nom']} ne publie pas ses changements en MQTT (notifications "
                               "RPC) : Jeedom ne recevrait rien")
        capteurs = capteurs_bluetooth(dev)
        c = next((x for x in capteurs if x["mac"] == c["mac"]), None)
        if not c or not c["mesures"]:
            raise ErreurShelly("ce capteur n'a aucune mesure dans son relais : refais « Associer »")
        prefixe = cf["topic_prefix"]
        a = {"gen": p.get("gen"), "nom": c["nom"] or c["mac"], "prefixe": prefixe,
             "abonnement": prefixe + "/events/rpc", "icone": ""}
        cat = catalogue_capteur(prefixe, c)
        jd = Jeedom(cle_api)
        self.log(f"Lecture de Jeedom ({JEEDOM['hote']})…")
        try:
            eqs = jd.appel("eqLogic::byType", type="jMQTT")
        except ErreurShelly as e:
            if "autoris" in str(e) and self.session.get("jeedom"):
                self.session["jeedom"] = ""
                coffre_effacer("jeedom")
                self.log("  ! clé API de Jeedom refusée : elle sera redemandée")
            raise
        objets = {str(o["id"]): o["name"] for o in jd.appel("jeeObject::all")}
        conf = {e["id"]: e.get("configuration") or {} for e in eqs}
        # broker proposé en premier : celui des équipements Shelly déjà en place
        usage = [str(x.get("eqLogic")) for x in conf.values()
                 if (x.get("auto_add_topic") or "").startswith(prefixe.split("/")[0] + "/")]
        brokers = sorted((e for e in eqs if conf[e["id"]].get("type") == "broker"),
                         key=lambda b: -usage.count(str(b["id"])))
        # équipements des autres capteurs de ce relais : même topic, à ne pas confondre
        autres = [catalogue_capteur(prefixe, x) for x in capteurs if x["mac"] != c["mac"]]
        eq, choix, mieux = None, [("creer", e, None) for e in cat], -1
        for e in eqs:
            if (conf[e["id"]].get("auto_add_topic") or "").strip() == a["abonnement"]:
                complet = jd.appel("eqLogic::fullById", id=e["id"])
                cmds = complet.get("cmds") or []
                exactes, corriger, absentes = comparer_capteur(cat, cmds)
                if not exactes and not corriger or any(
                        len(comparer_capteur(x, cmds)[0]) > len(exactes) for x in autres):
                    continue
                if len(exactes) > mieux:
                    eq, mieux = complet, len(exactes)
                    choix = ([("corriger", x, y) for x, y in corriger]
                             + [("creer", x, None) for x, _ in absentes])
        self.ui(lambda: self._fenetre_jeedom_blu(parent, a, p, c, r, eq, choix, objets, brokers,
                                                 eqs, cle_api))

    def _fenetre_jeedom_blu(self, parent, a, p, c, r, eq, choix, objets, brokers, eqs,
                            cle_api):
        w = tk.Toplevel(parent if parent.winfo_exists() else self)
        w.title(f"Jeedom : {a['nom']}")
        w.transient(w.master)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        noms_cmds = ", ".join(e["nom"] for g, e, _ in choix if g == "creer")
        decalees = ", ".join(x["name"] for g, _, x in choix if g == "corriger")
        if eq:
            piece = objets.get(str(eq.get("object_id")), "aucune pièce")
            texte = (f"Ce capteur a déjà son équipement : « {eq['name']} » (n° {eq['id']}, "
                     f"{piece}).\n\n"
                     + (f"⚠ Ces commandes ne lisent plus la bonne mesure (le capteur a été retiré "
                        f"puis remis) : {decalees}. Elles seront corrigées sur place : même "
                        "numéro, même historique.\n" if decalees else "")
                     + (f"Commandes qui manquent, à ajouter : {noms_cmds}." if noms_cmds else "")
                     + ("" if choix else "Toutes ses commandes sont bonnes : rien à changer."))
        else:
            texte = (f"Nouvel équipement jMQTT, avec les commandes : {noms_cmds}.\n"
                     f"Topic : {a['abonnement']}")
        ttk.Label(f, text=texte, wraplength=480, justify="left").grid(
            row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        if not eq:
            e_nom = ttk.Entry(f, width=36)
            e_nom.insert(0, a["nom"])
            cb_obj = ttk.Combobox(f, values=sorted(objets.values(), key=str.casefold),
                                  state="readonly", width=33)
            cb_brk = ttk.Combobox(f, values=[f"{b['name']} (n° {b['id']})" for b in brokers],
                                  state="readonly", width=33)
            if brokers:
                cb_brk.current(0)
            for n, (titre, champ) in enumerate((("Nom :", e_nom), ("Pièce (objet parent) :",
                                                cb_obj), ("Broker :", cb_brk)), 1):
                ttk.Label(f, text=titre).grid(row=n, column=0, sticky="w", padx=(0, 6))
                champ.grid(row=n, column=1, sticky="w", pady=2)
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "Les valeurs des infos (ouverture, pile…) sont lues dans le relais et données à "
            "Jeedom : sinon il ne reçoit que les changements, et la pile resterait vide "
            "longtemps.")).grid(
            row=4, column=0, columnspan=2, sticky="w", pady=(8, 0))

        def envoyer():
            nom, obj_id, brk, manque = (eq or {}).get("name"), None, None, ""
            if self.occupe:
                manque = "Une opération est en cours : attends qu'elle se termine."
            elif not eq:
                nom = e_nom.get().strip()
                obj_id = next((i for i, n in objets.items() if n == cb_obj.get()), None)
                if not nom or not obj_id or cb_brk.current() < 0:
                    manque = "Il faut un nom, une pièce et un broker."
                elif any((x.get("name") or "").casefold() == nom.casefold()
                         and str(x.get("object_id")) == obj_id for x in eqs):
                    manque = f"« {nom} » existe déjà dans cette pièce : choisis un autre nom."
                else:
                    brk = brokers[cb_brk.current()]
            if manque:
                messagebox.showinfo("Jeedom", manque, parent=w)
                return
            w.destroy()
            self._tache(self._ecrire_jeedom_blu, a, p, c, r, eq, nom, obj_id, brk, choix,
                        cle_api)

        bas = ttk.Frame(f)
        bas.grid(row=5, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(bas, command=envoyer, text="Créer dans Jeedom" if not eq else
                   "Corriger l'équipement" if choix else
                   "Actualiser les valeurs des infos dans Jeedom").pack(
            side="left", padx=8)
        ttk.Button(bas, text="Annuler", command=w.destroy).pack(side="left")

    def _ecrire_jeedom_blu(self, a, p, c, r, eq, nom, obj_id, brk, choix, cle_api):
        if choix:
            self._ecrire_jeedom(a, eq, nom, obj_id, brk, choix, cle_api)
            time.sleep(3)  # le temps que jMQTT s'abonne au topic
        dev = Shelly(p["ip"], self._mdp_de(p, r))
        c = next((x for x in capteurs_bluetooth(dev) if x["mac"] == c["mac"]), c)
        message = etat_capteur_mqtt(c)
        if not message:
            self.log("  · le capteur n'a encore rien envoyé : les valeurs arriveront à son "
                     "premier message")
            return
        mq = _mqtt_formulaire(r)
        try:
            mq.publier(a["abonnement"], message)
        finally:
            mq.fermer()
        self.log(f"  ✓ valeurs actuelles envoyées à Jeedom : {texte_mesures_blu(c)}")

    # ---- noms des appareils dans la Livebox ---------------------------------
    def noms_livebox(self):
        cibles = [(self.liste.set(c, "nom").strip(), p["ip"]) for c, p in self.prises.items()
                  if p["ssid"] is None]
        if not cibles:
            messagebox.showinfo("Shelly", "Lance d'abord « Scan du réseau ».")
            return
        mdp = self._secret_session(
            "livebox", "Livebox", "Mot de passe administrateur de la Livebox :",
            sans_redemander=True)
        if mdp:
            self._tache(self._lire_livebox, cibles, mdp)

    def _lire_livebox(self, cibles, mdp):
        self.log("Lecture des équipements de la Livebox…")
        box = self._connexion_box(mdp)
        try:
            equip = box.equipements()
            reseau = {"base": "192.168.1", "baux": box.baux_fixes() or {},
                      "plage": box.plage_dhcp(),
                      "occupees": {e["ip"]: (e["nom"], e["mac"], e["actif"]) for e in equip
                                   if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", e["ip"] or "")},
                      "systemes": {e["mac"]: e["systeme"] for e in equip if e["mac"]}}
        finally:
            box.fermer()
        charger_fabricants(self.log)
        par_mac = {e["mac"]: e for e in equip if e["mac"]}
        par_ip = {e["ip"]: e for e in equip if e["ip"]}
        noms = {e["ip"]: e["nom"] for e in equip if e.get("ip") and e.get("nom")}
        self.ui(lambda: (self.noms_box.update(noms), self._filtrer()))

        def mac_de(ip):
            try:
                return (lire_shelly(ip, 2).get("mac") or "").replace(":", "").upper()
            except Exception:
                return ""

        with ThreadPoolExecutor(16) as ex:
            macs = list(ex.map(mac_de, [ip for _, ip in cibles]))
        lignes, absents = [], []
        for (nom, ip), mac in zip(cibles, macs):
            e = par_mac.get(mac) or par_ip.get(ip)
            if not e:
                absents.append(nom)
            else:
                lignes.append((nom, e["nom"], ip, e["cle"], e["mac"] or mac, e.get("dhcp", "")))
        lignes.sort(key=lambda x: (x[0] == x[1], x[0].casefold() or x[1].casefold()))
        diff = sum(1 for x in lignes if x[0] and x[0] != x[1])
        self.log(f"  {len(equip)} équipement(s) dans la Livebox ; {len(lignes)} Shelly "
                 f"retrouvé(s), dont {diff} avec un nom différent.")
        if absents:
            self.log("  pas trouvés dans la Livebox : " + ", ".join(a or "(sans nom)"
                                                                   for a in absents))
        # les autres équipements de la box (Raspberry Pi, PC…), affichés sur demande
        vus = {x[4] for x in lignes}
        autres = sorted(((e["nom"], e["nom"], e["ip"], e["cle"], e["mac"], e.get("dhcp", ""))
                         for e in equip if e["mac"] and e["mac"] not in vus
                         and re.fullmatch(r"\d+\.\d+\.\d+\.\d+", e["ip"] or "")),
                        key=lambda x: x[1].casefold())
        n_shelly = len(lignes)
        lignes += autres
        if lignes:
            self.ui(lambda: self._fenetre_livebox(lignes, mdp, reseau, n_shelly))

    def _fenetre_livebox(self, lignes, mdp, reseau=None, n_shelly=None):
        w = tk.Toplevel(self)
        w.title("Livebox : noms et adresses IP réservées")
        w.transient(self)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        ttk.Label(f, text="Sélectionne les lignes (Ctrl+clic, Maj+clic) puis « Renommer » : le nom "
                          "est demandé pour chacune, pré-rempli avec le nom proposé.\n"
                          "Double clic : renommer cette ligne. Rien ne change sur les Shelly.",
                  justify="left").pack(anchor="w")
        reseau = reseau or {"base": "192.168.1", "baux": {}, "plage": (None, None),
                            "occupees": {}}
        plage = reseau.get("plage") or (None, None)
        if plage[0]:
            ttk.Label(f, foreground="gray", text=(
                f"Adresses distribuées automatiquement par la box : {plage[0]} à {plage[1]}. "
                "Une adresse réservée peut être dedans ou au-delà ; elle doit seulement être "
                "libre (vérifié : réservations, équipements connus de la box, ping).")).pack(
                anchor="w", pady=(4, 0))
        cols = ("nouveau", "livebox", "shelly", "dhcp", "ip", "reservee", "fabricant", "systeme")
        zone = ttk.Frame(f)
        zone.pack(fill="both", expand=True, pady=6)
        # Hauteur : toutes les lignes si possible, sans dépasser l'écran (marge pour le reste)
        haut_ligne = int(ttk.Style().lookup("Treeview", "rowheight") or 0) or (
            tkfont.nametofont("TkDefaultFont").metrics("linespace") + 6)
        max_lignes = max(8, (self.winfo_screenheight() - 280) // haut_ligne)
        arbre = ttk.Treeview(zone, columns=cols, show="headings",
                             height=min(n_shelly if n_shelly is not None else len(lignes),
                                        max_lignes), selectmode="extended")
        colonnes_deplacables(arbre, "livebox")
        selection_clavier(arbre)
        lier_adresses(arbre, "ip")
        titres = dict(zip(cols, ("Nom proposé", "Nom actuel (Livebox)",
                                 "Nom de l'appareil", "Nom réseau (remplace l'IP)", "Adresse IP",
                                 "IP réservée", "Fabricant", "Système")))
        tri = {"col": None, "desc": False}

        def cle_tri(i, c):
            v = arbre.set(i, c)
            if c in ("ip", "reservee"):
                return tuple(int(x) if x.isdigit() else 0 for x in v.split("."))
            return v.strip().casefold()

        def trier(c):
            tri["desc"] = tri["col"] == c and not tri["desc"]
            tri["col"] = c
            for n, i in enumerate(sorted(arbre.get_children(), key=lambda i: cle_tri(i, c),
                                         reverse=tri["desc"])):
                arbre.move(i, "", n)
            for k, texte in titres.items():
                arbre.heading(k, text=texte + ((" ▼" if tri["desc"] else " ▲") if k == c else ""))

        for c, larg in zip(cols, (180, 180, 150, 190, 100, 110, 150, 170)):
            arbre.heading(c, text=titres[c], command=lambda c=c: trier(c))
            arbre.column(c, width=larg)
        defil = ttk.Scrollbar(zone, orient="vertical", command=arbre.yview)
        arbre.configure(yscrollcommand=defil.set)
        defil.pack(side="right", fill="y")
        arbre.pack(side="left", fill="both", expand=True)
        def texte_reservee(mac, ip):
            r = reseau["baux"].get(mac)
            return "—" if not r else (r if r == ip else f"{r} (≠ actuelle)")

        n_shelly = len(lignes) if n_shelly is None else n_shelly

        def inserer(i):
            nom, ancien, ip, _, mac, dhcp = lignes[i]
            arbre.insert("", "end", iid=str(i), values=(nom or ancien, ancien, nom, dhcp, ip,
                                                        texte_reservee(mac, ip), fabricant(mac),
                                                        reseau.get("systemes", {}).get(mac, "")))

        for i in range(n_shelly):
            inserer(i)
        v_tous = tk.BooleanVar(value=False)

        def basculer_tous():
            for i in range(n_shelly, len(lignes)):
                if v_tous.get() and not arbre.exists(str(i)):
                    inserer(i)
                elif not v_tous.get() and arbre.exists(str(i)):
                    arbre.delete(str(i))
            arbre.configure(height=min(len(arbre.get_children()), max_lignes))

        if len(lignes) > n_shelly:
            ttk.Checkbutton(f, variable=v_tous, command=basculer_tous,
                            text=f"Tous les équipements de la box (+ {len(lignes) - n_shelly} : "
                                 "Raspberry Pi, PC, répéteurs…)").pack(anchor="w", before=zone)

        def relu(noms, baux=None):
            """Après une action : noms et réservations relus dans la Livebox."""
            if not w.winfo_exists():
                return
            if baux is not None:
                reseau["baux"] = baux
            for i in arbre.get_children():
                cle, mac = lignes[int(i)][3], lignes[int(i)][4]
                if cle in noms:
                    arbre.set(i, "livebox", noms[cle])
                arbre.set(i, "reservee", texte_reservee(mac, arbre.set(i, "ip")))
            arbre.selection_set(())

        def reserver():
            if self.occupe:
                messagebox.showinfo("Livebox", "Une opération est en cours : attends qu'elle se "
                                               "termine.", parent=w)
                return
            sel = list(arbre.selection())
            if not sel:
                messagebox.showinfo("Livebox", "Sélectionne d'abord une ou plusieurs lignes.",
                                    parent=w)
                return
            choix, pris = [], set()
            for i in sel:
                arbre.see(i)
                nom, ip, mac = arbre.set(i, "livebox"), arbre.set(i, "ip"), lignes[int(i)][4]
                if not mac:
                    self.log(f"Livebox : {nom or ip} : adresse MAC inconnue, pas de réservation")
                    continue
                propose = reseau["baux"].get(mac) or ip
                texte = f"Adresse IP à réserver pour {nom or ip} (actuelle : {ip}) :"
                while True:
                    voulu = simpledialog.askstring("Livebox", texte, initialvalue=propose,
                                                   parent=w)
                    if voulu is None or not voulu.strip():
                        voulu = None
                        break
                    voulu = voulu.strip()
                    pb = ("choisie pour un autre appareil juste avant" if voulu in pris
                          else probleme_adresse(voulu, mac, reseau))
                    if pb is None:
                        break
                    libre = adresse_libre(dict(reseau, baux={**reseau["baux"],
                                                             **{f"_{x}": x for x in pris}}), mac)
                    texte = (f"{voulu} : {pb}.\n\nAutre adresse pour {nom or ip}"
                             + (f" (libre : {libre})" if libre else "") + " :")
                    propose = libre or voulu
                if voulu is None or reseau["baux"].get(mac) == voulu:
                    continue
                if voulu != ip and not messagebox.askyesno(
                        "Livebox", f"{nom or ip} : réserver {voulu}, différente de son adresse "
                                   f"actuelle ({ip}) ?\n\nIl ne la prendra qu'à son prochain "
                                   "redémarrage (ou renouvellement de l'adresse, au plus 24 h). "
                                   "Avec MQTT, Jeedom ne voit pas la différence ; vérifie qu'aucun "
                                   "scénario, script ou action n'utilise l'ancienne adresse (le "
                                   "diagnostic signale les adresses écrites en dur).",
                        parent=w):
                    continue
                pris.add(voulu)
                choix.append((nom or ip, mac, voulu, ip))
            if choix:
                self._tache(self._reserver_livebox, choix, mdp, relu)
            else:
                self.log("Livebox : aucune réservation à faire.")

        def liberer():
            sel = [i for i in arbre.selection() if reseau["baux"].get(lignes[int(i)][4])]
            if self.occupe or not sel:
                messagebox.showinfo("Livebox", "Sélectionne des lignes qui ont une adresse "
                                               "réservée.", parent=w)
                return
            choix = [(arbre.set(i, "livebox") or arbre.set(i, "ip"), lignes[int(i)][4],
                      reseau["baux"][lignes[int(i)][4]]) for i in sel]
            if messagebox.askyesno("Livebox", "Retirer la réservation de :\n\n" + "\n".join(
                    f"{n} ({r})" for n, _, r in choix[:15]) + "\n\nAttention : la box efface aussi "
                    "leur bail en cours (elle ne leur connaît plus d'adresse). Redémarre-les "
                    "ensuite (débrancher, rebrancher) pour qu'elle leur en redonne une.",
                    parent=w):
                self._tache(self._liberer_livebox, choix, mdp, relu)

        def renommer(lignes_choisies=None):
            if self.occupe:
                messagebox.showinfo("Livebox", "Une opération est en cours : attends qu'elle se "
                                               "termine.", parent=w)
                return
            sel = lignes_choisies or list(arbre.selection())
            if not sel:
                messagebox.showinfo("Livebox", "Sélectionne d'abord une ou plusieurs lignes.",
                                    parent=w)
                return
            choix = []
            for i in sel:
                arbre.see(i)
                nouveau = simpledialog.askstring(
                    "Livebox", f"Nom dans la Livebox pour {arbre.set(i, 'ip')} "
                               f"(actuellement « {arbre.set(i, 'livebox') or 'sans nom'} ») :",
                    initialvalue=arbre.set(i, "nouveau"), parent=w)
                if nouveau is None or not nouveau.strip():
                    continue
                arbre.set(i, "nouveau", nouveau.strip())
                if nouveau.strip() != arbre.set(i, "livebox"):
                    choix.append((nouveau.strip(), arbre.set(i, "livebox"), arbre.set(i, "ip"),
                                  lignes[int(i)][3]))
            if choix:
                self._tache(self._renommer_livebox, choix, mdp, relu)
            else:
                self.log("Livebox : rien à renommer (noms identiques ou annulés).")

        def double_clic(evenement):
            i = arbre.identify_row(evenement.y)
            if i:
                arbre.selection_set(i)
                renommer([i])

        arbre.bind("<Double-1>", double_clic)

        menu_copie = tk.Menu(w, tearoff=0)

        def clic_droit(evenement):
            i = arbre.identify_row(evenement.y)
            if not i:
                return
            arbre.selection_set(i)
            menu_copie.delete(0, "end")
            for texte, val in (("Copier le nom réseau", arbre.set(i, "dhcp")),
                               ("Copier l'adresse IP", arbre.set(i, "ip"))):
                menu_copie.add_command(
                    label=texte + (f" : {val}" if val else " (inconnu)"),
                    state="normal" if val else "disabled",
                    command=lambda v=val: (self.clipboard_clear(), self.clipboard_append(v)))
            menu_copie.tk_popup(evenement.x_root, evenement.y_root)

        arbre.bind("<Button-3>", clic_droit)

        bas = ttk.Frame(f)
        bas.pack(fill="x")
        ttk.Button(bas, text="Renommer la sélection dans la Livebox…",
                   command=renommer).pack(side="left")
        ttk.Button(bas, text="Réserver une adresse IP…",
                   command=reserver).pack(side="left", padx=(10, 0))
        ttk.Button(bas, text="Retirer la réservation…",
                   command=liberer).pack(side="left", padx=(10, 0))
        ttk.Button(bas, text="Fermer", command=w.destroy).pack(side="right")

    def _reserver_livebox(self, choix, mdp, relu):
        self.log(f"Réservation de {len(choix)} adresse(s) IP dans la Livebox…")
        box, echecs, relancer = self._connexion_box(mdp), [], []
        try:
            for nom, mac, ip, actuelle in choix:
                try:
                    deja = (box.baux_fixes() or {}).get(mac)
                    box.reserver(mac, ip)
                    self.log(f"  ✓ {nom} : {ip} réservée"
                             + (f" (à la place de {deja})" if deja else "")
                             + ("" if ip == actuelle and not deja else
                                " ; redémarre l'appareil pour qu'il la prenne (la box a pu "
                                "effacer son bail en cours)"))
                    if ip != actuelle or deja:
                        relancer.append(f"{nom} ({ip})")
                except ErreurShelly as e:
                    self.log(f"  ✗ {nom} : {e}")
                    echecs.append(f"{nom} : {e}")
            baux = box.baux_fixes()
            self.ui(lambda: self._baux_lus(baux))
            self.ui(lambda: relu({}, baux))
            self._bilan_box(echecs, relancer)
        finally:
            box.fermer()

    def _liberer_livebox(self, choix, mdp, relu):
        self.log(f"Retrait de {len(choix)} réservation(s) dans la Livebox…")
        box, echecs, relancer = self._connexion_box(mdp), [], []
        try:
            for nom, mac, ip in choix:
                try:
                    box.liberer(mac)
                    self.log(f"  ✓ {nom} : réservation de {ip} retirée ; la box a aussi effacé "
                             "son bail : redémarre-le pour qu'elle lui redonne une adresse")
                    relancer.append(nom)
                except ErreurShelly as e:
                    self.log(f"  ✗ {nom} : {e}")
                    echecs.append(f"{nom} : {e}")
            baux = box.baux_fixes()
            self.ui(lambda: self._baux_lus(baux))
            self.ui(lambda: relu({}, baux))
            self._bilan_box(echecs, relancer)
        finally:
            box.fermer()

    def _bilan_box(self, echecs, relancer=()):
        """Fenêtre d'avertissement : ce que la Livebox a refusé, et qui redémarrer."""
        parties = []
        if echecs:
            parties.append("La Livebox n'a pas fait ces changements :\n" + "\n".join(echecs[:15]))
        if relancer:
            parties.append("À redémarrer maintenant, pour prendre leur adresse :\n"
                           + "\n".join(relancer[:15]) + ("\n…" if len(relancer) > 15 else ""))
        if parties:
            self.prevenir("Livebox", "\n\n".join(parties))

    def _renommer_livebox(self, choix, mdp, relu=None):
        self.log(f"Renommage de {len(choix)} équipement(s) dans la Livebox…")
        box, echecs = self._connexion_box(mdp), []
        try:
            reste = list(choix)
            while reste:
                # d'abord ceux dont le nouveau nom n'est pas porté par un autre à renommer
                pris = {a.casefold(): c for _, a, _, c in reste}
                i = next((i for i, (n, _, _, c) in enumerate(reste)
                          if pris.get(n.casefold(), c) == c), 0)
                nom, ancien, ip, cle = reste.pop(i)
                try:
                    mis = self._renommer_box(box, cle, nom)
                    self.log(f"  ✓ {ancien or '(sans nom)'} → {mis} ({ip}), vérifié" if mis else
                             f"  · {ancien or '(sans nom)'} ({ip}) : nom inchangé")
                except ErreurShelly as e:
                    self.log(f"  ✗ {nom} ({ip}) : {e}")
                    echecs.append(f"{nom} ({ip}) : {e}")
            noms = {e["cle"]: e["nom"] for e in box.equipements()}
            if relu:
                self.ui(lambda: relu(noms))  # la fenêtre reste ouverte, à jour
            self.ui(self._lancer_noms_box)  # tableau principal (noms, points d'accès)
            self._bilan_box(echecs)
        finally:
            box.fermer()

    def ajouter_ip(self):
        ip = simpledialog.askstring("Shelly", "Adresse IP de l'appareil :", parent=self)
        if ip:
            self._tache(self._ajouter_ip, ip.strip())

    def _ajouter_ip(self, ip):
        try:
            d = lire_shelly(ip, 3)
        except Exception:
            self.log(f"✗ {ip} : aucune Shelly ne répond à cette adresse (appareil éteint, "
                     "adresse fausse, ou autre chose qu'une Shelly).")
            return
        if not isinstance(d, dict) or "mac" not in d or not ("gen" in d or "type" in d):
            self.log(f"✗ {ip} : cet appareil répond, mais ce n'est pas une Shelly.")
            return
        self.ui(lambda: self._ajouter_ligne(ip, d))
        self.log(f"Appareil {d.get('id') or d.get('mac')} ajouté ({ip}).")

    # ---- lecture ---------------------------------------------------------
    @shelly_seulement
    def lire(self):
        cle, p = self._selection()
        if p:
            r = self._formulaire()
            self._tache(self._lire, p, self._mdp_de(p, r))

    def _lire(self, p, mdp, sauver=True):
        if p["ssid"]:
            self.log("Un appareil neuf a la configuration d'usine : rien à lire.")
            return
        if p.get("gen") == 1:
            dev1 = Shelly1(p["ip"], mdp)
            cfg = lire_config_gen1(dev1)
            modele = extraire_modele_gen1(dev1)
            u = dev1.get("/status").get("update") or {}
            maj = version_courte(u.get("new_version")) if u.get("has_update") else None
        else:
            dev = Shelly(p["ip"], mdp)
            cfg = lire_config(dev)
            modele = extraire_modele(dev)
            st = dev.rpc("Sys.GetStatus")
            maj = (st.get("available_updates") or {}).get("stable", {}).get("version")
        if sauver:
            self._sauvegarder(p, mdp, cfg)

        def remplir():
            self._sans_suivi(lambda: (self.v["bouton"].set(INCHANGE),
                                      self.v["auto_off"].set("")))
            self._remplir(cfg)
            self.sortie_de = p.get("cle", self.sortie_de)
            # valeurs de l'appareil lui-même : rien à lui envoyer tant qu'on ne coche pas
            self.modele = modele
            self._cocher(self.lignes, False)
            self._oublier_neuf()
            self._montrer_reglages()
            self._origine_formulaire(f"lus sur {cfg['nom'] or p['ip']}", p.get("cle"),
                                     lue=True)
            self.donneur = (p.get("cle"), cfg["nom"] or p["ip"])
            self._maj_jeedom()

        self.ui(remplir)
        self.log(f"Configuration de {cfg['nom'] or p['ip']} relue."
                 + (f" Mise à jour disponible : {maj}." if maj else ""))

    def _remplir(self, cfg):
        self._calme += 1  # rempli par le programme : pas « modifié »
        try:
            for k, val in cfg.items():
                if k == "demarrage":
                    texte = {v: t for t, v in ETATS_DEMARRAGE.items()}.get(val, "Éteinte")
                    self.v["demarrage"].set(texte)
                else:
                    self.v[k].set(val)
        finally:
            self._calme -= 1

    # ---- origine du formulaire (« donneur ») ---------------------------------
    # pas des valeurs lues sur l'appareil : les changer ne rend pas le formulaire « modifié »
    NON_SUIVIS = ("memo_mdp", "mdp", "ancien_mdp", "mqtt_mdp", "wifi_mdp", *LIGNES_ACTIONS,
                  *LIGNES_JEEDOM, "dns")

    def _suivre_formulaire(self):
        """Titre du formulaire : d'où viennent ses valeurs, et s'il a été modifié à la main."""
        self.origine, self.modifie = "valeurs mémorisées", False
        for k, var in self.v.items():
            if k not in self.NON_SUIVIS:
                var.trace_add("write", self._formulaire_modifie)
        # une valeur changée à la main est cochée d'office ; pas les mots de passe, souvent
        # tapés seulement pour se connecter (« ancien mot de passe » : c'est pour le changer)
        for ligne, champs in (*LIGNES_VALEURS.items(), *((k, (k,)) for k in (*LIGNES_JEEDOM, "dns"))):
            for k in champs:
                if k not in ("mdp", "mqtt_mdp", "wifi_mdp"):
                    self.v[k].trace_add("write", lambda *_, x=ligne: (
                        None if self._calme else self.lignes[x].set(True)))
        self.v["nom"].trace_add("write", self._maj_jeedom)
        self.lignes["nom"].trace_add("write", self._maj_jeedom)
        self._maj_titre_formulaire()

    def _maj_jeedom(self, *_):
        """Lignes « Jeedom » non cochées : valeurs de l'appareil sélectionné. Nom proposé : celui
        du Shelly (le nouveau si « Nom » est coché), même si l'équipement en a un autre."""
        sel = self.liste.selection()
        cle = sel[0] if len(sel) == 1 and sel[0] in self.prises else None
        self._maj_ligne_dns(cle)
        e = self.equip_jeedom.get(cle) or {}
        nom = "" if cle is None else (
            self.v["nom"].get().strip() if self.lignes["nom"].get() else "") or self.liste.set(
            cle, "nom")
        defaut = {"jeedom_nom": nom, "jeedom_piece": e.get("jeedom_piece", ""),
                  "jeedom_categorie": e.get("jeedom_categorie", ""),
                  "jeedom_visible": e.get("jeedom_visible", True)}
        # nom coché sans avoir été retouché : il suit aussi
        suit = self.v["jeedom_nom"].get() == self._nom_jeedom
        self._nom_jeedom = nom
        for k, v in defaut.items():
            if (not self.lignes[k].get() or (k == "jeedom_nom" and suit)) and self.v[k].get() != v:
                self._sans_suivi(lambda k=k, v=v: self.v[k].set(v))
        self.aide_jeedom.configure(text=(
            "" if cle is None and not sel else
            "Plusieurs appareils : le nom reste celui de chacun" if cle is None else
            f"dans Jeedom : « {e['jeedom_nom']} » (n° {e['id']}), pièce "
            f"{e['jeedom_piece'] or 'aucune'}" if e else
            "pas encore d'équipement dans Jeedom : coche la ligne ci-dessous pour le créer avec "
            "ce nom et cette pièce" if cle in self.equip_jeedom else
            "équipement pas encore lu dans Jeedom (menu « Relire Jeedom »)"))

    def _maj_ligne_dns(self, cle):
        """Ligne « Nom DNS » : celui de l'appareil sélectionné. Propre à un seul appareil : une
        saisie ne passe jamais au suivant."""
        if cle != self._cle_dns:
            self._cle_dns = cle
            self.lignes["dns"].set(False)
        v = self.dns.get(self._ip_dns(cle), "") if cle else ""
        if not self.lignes["dns"].get() and self.v["dns"].get() != v:
            self._sans_suivi(lambda: self.v["dns"].set(v))

    def _formulaire_modifie(self, *_):
        if self._calme or self.modifie:
            return
        self.modifie = True
        self._maj_titre_formulaire()

    def _origine_formulaire(self, texte, cle=None, lue=False):
        """cle : appareil d'où viennent les valeurs ; lue : formulaire rempli par une simple
        lecture (sélectionner un autre appareil peut alors le relire)."""
        self.origine, self.modifie = texte, False
        self.origine_cle, self.origine_lue = cle, lue
        self._maj_titre_formulaire()

    def _texte_origine(self):
        return self.origine + (", modifiés" if self.modifie else "")

    def _maj_titre_formulaire(self):
        texte = f"Réglages à envoyer — {self._texte_origine()}"
        sel = self.liste.selection() if hasattr(self, "liste") else ()
        autre = (self.origine_cle and len(sel) == 1 and sel[0] != self.origine_cle
                 and sel[0] in self.prises)
        if autre:
            nom = self.liste.set(sel[0], "nom") or self.prises[sel[0]]["ip"]
            texte += (f"\n⚠ pas ceux de {nom}, l'appareil sélectionné "
                      "(double clic pour le relire)")
        self.titre_formulaire.configure(text=texte, foreground="#c05000" if autre else "")

    def _selection_changee(self):
        """Un autre appareil sélectionné : relit sa configuration dans le formulaire, si le
        formulaire n'a été que lu (pas modifié, ni modèle, ni sauvegarde) ; sinon, le titre
        avertit que les valeurs ne sont pas les siennes."""
        self._maj_titre_formulaire()
        self._cases_appareil_neuf()
        self._maj_jeedom()
        if self._relecture:
            self.after_cancel(self._relecture)
            self._relecture = None
        sel = self.liste.selection()
        if (len(sel) != 1 or sel[0] == self.origine_cle or self.modifie
                or not self.origine_lue or self.restauration
                or self._coches() - set(LIGNES_ACTIONS)):  # cochés pour être envoyés ailleurs
            return
        p = self.prises.get(sel[0])
        if not p or p["ssid"] is not None:
            return

        def relire():
            self._relecture = None
            if self.occupe or self.liste.selection() != (sel[0],):
                return
            p_ = dict(self.prises[sel[0]], cle=sel[0])
            self._tache(self._lire, p_, self._mdp_de(p_, self._formulaire()), False)

        self._relecture = self.after(400, relire)  # pas à chaque ligne survolée au clavier

    def _cocher_neuf(self):
        """Coche en plus tout ce qu'il faut à un appareil neuf ; les cases d'avant sont
        retenues pour un appareil installé."""
        self._coches_avant = self._coches()
        # pas le bouton ni l'arrêt automatique : ceux du modèle ne se recopient que si on les
        # coche soi-même
        self._cocher([k for k in LIGNES_VALEURS if k not in ("bouton", "auto_off")]
                     + ["couper_ap", "maj"], True)
        if self.session.get("livebox"):
            self._cocher(["nom_livebox"], True)
        self.avis_neuf.pack(anchor="w", pady=(0, 4), before=self.zone_formulaire)

    def _oublier_neuf(self):
        self._coches_avant = None
        self.avis_neuf.pack_forget()

    def _cases_appareil_neuf(self):
        """Appareil neuf sélectionné : tout ce qu'il lui faut est coché d'office ; les cases
        d'avant reviennent quand on en sélectionne un autre."""
        sel = self.liste.selection()
        neuf = len(sel) == 1 and (self.prises.get(sel[0]) or {}).get("ssid") is not None
        if neuf and self._coches_avant is None:
            self._cocher_neuf()
            self.log("· appareil neuf : mots de passe, Wi-Fi, MQTT… cochés d'office, décoche ce "
                     "dont tu ne veux pas")
        elif not neuf and self._coches_avant is not None:
            avant = self._coches_avant
            self._oublier_neuf()
            for k in self.lignes:
                self._cocher([k], k in avant)

    def _sans_suivi(self, fonction):
        """Exécute fonction (dans Tk) sans marquer le formulaire comme modifié."""
        self._calme += 1
        try:
            return fonction()
        finally:
            self._calme -= 1

    # ---- commandes par MQTT -----------------------------------------------
    def _acces_mqtt(self, p, r):
        """Réglages MQTT lus sur l'appareil (Gen1 ou Gen2+)."""
        mdp = self._mdp_de(p, r)
        if p.get("gen") == 1:
            se = Shelly1(p["ip"], mdp).get("/settings")
            m = se.get("mqtt") or {}
            hote_id = (se.get("device") or {}).get("hostname", "")
            a = {"gen": 1, "nom": se.get("name") or hote_id, "enable": m.get("enable"),
                 "serveur": m.get("server") or "", "user": m.get("user") or "",
                 "prefixe": f"shellies/{m.get('id') or hote_id}", "controle": True,
                 "options": f"retain {'oui' if m.get('retain') else 'non'}, état republié "
                            f"toutes les {m.get('update_period', '?')} s"}
        else:
            dev = Shelly(p["ip"], mdp)
            info = dev.rpc("Shelly.GetDeviceInfo")
            mq = dev.rpc("MQTT.GetConfig")
            a = {"gen": 2, "nom": info.get("name") or info["id"], "enable": mq.get("enable"),
                 "serveur": mq.get("server") or "", "user": mq.get("user") or "",
                 "prefixe": mq.get("topic_prefix") or info["id"],
                 "controle": mq.get("enable_control", True),
                 "options": "notifications RPC (events/rpc) "
                            f"{'oui' if mq.get('rpc_ntf') else 'NON'}, notifications d'état "
                            f"(status/…) {'oui' if mq.get('status_ntf') else 'NON'}, commandes "
                            f"{'oui' if mq.get('enable_control', True) else 'NON'}"}
        s = a["serveur"]
        hote, _, port = s.rpartition(":") if ":" in s else (s, "", "1883")
        a.update(hote=hote, port=port or 1883, user=a["user"] or r["mqtt_user"])
        return a

    @shelly_seulement
    def commander(self, action):
        cle, p = self._selection()
        if not p:
            return
        if p["ssid"] is not None:
            messagebox.showinfo("Shelly", "Cet appareil n'est pas encore installé : "
                                          "configure-le d'abord.")
            return
        canal = self._canal(cle) or {"type": "switch", "id": 0}
        self._tache(self._commander, cle, p, self._formulaire(), canal, action)

    def _commander(self, cle, p, r, canal, action):
        a = self._acces_mqtt(p, r)
        volet = canal["type"] == "cover"
        self.log(f"Commande MQTT de {a['nom']} ({p['ip']}), "
                 f"{'volet' if volet else 'sortie'} {canal['id'] + 1} :")
        if not a["enable"]:
            raise ErreurShelly("MQTT est désactivé sur cet appareil.")
        if not a["controle"]:
            self.log("  ! la commande par MQTT est désactivée sur l'appareil "
                     "(« enable_control ») : il ignorera l'ordre")
        if a["user"] and not r["mqtt_mdp"]:
            self.log("  ! mot de passe MQTT vide dans le formulaire : le serveur risque de refuser")
        rep = piloter_par_mqtt(a, r["mqtt_mdp"], canal, action, self.log)
        gen, source, lu = a["gen"], "confirmé par MQTT", None
        if rep is None:  # pas de réponse : on relit l'état par HTTP
            time.sleep(1)
            canaux, _, _ = etat_appareil(p, self._mdp_de(p, r))
            lu = next((c for c in canaux
                       if c["type"] == canal["type"] and c["id"] == canal["id"]), None)
            source = "relu par HTTP"
        if not volet:
            if rep is not None:
                allumee = rep == "on" if gen == 1 else bool(rep.get("output"))
            else:
                allumee = bool(lu and lu["on"])
            texte, ok = ("allumée" if allumee else "éteinte"), allumee == (action == "haut")
        elif rep is not None:
            etat = rep if gen == 1 else rep.get("state", "?")
            attendus = {1: {"haut": ("open",), "bas": ("close",), "stop": ("stop",)},
                        2: {"haut": ("opening", "open"), "bas": ("closing", "closed"),
                            "stop": ("stopped", "open", "closed")}}[gen][action]
            noms = {"open": "en ouverture" if gen == 1 else "ouvert", "close": "en fermeture",
                    "stop": "arrêté", "opening": "en ouverture", "closing": "en fermeture",
                    "stopped": "arrêté", "closed": "fermé"}
            texte, ok = "volet " + noms.get(etat, etat), etat in attendus
        else:
            texte = texte_sortie(lu) if lu else "état inconnu"
            ok = bool(lu) and {"haut": lu["mouv"] == "monte", "bas": lu["mouv"] == "descend",
                               "stop": not lu["mouv"]}[action]
        self.log(f"  {'✓' if ok else '✗'} {texte} ({source})")
        self._sonder_un(cle, p, self._mdp_de(p, r))

    @shelly_seulement
    def ecouter_mqtt(self):
        cle, p = self._selection()
        if p:
            self._tache(self._ecouter_mqtt, p, self._formulaire())

    def _ecouter_mqtt(self, p, r):
        a = self._acces_mqtt(p, r)
        self.log(f"Écoute de {a['prefixe']}/# pendant 15 s (actionne l'appareil pour voir "
                 "passer les messages)…")
        self.log(f"  options de l'appareil : {a['options']}")
        if not a["enable"]:
            self.log("  ! MQTT est désactivé sur cet appareil : il ne publiera rien")
        client = MQTTSimple(a["hote"], a["port"], a["user"], r["mqtt_mdp"])
        n = 0
        try:
            client.abonner(f"{a['prefixe']}/#")
            for topic, message in client.messages(15):
                n += 1
                self.log(f"  {time.strftime('%H:%M:%S')}  {topic}")
                self.log(f"      {message[:400]}{'…' if len(message) > 400 else ''}")
        finally:
            client.fermer()
        self.log(f"Fin de l'écoute : {n} message(s) reçu(s).")

    # ---- aide pour Jeedom (jMQTT) ----------------------------------------
    # ---- mise à jour du firmware -----------------------------------------
    @shelly_seulement
    def mettre_a_jour(self):
        cles = self.liste.selection()
        if not cles:
            messagebox.showinfo("Shelly", "Sélectionne d'abord un ou plusieurs appareils "
                                          "(Ctrl+clic).")
            return
        cibles = [(c, self.prises[c]) for c in cles
                  if self.prises[c]["ssid"] is None and c not in self.en_maj]
        if not cibles:
            messagebox.showinfo("Shelly", "Rien à lancer : mise à jour déjà en cours, ou appareil "
                                          "neuf (mise à jour pendant sa configuration).")
            return
        self._tache(self._mettre_a_jour, cibles, self._formulaire())

    def _mettre_a_jour(self, cibles, r):
        lancees, mdps = [], {}
        for cle, p in cibles:
            mdp = mdps[cle] = self._mdp_de(p, r)
            try:
                if p.get("gen") == 1:
                    dev1 = Shelly1(p["ip"], mdp)
                    se = dev1.get("/settings")
                    nom = se.get("name") or (se.get("device") or {}).get("hostname", p["ip"])
                    try:
                        dev1.get("/ota/check")  # demande à l'appareil de chercher
                        time.sleep(3)
                    except ErreurShelly:
                        pass
                    u = dev1.get("/status").get("update") or {}
                    actuelle = version_courte(u.get("old_version")) or self.fw.get(cle, "?")
                    if not u.get("has_update"):
                        self.log(f"✓ {nom} : déjà à jour ({actuelle})")
                        continue
                    cible = u.get("new_version", "")
                    rep_ota = dev1.get("/ota?update=true")
                    if (rep_ota or {}).get("status") not in ("updating", "pending", None):
                        self.log(f"  réponse de {nom} : {rep_ota}")
                else:
                    dev = Shelly(p["ip"], mdp)
                    info = dev.rpc("Shelly.GetDeviceInfo")
                    nom, actuelle = info.get("name") or info["id"], info.get("ver")
                    dispo = dev.rpc("Shelly.CheckForUpdate", timeout=20)
                    if "stable" not in dispo:
                        self.log(f"✓ {nom} : déjà à jour ({actuelle})")
                        continue
                    cible = dispo["stable"].get("version", "?")
                    dev.rpc("Shelly.Update", {"stage": "stable"})
                self.log(f"… {nom} : mise à jour {actuelle} → {version_courte(cible)} lancée")
                lancees.append((cle, p["ip"], nom, cible))
            except ErreurShelly as e:
                self.log(f"✗ {p['ip']} : {e}")
            except Exception:
                self.log(f"✗ {p['ip']} : ne répond pas")
        if not lancees:
            return []
        # L'attente se fait en arrière-plan : les boutons restent utilisables
        for cle, _, _, cible in lancees:
            self.en_maj.add(cle)
            self.suivi_fw[cle] = f"→ {version_courte(cible)}…"
            self.ui(lambda c=cle: self._afficher_fw(c))
        self.log("  Attente du redémarrage en arrière-plan (1 à 3 min) : tu peux continuer.")
        cles = [x[0] for x in lancees]
        threading.Thread(target=self._suivre_maj, args=(lancees, mdps), daemon=True).start()
        return cles

    def _suivre_maj(self, lancees, mdps):
        debut, fin = time.time(), time.time() + 360
        vu_en_cours, forcees = set(), set()

        def terminer(cle, suivi):
            self.en_maj.discard(cle)
            self.suivi_fw[cle] = suivi
            self.ui(lambda: self._afficher_fw(cle))

        while lancees and time.time() < fin:
            time.sleep(5)
            for item in list(lancees):
                cle, ip, nom, cible = item
                try:
                    d = lire_shelly(ip, 2)
                except Exception:
                    vu_en_cours.add(cle)
                    continue  # en train de redémarrer
                ver = d.get("ver") or d.get("fw", "")
                if ver == cible:
                    self.log(f"✓ {nom} : firmware {version_courte(ver)} installé")
                    self.maj_dispo[cle] = None
                    self.fw[cle] = version_courte(ver)
                    terminer(cle, "✓")
                    lancees.remove(item)
                elif d.get("gen", 1) == 1:
                    # Gen1 : l'appareil dit lui-même s'il est en train de se mettre à jour
                    try:
                        etat = (Shelly1(ip, mdps.get(cle, "")).get("/status", 3).get("update") or {}).get(
                            "status")
                    except Exception:
                        continue
                    if etat == "updating":
                        vu_en_cours.add(cle)
                    elif etat in ("pending", "idle") and (
                            cle in vu_en_cours or time.time() - debut > 20):
                        genre = (self.prises.get(cle) or {}).get("type")
                        if cle not in forcees and genre:
                            self.log(f"! {nom} : la mise à jour normale a échoué, "
                                     "essai par l'archive shelly-tools…")
                            forcees.add(cle)
                            vu_en_cours.discard(cle)
                            if forcer_maj_gen1(ip, mdps.get(cle, ""), genre, version_courte(cible), self.log):
                                debut = time.time()
                                continue
                        self.log(f"✗ {nom} : la mise à jour a échoué, il est resté en "
                                 f"{version_courte(ver)}.")
                        terminer(cle, "✗")
                        lancees.remove(item)
        for cle, ip, nom, cible in lancees:
            self.log(f"! {nom} : pas encore en {version_courte(cible)} après 5 min. Relance "
                     "« Scan du réseau » un peu plus tard pour voir sa version.")
            terminer(cle, "?")

    # ---- vérification ----------------------------------------------------
    # ---- diagnostic (lectures seulement) -------------------------------------
    def diagnostic(self):
        # les autres équipements de la box sélectionnés sont laissés de côté : les contrôles
        # (firmware, MQTT, Jeedom, sauvegarde…) passent par l'API des Shelly
        sel = self.liste.selection()
        autres = [c for c in sel if c in self.autres]
        cles = [c for c in sel if c in self.prises] if sel else [
            c for c in self.liste.get_children() if c in self.prises]
        cibles = [(c, dict(self.prises[c])) for c in cles if self.prises[c]["ssid"] is None]
        if not cibles:
            messagebox.showinfo("Shelly", "Aucun Shelly installé à diagnostiquer dans la "
                                          "sélection." if sel else
                                "Aucun appareil installé à diagnostiquer : lance d'abord "
                                "« Scan du réseau ».")
            return
        if autres:
            self.log(f"Diagnostic : {len(autres)} équipement(s) qui ne sont pas des Shelly "
                     "laissé(s) de côté (" + ", ".join(
                         self.liste.set(c, "nom") or c for c in autres[:5])
                     + ("…" if len(autres) > 5 else "") + ")")
        # lancé tout de suite, avec la clé Jeedom et le mot de passe de la Livebox déjà connus
        # (une partie sans eux n'est pas testée) ; le test MQTT demande seulement à l'appareil
        # de republier son état, sans commande on / off
        cle_api, mdp_box = self.session["jeedom"], self.session["livebox"]
        if cle_api and not JEEDOM["hote"] and not self._demander_adresse_jeedom(self):
            cle_api = ""
        self._tache(self._diagnostic, cibles, self._formulaire(), cle_api, mdp_box, True)

    FAMILLES = ("Appareil", "Wi-Fi", "MQTT", "Jeedom", "Livebox", "Sauvegarde")

    def _diagnostic(self, cibles, r, cle_api, mdp_box, mqtt_actif):
        self.log(f"Diagnostic de {len(cibles)} appareil(s) (lectures seulement)…")
        contexte = {"r": r, "mqtt_actif": mqtt_actif, "sauvegardes": lire_sauvegardes()}
        if cle_api:
            try:
                jd = JeedomLecture(cle_api)
                eqs = jd.appel("eqLogic::byType", type="jMQTT")
                contexte["jeedom"] = {
                    "jd": jd, "eqs": eqs,
                    "objets": {str(o["id"]): o["name"] for o in jd.appel("jeeObject::all")},
                    "brokers": {str(e["id"]): e["name"] for e in eqs
                                if (e.get("configuration") or {}).get("type") == "broker"},
                    "usages": usages_jeedom(jd, self.log)}
            except ErreurShelly as e:
                contexte["jeedom_erreur"] = str(e)
                self.log(f"  ! Jeedom : {e}")
        if mdp_box:
            box = None
            try:
                box = self._connexion_box(mdp_box)
                contexte["livebox"] = {"equipements": {e["mac"]: e for e in box.equipements()}}
                try:
                    contexte["livebox"]["baux"] = box.baux_fixes()
                except ErreurShelly:
                    contexte["livebox"]["baux"] = None
            except ErreurShelly as e:
                contexte["livebox_erreur"] = str(e)
                self.log(f"  ! Livebox : {e}")
            except Exception:
                contexte["livebox_erreur"] = "Livebox injoignable"
            finally:
                if box:
                    box.fermer()
        resultats = []
        for cle, p in cibles:
            nom = self.liste.set(cle, "nom") or p["ip"]
            self.log(f"  {nom}…")
            try:
                res = self._diag_un(cle, p, contexte)
            except Exception as e:
                res = {"Appareil": [("err", f"diagnostic interrompu : {e}", "", None)]}
            resultats.append((cle, p, nom, res))
        n_err = sum(1 for _, _, _, res in resultats
                    if any(x[0] == "err" for l in res.values() for x in l))
        self.log(f"Diagnostic terminé : {len(resultats) - n_err} sans problème grave, "
                 f"{n_err} avec problème.")
        contexte["mdp_box"] = mdp_box  # gardé seulement le temps de la fenêtre (réparations)
        self.ui(lambda: self._fenetre_diagnostic(resultats, contexte))

    def _diag_un(self, cle, p, ctx):
        r = ctx["r"]
        res = {f: [] for f in self.FAMILLES}

        def note(famille, niveau, texte, conseil="", action=None):
            res[famille].append((niveau, texte, conseil, action))

        mdp = self._mdp_de(p, dict(r, ancien_mdp=""))
        gen1 = p.get("gen") == 1
        mac = mac_de(cle)
        # ---------- appareil (HTTP, lectures)
        try:
            if gen1:
                dev = Shelly1(p["ip"], mdp)
                se, st = dev.get("/settings"), dev.get("/status")
            else:
                dev = Shelly(p["ip"], mdp)
                info = dev.rpc("Shelly.GetDeviceInfo")
                cfg, st = dev.rpc("Shelly.GetConfig"), dev.rpc("Shelly.GetStatus")
        except ErreurShelly as e:
            if "mot de passe" in str(e).lower():
                note("Appareil", "err", "mot de passe refusé",
                     "→ Mots de passe › « Mot de passe des appareils sélectionnés… »",
                     ("Mot de passe…", "mdp"))
            else:
                note("Appareil", "err", str(e))
            return res
        except Exception:
            note("Appareil", "err", "ne répond pas", "→ vérifier l'alimentation, puis "
                                                      "« Scan du réseau »")
            return res
        note("Appareil", "ok", "répond ; mot de passe "
             + ("propre" if cle in self.mdp_propres else "commun") + " accepté")
        if gen1:
            nom = se.get("name") or (se.get("device") or {}).get("hostname", "")
            u = st.get("update") or {}
            if u.get("has_update"):
                note("Appareil", "warn", f"firmware : mise à jour disponible "
                     f"({version_courte(u.get('new_version'))})", "→ Mettre à jour le firmware",
                     ("Mettre à jour le firmware", "firmware"))
            else:
                note("Appareil", "ok", f"firmware à jour ({version_courte(se.get('fw'))})")
            uptime = st.get("uptime")
            temp, surchauffe = st.get("temperature"), st.get("overtemperature")
            erreurs = [f"sortie {i + 1} : surpuissance"
                       for i, x in enumerate(st.get("relays") or []) if x.get("overpower")]
            heure = bool(st.get("time"))
            cloud = (se.get("cloud") or {}).get("enabled")
        else:
            nom = info.get("name") or info["id"]
            sysst = st.get("sys") or {}
            dispo = (sysst.get("available_updates") or {}).get("stable")
            if dispo:
                note("Appareil", "warn", f"firmware : mise à jour disponible "
                     f"({dispo.get('version')})", "→ Mettre à jour le firmware",
                     ("Mettre à jour le firmware", "firmware"))
            else:
                note("Appareil", "ok", f"firmware à jour ({info.get('ver')})")
            uptime = sysst.get("uptime")
            temps = [(v.get("temperature") or {}).get("tC") for v in st.values()
                     if isinstance(v, dict) and isinstance(v.get("temperature"), dict)]
            temp = max((x for x in temps if x is not None), default=None)
            surchauffe = any("overtemp" in str(v.get("errors") or "") for v in st.values()
                             if isinstance(v, dict))
            erreurs = [f"{k} : {', '.join(v.get('errors'))}" for k, v in st.items()
                       if isinstance(v, dict) and v.get("errors")]
            heure = bool(sysst.get("time"))
            cloud = (cfg.get("cloud") or {}).get("enable")
            if sysst.get("restart_required"):
                note("Appareil", "warn", "attend un redémarrage pour appliquer des réglages",
                     "", ("Redémarrer…", "redemarrer"))
        # blancs au début ou à la fin : invisibles à l'écran, mais le nom n'est plus le même
        sorties = ([(f"sortie {i + 1}", x.get("name")) for i, x in enumerate(
                       (se.get("relays") or []) + (se.get("rollers") or []))] if gen1 else
                   [(k, v.get("name")) for k, v in cfg.items()
                    if k.startswith(("switch:", "cover:", "input:")) and isinstance(v, dict)])
        for quoi, valeur in [("nom", nom)] + [(f"nom ({k})", v) for k, v in sorties]:
            if blancs_en_trop(valeur):
                note("Appareil", "warn", f"{quoi} avec un blanc {blancs_en_trop(valeur)} : "
                     f"« {valeur} »", "→ relire sa configuration, retirer le blanc, puis "
                     "« Envoyer vers »", ("Relire (remplace le formulaire)", "lire"))
        if uptime is not None:
            note("Appareil", "warn" if uptime < 3600 else "ok",
                 f"allumé depuis {duree_courte(uptime)}"
                 + (" : redémarrage récent (coupure de courant, plantage ?)" if uptime < 3600
                    else ""))
        if temp is not None:
            note("Appareil", "err" if surchauffe else "warn" if temp >= 80 else "ok",
                 f"température interne {temp:.0f} °C" + (" : SURCHAUFFE" if surchauffe else ""))
        for e in erreurs:
            note("Appareil", "err", f"protection déclenchée : {e}")
        note("Appareil", "ok" if heure else "warn",
             "heure synchronisée" if heure else "heure non synchronisée (serveur de temps ?)")
        note("Appareil", "ok" if not cloud else "warn",
             "cloud Shelly désactivé" if not cloud else "cloud Shelly activé",
             "", ("Désactiver le cloud…", "cloud_off") if cloud else None)
        # ---------- Wi-Fi
        if gen1:
            w = st.get("wifi_sta") or {}
            ssid, rssi, ip_ok = w.get("ssid"), w.get("rssi"), w.get("connected")
            ap = (se.get("wifi_ap") or {}).get("enabled")
        else:
            w = st.get("wifi") or {}
            ssid, rssi, ip_ok = w.get("ssid"), w.get("rssi"), w.get("status") == "got ip"
            ap = ((cfg.get("wifi") or {}).get("ap") or {}).get("enable")
        note("Wi-Fi", "ok" if ip_ok else "err", f"connecté à {ssid or '?'}")
        if r["wifi_ssid"] and ssid != r["wifi_ssid"]:
            note("Wi-Fi", "warn", f"réseau attendu : {r['wifi_ssid']}")
        if rssi is not None:
            # un Shelly ne cherche un meilleur point d'accès que sous -80 dBm : jusque-là,
            # il juge lui-même le signal suffisant
            q = ("excellent" if rssi >= -55 else "bon" if rssi >= -67 else "suffisant"
                 if rssi >= -82 else "faible : risque de décrochage")
            note("Wi-Fi", "ok" if rssi >= -82 else "warn", f"signal {rssi} dBm ({q})",
                 "" if rssi >= -82 else "→ rapprocher la box ou un répéteur")
        bssid = None if gen1 else (w.get("bssid") or "").lower()
        if bssid:
            box = mac_passerelle()
            via = self.ap_bssid.get(bssid) or (
                   "la Livebox" if box and bssid[:14] == box[:14]
                   else "un répéteur" if box else "point d'accès")
            note("Wi-Fi", "info", f"via {via} ({bssid})")
        roam = (se.get("ap_roaming") if gen1
                else (cfg.get("wifi") or {}).get("roam"))
        if isinstance(roam, dict):
            actif = roam.get("enabled") if gen1 else (roam.get("interval") or 0) > 0
            seuil = roam.get("threshold") if gen1 else roam.get("rssi_thr")
            if not actif:
                note("Wi-Fi", "warn", "changement de point d'accès DÉSACTIVÉ : l'appareil "
                     "reste sur le même point d'accès même s'il en capte un bien meilleur",
                     "", ("L'activer à -70 dBm…", "roam70"))
            elif seuil is not None and seuil > -65:
                note("Wi-Fi", "warn", f"change de point d'accès sous {seuil} dBm : seuil "
                     "élevé, il risque de chercher souvent (brèves coupures)",
                     "", ("Le mettre à -70 dBm…", "roam70"))
            else:
                note("Wi-Fi", "ok", f"change de point d'accès sous {seuil} dBm")
        note("Wi-Fi", "warn" if ap else "ok", "Wi-Fi propre de l'appareil "
             + ("ENCORE ACTIF (accès possible sans passer par la box)" if ap else "coupé"),
             "", ("Couper son Wi-Fi propre…", "ap_off") if ap else None)
        # ---------- MQTT (configuration)
        if gen1:
            m = se.get("mqtt") or {}
            actif, serveur = m.get("enable"), m.get("server")
            connecte = (st.get("mqtt") or {}).get("connected")
            prefixe = f"shellies/{m.get('id') or (se.get('device') or {}).get('hostname', '')}"
        else:
            m = cfg.get("mqtt") or {}
            actif, serveur = m.get("enable"), m.get("server")
            connecte = (st.get("mqtt") or {}).get("connected")
            prefixe = m.get("topic_prefix") or info["id"]
        for quoi, champ, valeur in (
                ("identifiant", "mqtt_id", m.get("id")) if gen1 else
                ("préfixe des topics", "topic_prefix", m.get("topic_prefix")),
                ("serveur", "mqtt_server" if gen1 else "server", serveur),
                ("utilisateur", "mqtt_user" if gen1 else "user", m.get("user"))):
            if blancs_en_trop(valeur):
                note("MQTT", "warn" if actif else "info",
                     f"{quoi} avec un blanc {blancs_en_trop(valeur)} : « {valeur} »"
                     + ("" if actif else " (sans effet tant que MQTT est désactivé)"),
                     "", ("Retirer le blanc…", "mqtt_blancs", {champ: valeur.strip()}))
        if not actif:
            note("MQTT", "err" if r["mqtt_on"] else "info", "MQTT désactivé",
                 "→ relire sa configuration, vérifier le formulaire, puis « Envoyer vers »"
                 if r["mqtt_on"] else "", ("Relire (remplace le formulaire)", "lire") if r["mqtt_on"]
                 else None)
        else:
            note("MQTT", "ok" if connecte else "err",
                 f"{'connecté' if connecte else 'NON connecté'} à {serveur}",
                 "" if connecte else "→ vérifier serveur, utilisateur et mot de passe MQTT "
                                     "(à cocher dans la famille MQTT), puis « Envoyer vers »",
                 None if connecte else ("Relire (remplace le formulaire)", "lire"))
            if not connecte:
                note("MQTT", "info", "réglages corrects ? La connexion MQTT de l'appareil est "
                     "peut-être bloquée : un redémarrage la relance", "",
                     ("Redémarrer l'appareil…", "redemarrer_mqtt"))
            attendu = f"{r['mqtt_hote']}:{r['mqtt_port'] or 1883}" if r["mqtt_hote"] else None
            if attendu and serveur != attendu:
                note("MQTT", "warn", f"serveur différent du formulaire ({attendu})")
            note("MQTT", "info", f"topics : {prefixe}/…")
            if not gen1 and not m.get("rpc_ntf", True):
                note("MQTT", "warn", "notifications RPC désactivées : Jeedom ne reçoit pas "
                     "les changements (events/rpc)", "", ("Les activer…", "rpc_ntf"))
            doublons = [s.get("nom") or k for k, s in ctx["sauvegardes"].items()
                        if k != mac and prefixe_sauvegarde(s) == prefixe]
            if doublons:
                note("MQTT", "err", "MÊMES topics qu'un autre appareil : " + ", ".join(doublons),
                     "→ changer le nom ou le préfixe de l'un des deux, puis « Envoyer vers »",
                     ("Sélectionner l'appareil", "selectionner"))
            # ---------- MQTT de bout en bout (lectures seulement)
            if ctx["mqtt_actif"] and connecte:
                self._diag_mqtt(prefixe, 1 if gen1 else 2, r, note)
        # ---------- Jeedom
        self._diag_jeedom(nom, prefixe, gen1, p, mdp, ctx, note)
        # ---------- Livebox
        lb = ctx.get("livebox")
        if ctx.get("livebox_erreur"):
            note("Livebox", "warn", f"non lue : {ctx['livebox_erreur']}")
        elif lb is None:
            note("Livebox", "info", "non testée (mot de passe non donné)")
        else:
            e = lb["equipements"].get(mac)
            if not e:
                note("Livebox", "warn", "appareil inconnu de la Livebox")
            else:
                note("Livebox", "ok" if e["nom"] == nom else "warn",
                     f"nom dans la box : « {e['nom']} »"
                     + ("" if e["nom"] == nom else f" (appareil : « {nom} »)"),
                     "", None if e["nom"] == nom else
                     ("Renommer dans la box…", "box_nom", (e["cle"], nom)))
                note("Livebox", "ok" if e["ip"] == p["ip"] else "warn",
                     f"adresse IP dans la box : {e['ip'] or '?'}")
                baux = lb.get("baux")
                if baux is None:
                    note("Livebox", "info", "baux DHCP fixes non lus")
                elif mac in baux:
                    note("Livebox", "ok", f"adresse IP réservée ({baux[mac]})")
                else:
                    note("Livebox", "info", "adresse IP non réservée (sans importance avec "
                         "MQTT, sauf si un autre appareil l'appelle par son adresse : voir "
                         "« Adresses en dur »)")
        # ---------- configuration complète (lecture) : adresses en dur, sauvegarde
        try:
            actuel = sauvegarde_complete_gen1(dev) if gen1 else sauvegarde_complete_gen2(dev)
        except Exception:
            actuel = None
        if actuel is not None:
            self._diag_adresses(adresses_en_dur(actuel, gen1), p["ip"], ctx, note)
            self._diag_noms(noms_en_dur(actuel, gen1), ctx, note)
        s = ctx["sauvegardes"].get(mac)
        if not s:
            note("Sauvegarde", "warn", "aucune sauvegarde", "",
                 ("Faire la sauvegarde", "sauvegarde"))
        else:
            try:
                if actuel is None:
                    raise ErreurShelly("non lue")
                if gen1:
                    diff = differences(masquer_secrets(sans_secrets(actuel["brut"])),
                                       s.get("brut") or {})
                else:
                    diff = differences(masquer_secrets(sans_secrets(actuel["config"])),
                                       s.get("config") or {})
                    if [x.get("code") for x in masquer_secrets(actuel["scripts"])] != [
                            x.get("code") for x in s.get("scripts") or []]:
                        diff.append("scripts")
            except Exception:
                diff = None
            if diff is None:
                note("Sauvegarde", "info", f"sauvegarde du {s.get('date')} (non comparée)")
            elif diff:
                note("Sauvegarde", "warn", f"sauvegarde du {s.get('date')} DÉPASSÉE : "
                     + ", ".join(diff[:5]) + ("…" if len(diff) > 5 else ""),
                     "", ("Refaire la sauvegarde", "sauvegarde"))
            else:
                note("Sauvegarde", "ok", f"sauvegarde du {s.get('date')} à jour")
        return res

    def _reparer(self, code, cle, p, nom, action, ctx, apres):
        """Corrige un problème trouvé par le diagnostic (accord déjà donné), puis relance
        le diagnostic de cet appareil."""
        mdp = self._mdp_de(p, dict(ctx["r"], ancien_mdp=""))
        gen1 = p.get("gen") == 1
        self.log(f"Réparation, {nom} :")
        try:
            if code == "sauvegarde":
                self._sauvegarder(p, mdp)
            elif code == "box_nom":
                box = self._connexion_box(ctx.get("mdp_box") or "")
                try:
                    mis = self._renommer_box(box, action[2][0], action[2][1])
                except ErreurShelly as e:
                    self._bilan_box([f"{nom} : {e}"])
                    raise
                finally:
                    box.fermer()
                self.log(f"  ✓ nom dans la Livebox : {mis}" if mis else
                         "  · nom inchangé dans la Livebox")
                lb = (ctx.get("livebox") or {}).get("equipements") or {}
                for e in lb.values():
                    if mis and e.get("cle") == action[2][0]:
                        e["nom"] = mis
            elif code in ("redemarrer", "redemarrer_mqtt"):
                mqtt = code == "redemarrer_mqtt"
                if self._redemarrage_accepte(p, mdp, "connexion MQTT à relancer" if mqtt
                                             else "réglages en attente"):
                    if gen1:
                        Shelly1(p["ip"], mdp).get("/reboot")
                    else:
                        Shelly(p["ip"], mdp).rpc("Shelly.Reboot")
                    self.log("  ✓ redémarrage lancé ; nouveau diagnostic dans "
                             + ("une minute au plus" if mqtt else "20 s"))
                    time.sleep(20)
                    if mqtt:
                        self._attendre_mqtt(p, mdp)
                else:
                    self.log("  ! redémarrage annulé")
            elif code == "mqtt_blancs":
                propre = action[2]
                if gen1:
                    Shelly1(p["ip"], mdp).get(requete("/settings", propre))
                    besoin = True  # un Gen1 n'applique ses réglages MQTT qu'au redémarrage
                else:
                    besoin = bool(Shelly(p["ip"], mdp).rpc(
                        "MQTT.SetConfig", {"config": propre}).get("restart_required"))
                self.log("  ✓ blanc retiré : " + ", ".join(f"« {v} »" for v in propre.values()))
                if besoin:
                    self.log("  ! appliqué au prochain redémarrage de l'appareil : bouton "
                             "« Redémarrer… » du diagnostic, s'il le propose")
            else:
                if gen1 and code == "roam70":
                    regler_roaming_gen1(Shelly1(p["ip"], mdp), True, -70)
                    besoin = False
                elif gen1:
                    dev = Shelly1(p["ip"], mdp)
                    chemin, params = {
                        "cloud_off": ("/settings/cloud", {"enabled": "false"}),
                        "ap_off": ("/settings/ap", {"enabled": "false"}),
                    }[code]
                    dev.get(requete(chemin, params))
                    besoin = False
                else:
                    dev = Shelly(p["ip"], mdp)
                    methode, conf = {
                        "cloud_off": ("Cloud.SetConfig", {"enable": False}),
                        "ap_off": ("WiFi.SetConfig", {"ap": {"enable": False}}),
                        "roam70": ("WiFi.SetConfig", {"roam": {"rssi_thr": -70,
                                                               "interval": 60}}),
                        "rpc_ntf": ("MQTT.SetConfig", {"rpc_ntf": True}),
                    }[code]
                    besoin = bool(dev.rpc(methode, {"config": conf}).get("restart_required"))
                self.log("  ✓ " + {"cloud_off": "cloud désactivé",
                                   "ap_off": "Wi-Fi propre coupé",
                                   "roam70": "changement de point d'accès sous -70 dBm",
                                   "rpc_ntf": "notifications RPC activées"}[code])
                if besoin:
                    self.log("  ! l'appareil doit redémarrer pour l'appliquer : bouton "
                             "« Redémarrer… » dans le diagnostic")
        finally:
            apres()

    def _attendre_mqtt(self, p, mdp, duree=40):
        """Après un redémarrage : attend que l'appareil soit reconnecté au serveur MQTT."""
        fin = time.time() + duree
        while time.time() < fin:
            try:
                if p.get("gen") == 1:
                    st = Shelly1(p["ip"], mdp).get("/status").get("mqtt") or {}
                else:
                    st = Shelly(p["ip"], mdp).rpc("MQTT.GetStatus")
                if st.get("connected"):
                    self.log("  ✓ reconnecté au serveur MQTT")
                    return True
            except Exception:
                pass  # pas encore redémarré
            time.sleep(3)
        self.log("  ✗ toujours pas connecté au serveur MQTT : vérifier serveur, utilisateur et "
                 "mot de passe MQTT")
        return False

    def _diag_adresses(self, trouvees, ip_soi, ctx, note):
        """Actions, webhooks ou scripts qui appellent un appareil par son adresse IP : là,
        un changement d'adresse casserait quelque chose."""
        if not trouvees:
            note("Appareil", "ok", "aucune adresse IP en dur (actions, webhooks, scripts)")
            return
        par_ip = {p["ip"]: c for c, p in self.prises.items()}
        lb = ctx.get("livebox")
        par_ip_box = {e["ip"]: e for e in lb["equipements"].values()} if lb else {}
        for ip, ou in sorted(trouvees.items()):
            cle = par_ip.get(ip)
            nom = ((self.liste.set(cle, "nom") if cle and self.liste.exists(cle) else "")
                   or (par_ip_box.get(ip) or {}).get("nom") or "appareil inconnu")
            if ip == ip_soi:
                nom = "lui-même"
            texte = f"adresse en dur {ip} ({nom}) dans : {', '.join(sorted(ou)[:4])}"
            mac_cible = mac_de(cle) if cle else (par_ip_box.get(ip) or {}).get("mac")
            baux = (lb or {}).get("baux")
            if baux is not None and mac_cible in baux:
                note("Appareil", "ok", texte + " ; adresse réservée dans la box")
            elif baux is not None:
                note("Appareil", "warn", texte + " ; adresse NON réservée : si elle change, "
                     "cet appel ne marchera plus",
                     f"→ réserver {ip} pour « {nom} » dans la Livebox (Réseau › DHCP)")
            else:
                note("Appareil", "warn", texte, f"→ vérifier que {ip} est réservée pour "
                     f"« {nom} » dans la Livebox (mot de passe de la box : contrôle "
                     "automatique)")

    def _diag_noms(self, trouves, ctx, note):
        """Noms d'appareils (au lieu d'une adresse IP) dans le serveur MQTT, les actions ou les
        scripts : le Shelly les fait résoudre par le DNS de la box, qui peut les oublier."""
        if not trouves:
            note("Appareil", "ok", "aucun nom d'appareil en dur (serveur MQTT, actions, "
                                   "webhooks, scripts)")
            return
        passerelle = ip_locale().rsplit(".", 1)[0] + ".1"
        lb = ctx.get("livebox")
        baux = (lb or {}).get("baux")
        par_ip_box = {e["ip"]: e for e in lb["equipements"].values()} if lb else {}
        for nom, ou in sorted(trouves.items()):
            ip = resoudre_par_box(nom, passerelle)
            mqtt = "serveur MQTT" in ou
            texte = f"nom en dur « {nom} » dans : {', '.join(sorted(ou)[:4])}"
            if ip:
                # un nom est plus clair qu'une adresse : seulement signalé, tant que la box le
                # résout et que l'adresse est réservée
                reservee = baux is not None and (par_ip_box.get(ip) or {}).get("mac") in baux
                note("Appareil", "warn" if baux is not None and not reservee else "info",
                     texte + f" ; la box le résout ({ip}"
                     + (", adresse réservée)" if reservee else ")"),
                     "" if reservee or baux is None else
                     f"→ réserver {ip} pour « {nom} » dans la box (fenêtre Livebox…), sinon "
                     "son adresse peut changer")
            else:
                try:
                    vu = socket.gethostbyname(nom)  # Windows : l'appareil répond lui-même
                except Exception:
                    vu = None
                note("Appareil", "err" if mqtt else "warn",
                     texte + " ; la box NE le résout PAS : "
                     + ("MQTT ne peut pas se connecter" if mqtt else "cet appel échoue"),
                     "→ remplacer par son adresse IP"
                     + (f" ({vu}, à réserver dans la box)" if vu else ", réservée dans la box"))

    def _diag_mqtt(self, prefixe, gen, r, note):
        """L'appareil répond-il par MQTT ? Demandes de LECTURE seulement."""
        try:
            mq = MQTTSimple(r["mqtt_hote"], r["mqtt_port"] or 1883, r["mqtt_user"],
                            r["mqtt_mdp"])
        except Exception as e:
            note("MQTT", "warn", f"test de bout en bout impossible : broker ({e})")
            return
        try:
            if gen == 1:
                mq.abonner(f"{prefixe}/#")
                for _ in mq.messages(0.5):  # anciens messages retenus : écartés
                    pass
                publier_lecture(mq, 1, prefixe, "update")
                recus = [t_ for t_, _ in mq.messages(4) if t_ != f"{prefixe}/command"]
            else:
                ecoute = f"{mq.client_id}/rpc"
                mq.abonner(ecoute)
                publier_lecture(mq, 2, prefixe, json.dumps(
                    {"id": 1, "src": mq.client_id, "method": "Shelly.GetStatus"}))
                recus = [ecoute] if mq.attendre(ecoute, 5) else []
        except ErreurShelly as e:
            note("MQTT", "warn", f"test de bout en bout : {e}")
            return
        finally:
            mq.fermer()
        note("MQTT", "ok" if recus else "err",
             "bout en bout : l'appareil a répondu par le broker" if recus else
             "bout en bout : AUCUNE réponse de l'appareil par le broker",
             "" if recus else "→ vérifier le préfixe des topics et les droits sur le broker")

    def _diag_jeedom(self, nom, prefixe, gen1, p, mdp, ctx, note):
        if ctx.get("jeedom_erreur"):
            note("Jeedom", "warn", f"non lu : {ctx['jeedom_erreur']}")
            return
        j = ctx.get("jeedom")
        if j is None:
            note("Jeedom", "info", "non testé (clé API non donnée)")
            return
        cible = prefixe + "/#"
        eqs = [e for e in j["eqs"]
               if ((e.get("configuration") or {}).get("auto_add_topic") or "").strip() == cible]
        if not eqs:
            note("Jeedom", "err", f"aucun équipement jMQTT n'écoute {cible}",
                 "", ("Équipement Jeedom…", "jeedom"))
            return
        if len(eqs) > 1:
            note("Jeedom", "warn", "plusieurs équipements écoutent ces topics : "
                 + ", ".join(e["name"] for e in eqs))
        eq = j["jd"].appel("eqLogic::fullById", id=eqs[0]["id"])
        cf = eq.get("configuration") or {}
        actif = str(eq.get("isEnable")) == "1"
        note("Jeedom", "ok" if actif else "err",
             f"équipement « {eq['name']} » (n° {eq['id']})" + ("" if actif else " DÉSACTIVÉ"))
        if str(cf.get("eqLogic") or "") not in j["brokers"]:
            note("Jeedom", "err", "broker de l'équipement introuvable", "",
                 ("Équipement Jeedom…", "jeedom"))
        try:
            canaux, _, _ = etat_appareil(p, mdp)
        except Exception:
            canaux = []
        cat = catalogue_jeedom(1 if gen1 else 2, prefixe, canaux)
        ids = j["usages"].get("ids")
        conf, corr, abs_, hors = comparer_jeedom(cat, cat, eq.get("cmds") or [], ids)
        for c in eq.get("cmds") or []:
            cassees = references_cassees(c, ids)
            if cassees:
                note("Jeedom", "err", f"commande « {c['name']} » : cite "
                     + ", ".join(f"#{r}#" for r in cassees) + ", commande supprimée de "
                     "Jeedom", "→ elle n'envoie plus la bonne valeur",
                     ("Équipement Jeedom…", "jeedom"))
        abs_base = [e["nom"] for e, _ in abs_ if e.get("base")]
        if corr or abs_base:
            note("Jeedom", "warn", f"commandes : {len(conf)} conforme(s), {len(corr)} à "
                 f"corriger, {len(abs_base)} de base absente(s)"
                 + (f" ({', '.join(abs_base[:4])})" if abs_base else ""),
                 "", ("Équipement Jeedom…", "jeedom"))
        else:
            note("Jeedom", "ok", f"commandes : {len(conf)} conforme(s)"
                 + (f", {len(abs_)} facultative(s) absente(s)" if abs_ else ""))
        par_cle = {e["cle"]: c for e, c in conf}
        non_lies = [c["name"] for e, c in conf if e.get("lien") in par_cle
                    and str(c.get("value") or "") != str(par_cle[e["lien"]]["id"])]
        if non_lies:
            note("Jeedom", "warn", "boutons non reliés à leur état : " + ", ".join(non_lies),
                 "→ case « Relier les boutons »", ("Équipement Jeedom…", "jeedom"))
        # état réel de chaque sortie / valeur connue de Jeedom (lue, jamais exécutée)
        for ca in canaux:
            cle_cat = f"{'etat' if ca['type'] == 'switch' else 'position'}:{ca['id']}"
            c = par_cle.get(cle_cat)
            if not c:
                continue
            valeur = c.get("state", c.get("currentValue"))
            if valeur is None:
                note("Jeedom", "info", f"{c['name']} : valeur non fournie par l'API")
                continue
            if ca["type"] == "switch":
                v_jeedom = str(valeur).strip().lower() in ("1", "true", "on")
                ok = v_jeedom == bool(ca.get("on"))
                texte = (f"{c['name']} : Jeedom {'allumé' if v_jeedom else 'éteint'}, appareil "
                         f"{'allumé' if ca.get('on') else 'éteint'}")
            else:
                try:
                    ok = abs(float(valeur) - float(ca.get("pos"))) <= 2
                except (TypeError, ValueError):
                    ok = False
                texte = f"{c['name']} : Jeedom {valeur} %, appareil {ca.get('pos')} %"
            note("Jeedom", "ok" if ok else "err",
                 texte + (" (chaîne MQTT → Jeedom OK)" if ok else " : DIFFÉRENT"),
                 "" if ok else "→ vérifier les topics de la commande",
                 None if ok else ("Équipement Jeedom…", "jeedom"))
        objet = (j["objets"].get(str(eq.get("object_id")), "Aucun") if eq.get("object_id")
                 else "Aucun")
        scen = sorted({ou for h, l in j["usages"]["humain"].items()
                       if h.startswith(f"#[{objet}][{eq['name']}]") for ou in l})
        note("Jeedom", "info", f"utilisé par {len(scen)} scénario(s)"
             + (" : " + ", ".join(x.replace("scénario ", "") for x in scen[:5])
                + ("…" if len(scen) > 5 else "") if scen else ""))

    def _fenetre_diagnostic(self, resultats, ctx):
        w = tk.Toplevel(self)
        w.title("Diagnostic")
        w.geometry("1000x700")
        w.minsize(600, 400)
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        ttk.Label(f, text="✓ bon   ! à surveiller   ✗ problème   · information — "
                          "sélectionne un appareil pour le détail. Le diagnostic n'a rien "
                          "modifié ; un bouton à côté d'un problème le corrige, après "
                          "confirmation.", foreground="gray").pack(anchor="w")
        ttk.Button(f, text="Fermer", command=w.destroy).pack(side="bottom", anchor="e",
                                                             pady=(6, 0))
        panneau = ttk.PanedWindow(f, orient="vertical")
        panneau.pack(fill="both", expand=True, pady=(6, 0))
        haut, bas = ttk.Frame(panneau), ttk.Frame(panneau)
        panneau.add(haut, weight=1)
        panneau.add(bas, weight=1)
        cols = ("nom", "ip") + self.FAMILLES
        titres = dict(zip(cols, ("Appareil", "Adresse IP") + self.FAMILLES))
        arbre = ttk.Treeview(haut, columns=cols, show="headings", height=10,
                             selectmode="browse")
        colonnes_deplacables(arbre, "diagnostic")
        symbole = {"ok": "✓", "warn": "!", "err": "✗", "info": "·"}
        rang = {"err": 3, "warn": 2, "ok": 1, "info": 0}
        tri = {"col": None, "desc": False}

        def cle_tri(i, c):
            if c == "ip":
                return tuple(int(x) if x.isdigit() else 0 for x in arbre.set(i, c).split("."))
            if c == "nom":
                return arbre.set(i, c).strip().casefold()
            return rang.get({v: k for k, v in symbole.items()}.get(arbre.set(i, c)), -1)

        def trier(c):
            # colonnes de familles : les problèmes d'abord au premier clic
            tri["desc"] = (not tri["desc"]) if tri["col"] == c else c not in ("nom", "ip")
            tri["col"] = c
            for n, i in enumerate(sorted(arbre.get_children(), key=lambda i: cle_tri(i, c),
                                         reverse=tri["desc"])):
                arbre.move(i, "", n)
            for k, texte_ in titres.items():
                arbre.heading(k, text=texte_ + ((" ▼" if tri["desc"] else " ▲")
                                                if k == c else ""))

        for c, larg in zip(cols, (190, 100) + (80,) * len(self.FAMILLES)):
            arbre.heading(c, text=titres[c], command=lambda c=c: trier(c))
            arbre.column(c, width=larg, anchor="w" if c in ("nom", "ip") else "center")
        arbre.tag_configure("err", foreground="#c0392b")
        arbre.tag_configure("warn", foreground="#b35c00")
        defil = ttk.Scrollbar(haut, orient="vertical", command=arbre.yview)
        arbre.configure(yscrollcommand=defil.set)
        defil.pack(side="right", fill="y")
        arbre.pack(side="left", fill="both", expand=True)
        selection_clavier(arbre)
        details = {}

        def remplir(iid, cle, p, nom, res):
            pire = {fam: max((x[0] for x in res.get(fam) or []), key=rang.get,
                             default="info") for fam in self.FAMILLES}
            global_ = max(pire.values(), key=rang.get)
            valeurs = (nom, p["ip"], *(symbole[pire[fam]] if res.get(fam) else ""
                                       for fam in self.FAMILLES))
            if arbre.exists(iid):
                arbre.item(iid, values=valeurs, tags=(global_,))
            else:
                arbre.insert("", "end", iid=iid, tags=(global_,), values=valeurs)
            details[iid] = (cle, p, nom, res)

        for i, (cle, p, nom, res) in enumerate(resultats):
            remplir(str(i), cle, p, nom, res)
        texte = tk.Text(bas, height=12, width=110, wrap="word")
        defil_t = ttk.Scrollbar(bas, orient="vertical", command=texte.yview)
        texte.configure(yscrollcommand=defil_t.set)
        defil_t.pack(side="right", fill="y")
        texte.pack(side="left", fill="both", expand=True)
        texte.tag_configure("titre", font=("Segoe UI", 9, "bold"))
        texte.tag_configure("err", foreground="#c0392b")
        texte.tag_configure("warn", foreground="#b35c00")
        texte.tag_configure("conseil", foreground="#1f5fa8")

        boutons = []

        def refaire(iid):
            """Après une réparation : nouveau diagnostic de cet appareil."""
            cle, p, nom, _ = details[iid]
            ctx["sauvegardes"] = lire_sauvegardes()
            try:
                res = self._diag_un(cle, p, ctx)
            except Exception as e:
                res = {"Appareil": [("err", f"diagnostic interrompu : {e}", "", None)]}

            def maj():
                if w.winfo_exists():
                    remplir(iid, cle, p, nom, res)
                    if arbre.selection() and arbre.selection()[0] == iid:
                        montrer()
            self.ui(maj)

        def lancer(iid, action):
            cle, p, nom, _ = details[iid]
            code = action[1]
            if code in ("mdp", "firmware", "lire", "selectionner", "jeedom"):
                # se fait dans la fenêtre principale, avec ses propres confirmations
                if not self.liste.exists(cle):
                    messagebox.showinfo("Shelly", "Cet appareil n'est plus dans la liste : "
                                                  "relance « Scan du réseau ».", parent=w)
                    return
                self.liste.selection_set(cle)
                self.liste.focus(cle)
                self.liste.see(cle)
                self.lift()
                {"mdp": self.mot_de_passe_selection, "firmware": self.mettre_a_jour,
                 "lire": self.lire, "jeedom": self.equipement_jeedom,
                 "selectionner": lambda: None}[code]()
                return
            if code != "sauvegarde":
                question = REPARATIONS[code].format(nom=nom, **(
                    {"box": action[2][1]} if code == "box_nom" else {}))
                if not messagebox.askyesno("Réparer", f"{nom} :\n\n{question}\n\nContinuer ?",
                                           default="no", parent=w):
                    return
            self._tache(self._reparer, code, cle, dict(p, cle=cle), nom, action, ctx,
                        lambda: refaire(iid))

        def montrer(*_):
            sel = arbre.selection()
            if not sel:
                return
            iid = sel[0]
            _, _, nom, res = details[iid]
            for b in boutons:
                b.destroy()
            boutons.clear()
            texte.configure(state="normal")
            texte.delete("1.0", "end")
            texte.insert("end", f"{nom}\n", "titre")
            for fam in self.FAMILLES:
                if not res.get(fam):
                    continue
                texte.insert("end", f"\n{fam}\n", "titre")
                for n, t_, conseil, action in res[fam]:
                    texte.insert("end", f"  {symbole[n]} {t_}", n if n in ("err", "warn") else ())
                    if action:
                        texte.insert("end", "   ")
                        b = ttk.Button(texte, text=action[0], cursor="hand2",
                                       command=lambda a=action: lancer(iid, a))
                        boutons.append(b)
                        texte.window_create("end", window=b, padx=2, pady=1)
                    texte.insert("end", "\n")
                    if conseil:
                        texte.insert("end", f"      {conseil}\n", "conseil")
            texte.configure(state="disabled")

        arbre.bind("<<TreeviewSelect>>", montrer)
        if resultats:
            arbre.selection_set("0")

    # ---- prise modèle ----------------------------------------------------
    @shelly_seulement
    def prendre_modele(self, pour_neuf=False):
        """Copier. pour_neuf : coche aussi ce qu'il faut à un appareil neuf (mots de passe,
        Wi-Fi…), sans attendre qu'il soit sélectionné."""
        cle, p = self._selection()
        if p:
            r = self._formulaire()
            self._tache(self._prendre_modele, p, self._mdp_de(p, r), pour_neuf)

    def _prendre_modele(self, p, mdp, pour_neuf=False):
        if p["ssid"] is not None:
            self.log("✗ Un appareil neuf n'a encore rien à recopier : choisis comme modèle un "
                     "appareil déjà configuré (« Scan du réseau »).")
            return
        if p.get("gen") == 1:
            dev1 = Shelly1(p["ip"], mdp)
            modele = extraire_modele_gen1(dev1)
            cfg = lire_config_gen1(dev1)
            if cfg["mqtt_prefixe"] == f"shellies/{modele['id']}":
                cfg["mqtt_prefixe"] = ""  # identifiant MQTT par défaut : propre à chaque Gen1
        else:
            dev = Shelly(p["ip"], mdp)
            modele = extraire_modele(dev)
            cfg = lire_config(dev)
        cfg["nom"] = ""  # chaque prise garde son propre nom
        # bouton et arrêt automatique : montrés, mais pas cochés (propres à chaque appareil)
        if cfg["mqtt_prefixe"] == modele["id"]:
            cfg["mqtt_prefixe"] = ""  # préfixe par défaut : propre à chaque prise
        elif cfg["mqtt_prefixe"] and "{nom}" not in cfg["mqtt_prefixe"]:
            # préfixe fixe, propre au modèle : chaque prise doit avoir ses propres topics
            fixe = cfg["mqtt_prefixe"]
            racine = fixe.rsplit("/", 1)[0] + "/" if "/" in fixe else ""
            cfg["mqtt_prefixe"] = racine + "{nom}"
            self.log(f"  · préfixe du modèle « {fixe} » propre à lui : remplacé par "
                     f"« {cfg['mqtt_prefixe']} » (suit le nom de chaque appareil)")

        def appliquer():
            self.modele = modele
            self._remplir(cfg)
            # cochés : ce qui se recopie d'un appareil à l'autre ; pas le nom, les mots de
            # passe, le Wi-Fi, ni le bouton et l'arrêt automatique (propres à chacun)
            self._cocher(self.lignes, False)
            self._cocher(["roam", "demarrage", "mqtt_on", "mqtt_serveur", "mqtt_user",
                          "mqtt_prefixe", "cloud"], True)
            self._montrer_reglages()
            self._cocher([k for k, x in self.extras.items() if x["defaut"]], True)
            self._oublier_neuf()
            if pour_neuf:
                self._cocher_neuf()
            self._origine_formulaire(f"modèle : {modele['nom']}")
            self.donneur = (p.get("cle"), modele["nom"])
            self._sauver_modele()
            # les mots de passe ne viennent pas du modèle : ceux du formulaire sont gardés
            vides = [t for k, t in (("wifi_mdp", "Wi-Fi"), ("mqtt_mdp", "MQTT"),
                                    ("mdp", "appareil")) if not self.v[k].get().strip()]
            self.log("  Mots de passe : ceux du formulaire sont gardés (ils ne peuvent pas être "
                     "relus sur un appareil)" + (" ; à remplir : " + ", ".join(vides)
                                                 if vides else "."))
            self.log("  → les cases cochées à droite sont ce qui sera collé : ajuste-les, puis "
                     "sélectionne l'appareil puis « Envoyer vers »."
                     + ("" if pour_neuf else " Si c'est un appareil neuf, les mots de passe et "
                                             "le Wi-Fi se cocheront aussi."))

        self.ui(appliquer)
        self.log(f"Modèle : {modele['nom']} ({p['ip']}). Le formulaire reprend son Wi-Fi, son "
                 "MQTT et tous ses autres réglages ; ceux qui se recopient d'un appareil à l'autre "
                 "sont cochés.")
        if modele.get("gen") == 1:
            self.log("  Les réglages propres aux Gen1 (LED, protections, volet…) ne vont que sur "
                     "un autre Gen1 ; ses actions (URL) ne sont pas recopiées.")

    def _charger_modele(self):
        try:
            with open(FICHIER_MODELE, encoding="utf-8") as f:
                self.modele = json.load(f)
        except Exception:
            self.modele = None
        self._montrer_reglages()

    def _sauver_modele(self):
        with open(FICHIER_MODELE, "w", encoding="utf-8") as f:
            json.dump(self.modele, f, ensure_ascii=False, indent=2)

    # ---- configuration ---------------------------------------------------
    def configurer(self):
        """Bouton « Envoyer vers »."""
        if self._autres_choisis() and len(self.liste.selection()) == 1:
            self._coller_box()
        else:
            self._configurer_shelly()

    @shelly_seulement
    def _configurer_shelly(self):
        sel = self.liste.selection()
        if len(sel) > 1:
            return self._configurer_selection(sel)
        cle, p = self._selection()
        if not p:
            return
        r = self._formulaire()
        neuve = p["ssid"] is not None
        coches = r["coches"] = self._coches()
        if not coches and not (self.restauration and self.restauration["cle"] == cle):
            self._rien_de_coche()
            return
        if neuve and "wifi" not in coches:
            messagebox.showwarning("Shelly", "Pour un appareil neuf, coche « Réseau de la "
                                             "maison » (famille Wi-Fi) : sans lui, l'appareil "
                                             "reste sur son propre Wi-Fi.")
            return
        try:
            r["roam_dbm"] = lire_seuil(r.get("roam")) if "roam" in coches else None
        except ValueError:
            messagebox.showwarning("Shelly", "« Changer de point d'accès sous » : mets un "
                                             "seuil entre -90 et -50 dBm (par exemple -70), "
                                             "« désactivé », ou laisse vide pour ne pas "
                                             "changer.")
            return
        try:
            r["auto_off_s"] = (lire_secondes(r.get("auto_off")) if "auto_off" in coches
                               else None)
        except ValueError:
            messagebox.showwarning("Shelly", "« Arrêt automatique » : mets un nombre de secondes "
                                             "(0 = jamais), ou laisse vide pour ne pas changer.")
            return
        windows = mdp_wifi_windows(r["wifi_ssid"])
        if neuve and not r["wifi_mdp"] and windows:
            r["wifi_mdp"] = windows
            self.v["wifi_mdp"].set(windows)
            self.log(f"Mot de passe Wi-Fi repris de Windows ({r['wifi_ssid']}).")
        if neuve and not (r["wifi_ssid"] and r["wifi_mdp"]):
            messagebox.showwarning("Shelly", "Pour un appareil neuf, il faut le nom et le mot de "
                                             "passe de ton Wi-Fi.")
            return
        if "wifi" in coches and r["wifi_mdp"] and windows and r["wifi_mdp"] != windows:
            # un mauvais mot de passe Wi-Fi rend l'appareil injoignable : on ne l'envoie pas
            if messagebox.askyesno(
                    "Shelly", f"Le mot de passe Wi-Fi du formulaire est DIFFÉRENT de celui que "
                              f"Windows utilise pour {r['wifi_ssid']}.\n\nUn mauvais mot de "
                              "passe rendrait l'appareil injoignable.\n\nUtiliser celui de "
                              "Windows ? (Non = annuler la configuration)"):
                r["wifi_mdp"] = windows
                self.v["wifi_mdp"].set(windows)
            else:
                return
        if "mqtt_serveur" in coches and r["mqtt_on"] and not r["mqtt_hote"]:
            messagebox.showwarning("Shelly", "Indique le serveur MQTT, ou décoche-le.")
            return
        deja = [c for c in self.prises if c != cle and r["nom"] and "nom" in coches
                and self.liste.set(c, "nom").lower() == r["nom"].lower()]
        if deja and not messagebox.askyesno(
                "Shelly", f"Un autre appareil s'appelle déjà « {r['nom']} » "
                          f"({self.liste.set(deja[0], 'ip')}).\nAvec le préfixe "
                          f"{r['mqtt_prefixe'] or '(identifiant)'}, les deux appareils risquent "
                          "d'avoir les mêmes topics MQTT.\n\nContinuer quand même ?",
                default="no", icon="warning"):
            return
        ailleurs = neuve or (self.donneur and self.donneur[0] != cle)
        if (ailleurs and "mqtt_prefixe" in coches and r["mqtt_on"] and r["mqtt_prefixe"]
                and "{nom}" not in r["mqtt_prefixe"]):
            # préfixe fixe, sans doute relu sur une autre prise : risque de topics en double
            if messagebox.askyesno(
                    "Shelly", f"Le préfixe des topics est fixe : {r['mqtt_prefixe']}\n"
                              "(sans doute relu sur un autre appareil). Deux appareils auraient "
                              f"alors les mêmes topics.\n\nUtiliser plutôt {PREFIXE_DEFAUT} ?"):
                self._sans_suivi(lambda: self.v["mqtt_prefixe"].set(PREFIXE_DEFAUT))
                r["mqtt_prefixe"] = PREFIXE_DEFAUT
        if (neuve and r["mqtt_on"] and {"mqtt_on", "mqtt_user"} <= coches and r["mqtt_user"]
                and not (r["mqtt_mdp"] and "mqtt_mdp" in coches)):
            if not messagebox.askyesno("Shelly", "Le mot de passe MQTT est vide ou décoché : "
                                                 "l'appareil n'en aura pas. Continuer quand "
                                                 "même ?"):
                return
        try:
            r["modele"] = self._modele_coche(neuf=neuve)
        except ValueError as e:
            messagebox.showwarning("Shelly", str(e))
            return
        r["sauvegarde"] = None
        if self.restauration and self.restauration["cle"] == cle:
            if "sauvegarde" in self.restauration:
                r["sauvegarde"] = self.restauration["sauvegarde"]
                r["modele"] = None  # la sauvegarde remplace l'appareil modèle
            else:
                r["modele"] = self.restauration["modele"]
            self.restauration = None
            self._maj_envoi()
            self.log("Restauration de la sauvegarde, puis du formulaire.")
        if neuve:
            if coches & set(LIGNES_JEEDOM):
                self.log("· appareil neuf, pas encore dans Jeedom : son nom et sa pièce seront "
                         "proposés par « Équipement Jeedom »")
        elif not self._cle_pour_jeedom(r, coches):
            return
        r["dns_mdp"] = None
        if "dns" in coches and r["dns"]:
            r["dns"] = nom_dns_valide(r["dns"])
            if not r["dns"]:
                messagebox.showwarning("Shelly", DNS_INVALIDE)
                return
            if neuve:  # installé : demandé à « Envoyer »
                r["dns_mdp"] = self._secret_session(
                    "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour y "
                                          "mettre le nom DNS :", sans_redemander=True)
        r["livebox_mdp"] = None
        if r["nom_livebox"] and neuve and r["nom"] and "nom" in coches:  # installé : demandé à « Envoyer »
            r["livebox_mdp"] = self._secret_session(
                "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour y mettre "
                                      "le nom de l'appareil :", sans_redemander=True,
                boutons=BOUTONS_NOM_BOX)
        self._sauver_reglages()
        if neuve:
            r, notes = seulement_coches(r, coches)
            for x in notes:
                self.log("  ! " + x)
            self._tache(self._configurer_neuve, cle, p, r)
        else:
            self._tache(self._apercu_configurer, [(cle, p)], r)

    def _rien_de_coche(self):
        messagebox.showinfo("Shelly", "Aucun réglage coché : coche, à droite, ceux à envoyer "
                                      "(une famille entière, ou ligne par ligne après l'avoir "
                                      "dépliée).")

    def _configurer_selection(self, sel):
        """« Envoyer vers » sur plusieurs appareils installés : mêmes réglages pour tous, sauf
        nom, topics et mot de passe (propres à chacun)."""
        neufs = [self.liste.set(c, "nom") or self.prises[c]["ip"] for c in sel
                 if self.prises[c]["ssid"] is not None]
        if neufs:
            messagebox.showwarning("Shelly", "Les appareils neufs se configurent un par un : "
                                             + ", ".join(neufs))
            return
        r = self._formulaire()
        coches = r["coches"] = self._coches()
        if not coches:
            self._rien_de_coche()
            return
        if "jeedom" in coches:
            self.log("· « Équipement Jeedom » : un seul appareil à la fois, ignoré")
        if "dns" in coches:
            self.log("· « Nom DNS » : un seul appareil à la fois, ignoré")
        try:
            r["roam_dbm"] = lire_seuil(r.get("roam")) if "roam" in coches else None
            r["auto_off_s"] = (lire_secondes(r.get("auto_off")) if "auto_off" in coches
                               else None)
        except ValueError:
            messagebox.showwarning("Shelly", "« Changer de point d'accès sous » ou « Arrêt "
                                             "automatique » : valeur non comprise.")
            return
        windows = mdp_wifi_windows(r["wifi_ssid"])
        if "wifi" in coches and r["wifi_mdp"] and windows and r["wifi_mdp"] != windows:
            messagebox.showwarning("Shelly", f"Le mot de passe Wi-Fi du formulaire est "
                                             f"différent de celui de Windows pour "
                                             f"{r['wifi_ssid']} : corrige-le ou vide-le.")
            return
        if "mqtt_serveur" in coches and r["mqtt_on"] and not r["mqtt_hote"]:
            messagebox.showwarning("Shelly", "Indique le serveur MQTT, ou décoche-le.")
            return
        try:
            r["modele"] = self._modele_coche(plusieurs=True)
        except ValueError as e:
            messagebox.showwarning("Shelly", str(e))
            return
        if not self._cle_pour_jeedom(r, coches):
            return
        r["sauvegarde"] = None
        r["livebox_mdp"] = None
        self._sauver_reglages()
        self._tache(self._apercu_configurer,
                    [(c, dict(self.prises[c], cle=c)) for c in sel], r)

    @staticmethod
    def _nom_envoye(r):
        """Nom réellement envoyé à l'appareil (sinon la liste garde le nom qu'il a)."""
        return bool(r["nom"]) and (r.get("carte") is None or "nom" in (r.get("choix") or ()))

    def _filtre_envoi(self, dev, r, classe):
        """Appareil et journal pour l'envoi réel : seulement les réglages cochés dans le
        récapitulatif (sans récapitulatif : tout)."""
        if r.get("carte") is None:
            return dev, self.log
        d = classe(dev, r["carte"], r["choix"], self.log)

        def log(texte):
            s_ = texte.strip()
            if s_.startswith("! les topics changent") and "MQTT" not in r["choix"]:
                return  # MQTT décoché : les topics ne changent pas
            if s_.startswith("✓ "):
                libelle = s_[2:].partition(" : ")[0]
                if libelle not in r["choix"]:
                    self.log(f"  · non envoyé (décoché) : {libelle}")
                    return
            self.log(texte)

        return d, log

    # réglages propres à chaque appareil : jamais recopiés d'un appareil sur plusieurs
    PROPRES = {"nom", "mqtt_prefixe", "mdp"}

    def _apercu_un(self, cle, p, r, plusieurs, jeedom=None):
        """« Envoyer vers » à blanc pour un appareil : lit l'appareil, calcule ce qui serait
        envoyé (et quel envoi correspond à quelle ligne), sans rien envoyer."""
        lignes, carte, attente = [], {}, []
        if p.get("gen") == 1:
            dev1 = Shelly1(p["ip"], self._mdp_de(p, r))
            se = dev1.get("/settings")
            actuel = lire_config_gen1(dev1)
            nom_cible = se.get("name") or p["ip"]
            ssid = (se.get("wifi_sta") or {}).get("ssid") or ""
            essai = EssaiGen1(dev1)
            auth = bool((se.get("login") or {}).get("enabled"))
        else:
            dev = Shelly(p["ip"], self._mdp_de(p, r))
            info = dev.rpc("Shelly.GetDeviceInfo")
            actuel = lire_config(dev)
            nom_cible = info.get("name") or info["id"]
            ssid = ((dev.rpc("WiFi.GetConfig").get("sta") or {}).get("ssid")) or ""
            essai = EssaiGen2(dev)
            auth = bool(info.get("auth_en"))
        # plusieurs : nom, topics et mot de passe propres à chaque appareil, on garde les siens
        r, notes = seulement_coches(r, r["coches"] - (self.PROPRES if plusieurs else set()),
                                    actuel)
        if r.get("modele") and (r["modele"].get("gen") == 1) != (p.get("gen") == 1):
            r["modele"] = None
            notes.append("réglages cochés relus sur un appareil d'une autre génération (LED, "
                         "protections, système…) : sans objet ici, non envoyés")
        wifi_change = bool(r["wifi_ssid"] and r["wifi_mdp"] and r["wifi_ssid"] != ssid)

        def note(texte):
            lignes.append(texte)
            s_ = texte.strip()
            if s_.startswith("✓ "):
                libelle = s_[2:].partition(" : ")[0]
                for e in essai.ecrits[len(attente):]:
                    carte[e] = libelle
                attente[:] = essai.ecrits[:]

        if p.get("gen") == 1:
            redem = appliquer_config_gen1(essai, r, note, avec_wifi=wifi_change)
        else:
            redem = appliquer_config(essai, r, note, avec_wifi=wifi_change,
                                     modele=r.get("modele"))
        for e in essai.ecrits[len(attente):]:
            carte.setdefault(e, None)  # envoi sans ligne à lui : suit le reste
        mdp_change = bool(r["mdp"] and not r.get("sans_mdp") and (r["ancien_mdp"] or not auth))
        maj = r["maj"] and bool(self.maj_dispo.get(cle))
        envois, alertes, deja = [], [(x, None) for x in notes], ""
        dernier = None  # libellé de la dernière ligne envoyée : l'alerte qui suit en dépend
        for x in lignes:
            s_ = x.strip()
            if s_.startswith("✓ "):
                libelle, _, sera = s_[2:].partition(" : ")
                dernier = libelle
                m_ = re.search(r" \(avant : (.*)\)$", sera)
                if m_:
                    sera, avant = sera[:m_.start()], m_.group(1)
                else:
                    avant = self._valeur_actuelle(libelle, actuel)
                envois.append((libelle, avant, sera or "oui"))
            elif s_.startswith("!"):
                alertes.append((s_[1:].strip(), dernier if "topics changent" in s_ else None))
            elif s_.startswith("· déjà en place"):
                deja = s_[2:]
        if p.get("gen") != 1:
            envoyes = {x[0] for x in envois}
            alertes += [x for x in alertes_sensibles(r.get("modele")) if x[1] in envoyes]
        if mdp_change:
            envois.append(("mot de passe de l'appareil", "", "changé"))
        if maj:
            envois.append(("firmware", self.fw.get(cle, ""),
                           f"mise à jour vers {self.maj_dispo.get(cle)}"))
        nom_box = r["nom"] or actuel.get("nom") or ""
        if r.get("nom_livebox") and nom_box and nom_box != self.noms_box.get(p["ip"]):
            envois.append((LIB_LIVEBOX, self.noms_box.get(p["ip"], ""), nom_box))
        if "dns" in r["coches"] and not plusieurs:
            avant = self.dns.get(p["ip"], "")
            pris = self._dns_pris(r["dns"], p["ip"]) if r["dns"] and r["dns"] != avant else ""
            if not r["dns"]:
                alertes.append(("nom DNS vide : non envoyé", None))
            elif pris:
                alertes.append((f"le nom DNS « {r['dns']} » est déjà pris ({pris}) : non envoyé",
                                None))
            elif r["dns"] != avant:
                envois.append((LIB_DNS, avant, r["dns"]))
                if avant:
                    alertes.append((AVIS_DNS.format(avant), LIB_DNS))
        if jeedom is not None:
            plus, avis, r["jeedom_envoi"] = self._apercu_jeedom(
                "" if "erreur" in jeedom else self._acces_mqtt(p, r)["prefixe"], r, plusieurs,
                jeedom)
            envois += plus
            alertes += [(x, None) for x in avis]
        if r.get("jeedom") and not plusieurs:
            envois.append((LIB_JEEDOM, "", "fenêtre ouverte après l'envoi"))
        return {"cle": cle, "p": p, "r": r, "nom": nom_cible, "envois": envois,
                "alertes": alertes, "deja": deja, "carte": carte,
                "redem": (redem or maj) and not wifi_change, "nb": len(essai.ecrits)}

    @staticmethod
    def _valeur_actuelle(libelle, actuel):
        l_ = libelle.lower()
        if l_ == "nom":
            return actuel.get("nom") or "(aucun)"
        if "retour du courant" in l_ or "coupure" in l_ or "démarrage" in l_:
            return {v: t_ for t_, v in ETATS_DEMARRAGE.items()}.get(
                actuel.get("demarrage"), actuel.get("demarrage") or "")
        if "bouton" in l_ or "entrée" in l_:
            return actuel.get("bouton", "")
        if "arrêt automatique" in l_:
            return actuel.get("auto_off", "")
        if l_.startswith("cloud"):
            return "désactivé" if actuel.get("cloud_off") else "activé"
        if l_.startswith("mqtt"):
            return (f"{actuel.get('mqtt_hote')}:{actuel.get('mqtt_port')}, "
                    f"{actuel.get('mqtt_prefixe')}" if actuel.get("mqtt_on") else "désactivé")
        if "point d'accès" in l_:
            return actuel.get("roam", "")
        if l_.startswith("wi-fi"):
            return actuel.get("wifi_ssid", "")
        return ""

    def _apercu_configurer(self, cibles, r):
        """Répétition à blanc sur chaque appareil choisi, puis un seul récapitulatif."""
        plusieurs = len(cibles) > 1
        aperçus, echecs = [], []
        jeedom = self._contexte_jeedom(r["jeedom_cle"]) if r.get("jeedom_cle") else None
        for cle, p in cibles:
            try:
                a = self._apercu_un(cle, p, r, plusieurs, jeedom)
                aperçus.append(a)
                self.log(f"Aperçu pour {a['nom']} : {a['nb']} envoi(s) prévu(s), rien "
                         "d'envoyé pour l'instant")
            except Exception as e:
                nom = p["ip"]
                echecs.append(f"{nom} : {e}")
                self.log(f"  ✗ {nom} : non lu ({e}), laissé de côté")
        if aperçus:
            self.ui(lambda: self._fenetre_apercu(aperçus, echecs, r))

    def _fenetre_apercu(self, aperçus, echecs, r):
        """Récapitulatif : une ligne par réglage, à cocher (tous les appareils à la fois)."""
        plusieurs = len(aperçus) > 1
        groupes = {}  # libellé -> [(aperçu, avant, sera)]
        for a in aperçus:
            for libelle, avant, sera in a["envois"]:
                groupes.setdefault(libelle, []).append((a, avant, sera))
        sans_rien = [a["nom"] for a in aperçus if not a["envois"]]
        titre = (aperçus[0]["nom"] if not plusieurs else f"{len(aperçus)} appareils")
        w = tk.Toplevel(self)
        w.title(f"Configurer {titre}")
        w.transient(self)
        f = ttk.Frame(w, padding=12)
        f.pack(fill="both", expand=True)
        entete = (f"Configurer {aperçus[0]['nom']} ({aperçus[0]['p']['ip']})" if not plusieurs
                  else f"Configurer {len(aperçus)} appareils")
        ttk.Label(f, text=f"{entete} — réglages : {self._texte_origine()}",
                  font=("Segoe UI", 10, "bold"), wraplength=780).pack(anchor="w")
        if plusieurs:
            ttk.Label(f, text="Nom, topics MQTT et mot de passe restent ceux de chaque "
                              "appareil.", foreground="gray").pack(anchor="w")
        # case par réglage et par appareil : (libellé, clé de l'appareil) -> coché
        coches = {(lib, a["cle"]): True for lib, liste in groupes.items() for a, _, _ in liste}
        # case du réglage : indépendante des cases des appareils (les garde telles quelles)
        reglages = {lib: True for lib in groupes}
        lignes_arbre = {}  # iid -> (libellé, clé de l'appareil, ou None pour la ligne du réglage)
        etiquettes_alertes = []  # (étiquette, texte, libellé dont elle dépend, clé de l'appareil)
        arbre = None

        def maj_alertes():
            for etiq, texte, lib, cle_ in etiquettes_alertes:
                actif = lib is None or (reglages.get(lib) and coches.get((lib, cle_)))
                etiq.configure(text=("! " + texte) if actif else
                               f"· (sans objet : {lib} décoché) {texte}",
                               foreground="#b35c00" if actif else "gray")
        if groupes:
            ttk.Label(f, text="Ce qui va changer (rien n'est encore envoyé ; clic sur une ligne "
                              "pour la cocher ou la décocher) :").pack(anchor="w", pady=(8, 2))
            zone = ttk.Frame(f)
            zone.pack(fill="both", expand=True)
            arbre = ttk.Treeview(zone, columns=("actuel", "sera"), show="tree headings",
                                 height=min(len(groupes) + (0 if not plusieurs else 4), 16))
            colonnes_deplacables(arbre, "recapitulatif")
            arbre.heading("#0", text="Réglage")
            arbre.heading("actuel", text="Actuellement" + (
                "" if plusieurs else f" sur {aperçus[0]['nom']}"))
            arbre.heading("sera", text="Sera")
            arbre.column("#0", width=330)
            arbre.column("actuel", width=220)
            arbre.column("sera", width=280)
            defil = ttk.Scrollbar(zone, orient="vertical", command=arbre.yview)
            arbre.configure(yscrollcommand=defil.set)
            defil.pack(side="right", fill="y")
            arbre.pack(side="left", fill="both", expand=True)
            for lib, liste in groupes.items():
                if plusieurs:
                    seras = {s for _, _, s in liste}
                    iid = arbre.insert("", "end", text=f"☑ {lib}", open=False, values=(
                        f"{len(liste)} appareil(s)",
                        seras.pop() if len(seras) == 1 else "(selon l'appareil)"))
                    for a, avant, sera in liste:
                        fils = arbre.insert(iid, "end", text=f"☑ {a['nom']}",
                                            values=(avant, sera))
                        lignes_arbre[fils] = (lib, a["cle"])
                else:
                    _, avant, sera = liste[0]
                    iid = arbre.insert("", "end", text=f"☑ {lib}", values=(avant, sera))
                lignes_arbre[iid] = (lib, None)

            def appareils_de(lib):
                return [a["cle"] for a, _, _ in groupes[lib]]

            arbre.tag_configure("eteint", foreground="gray")

            def afficher():
                for iid, (lib, cle_) in lignes_arbre.items():
                    texte = arbre.item(iid, "text")[2:]
                    if cle_ is not None:
                        etat = coches[(lib, cle_)]
                        arbre.item(iid, text=("☑ " if etat else "☐ ") + texte,
                                   tags=() if reglages[lib] else ("eteint",))
                    else:
                        n = sum(coches[(lib, c_)] for c_ in appareils_de(lib))
                        signe = ("☐ " if not reglages[lib] or not n
                                 else "☑ " if n == len(appareils_de(lib)) else "◪ ")
                        arbre.item(iid, text=signe + texte)
                maj_alertes()

            def clic(ev):
                iid = arbre.identify_row(ev.y)
                if not iid or iid not in lignes_arbre or "indicator" in arbre.identify_element(
                        ev.x, ev.y):
                    return
                lib, cle_ = lignes_arbre[iid]
                if cle_ is not None:
                    coches[(lib, cle_)] = not coches[(lib, cle_)]
                    if coches[(lib, cle_)]:
                        reglages[lib] = True  # cocher un appareil réactive son réglage
                else:
                    reglages[lib] = not reglages[lib]
                    if reglages[lib] and not any(coches[(lib, c_)] for c_ in appareils_de(lib)):
                        for c_ in appareils_de(lib):  # aucun appareil coché : tous
                            coches[(lib, c_)] = True
                afficher()

            arbre.bind("<Button-1>", clic, add="+")
        else:
            ttk.Label(f, text="Rien à envoyer" + (
                "." if any(a["alertes"] for a in aperçus) else " : tout est déjà en place."),
                      font=("Segoe UI", 10)).pack(anchor="w", pady=(8, 2))
        if sans_rien and plusieurs:
            ttk.Label(f, text="Déjà en place, rien à changer : " + ", ".join(sans_rien),
                      foreground="gray", wraplength=780).pack(anchor="w", pady=(6, 0))
        if not plusieurs and aperçus[0]["deja"]:
            d = aperçus[0]["deja"]
            ttk.Label(f, text=d[0].upper() + d[1:], foreground="gray",
                      wraplength=780).pack(anchor="w", pady=(6, 0))
        for a in aperçus:
            for x, lib in a["alertes"]:
                texte = (f"{a['nom']} : " if plusieurs else "") + x
                etiq = ttk.Label(f, text="! " + texte, foreground="#b35c00", wraplength=780)
                etiq.pack(anchor="w", pady=(4, 0))
                etiquettes_alertes.append((etiq, texte, lib, a["cle"]))
        for x in echecs:
            ttk.Label(f, text="✗ non lu, laissé de côté : " + x, foreground="#c0392b",
                      wraplength=780).pack(anchor="w", pady=(4, 0))
        if groupes:
            afficher()
        redem = [a["nom"] for a in aperçus if a["redem"]]
        if redem:
            ttk.Label(f, text="Redémarrage ensuite si nécessaire" + (
                f" ({', '.join(redem)})" if plusieurs else "")
                + " : confirmation demandée si une sortie est allumée.",
                foreground="gray", wraplength=780).pack(anchor="w", pady=(4, 0))
        b = ttk.Frame(f)
        b.pack(fill="x", pady=(12, 0))

        def tous(valeur):
            for lib in reglages:  # les cases des appareils restent telles quelles
                reglages[lib] = valeur
            afficher()

        if len(groupes) > 1:
            ttk.Button(b, text="Cocher tous les réglages", command=lambda: tous(True)).pack(
                side="left")
            ttk.Button(b, text="Décocher tous les réglages",
                       command=lambda: tous(False)).pack(side="left", padx=4)

        def envoyer():
            if groupes and not any(v and reglages[lib] for (lib, _), v in coches.items()):
                messagebox.showinfo("Shelly", "Aucun réglage coché : rien à envoyer.",
                                    parent=w)
                return
            w.destroy()
            travaux, mdp_box = [], None
            if any(v and reglages[lib] and lib in (LIB_LIVEBOX, LIB_DNS) for (lib, _), v in coches.items()):
                mdp_box = self._secret_session(
                    "livebox", "Livebox", "Mot de passe administrateur de la Livebox, pour y "
                                          "mettre le nom de l'appareil :",
                    sans_redemander=True, boutons=BOUTONS_NOM_BOX)
            for a in aperçus:
                choix = {lib for (lib, c_), v in coches.items()
                         if v and reglages[lib] and c_ == a["cle"]}
                if not choix:
                    continue
                r_ = dict(a["r"], carte=a["carte"], choix=choix,
                          livebox_mdp=mdp_box if LIB_LIVEBOX in choix else None,
                          dns_mdp=mdp_box if LIB_DNS in choix else None,
                          maj=a["r"]["maj"] and "firmware" in choix,
                          sans_mdp=a["r"].get("sans_mdp")
                          or "mot de passe de l'appareil" not in choix)
                travaux.append((a["cle"], a["p"], r_))
            self._tache(self._configurer_plusieurs, travaux)

        ttk.Button(b, text="Annuler" if groupes else "Fermer", command=w.destroy).pack(
            side="right")
        if groupes:
            ttk.Button(b, text="Envoyer", command=envoyer).pack(side="right", padx=4)
        w.bind("<Escape>", lambda e: w.destroy())

    def _configurer_plusieurs(self, travaux):
        """Envoi réel, appareil par appareil (un échec n'arrête pas les autres)."""
        for i, (cle, p, r) in enumerate(travaux):
            if len(travaux) > 1:
                self.log(f"— {i + 1}/{len(travaux)}")
            try:
                if not r["choix"] <= {*LIGNES_JEEDOM.values(), LIB_DNS}:
                    self._configurer_existante(cle, p, r)
                self._envoyer_dns(p["ip"], r, self._mac_de(cle))
                self._envoyer_jeedom(cle, r)
                if LIB_JEEDOM in r["choix"]:
                    self._jeedom_apres(p["ip"])
            except Exception as e:
                self.log(f"✗ Erreur : {e!r}")

    def _jeedom_apres(self, ip):
        """Après l'envoi : fenêtre « Équipement Jeedom » de l'appareil, dès qu'il répond."""
        time.sleep(3)  # il redémarre peut-être
        if not attendre_prise(ip, 60):
            self.log(f"  ! {ip} ne répond pas encore : ouvre « Jeedom… » un peu plus tard")
            return

        def ouvrir():
            cle = next((c for c, p in self.prises.items()
                        if p["ip"] == ip and p["ssid"] is None), None)
            if not cle:
                return
            if cle in self.caches:
                self.v_filtre.set("")
            self.liste.selection_set(cle)
            self.equipement_jeedom()

        self.ui(lambda: self.after(400, ouvrir))  # après la fin de la tâche en cours

    def _configurer_neuve(self, cle, p, r):
        maison = wifi_actuel()
        ssid = p["ssid"]
        info, redemarrer, ip = None, None, None
        if ssid:
            self.log(f"Connexion du PC au Wi-Fi de l'appareil {ssid}…")
        try:
            if ssid:
                echec = rejoindre_reseau_ouvert(ssid, self.log)
                if echec:
                    raise ErreurShelly(
                        f"Le PC n'a pas pu se connecter au Wi-Fi {ssid} (netsh : {echec}). "
                        "Appareil trop loin du PC, ou son Wi-Fi s'est coupé : débranche et "
                        "rebranche-le, puis « Chercher les appareils neufs » et recommence.")
                self.log(f"  ✓ PC connecté à {ssid}")
            info = attendre_prise(IP_USINE, 45)
            if not info:
                raise ErreurShelly(
                    "L'appareil ne répond pas sur 192.168.33.1"
                    + (f" (le PC est pourtant sur {ssid} : adresse pas encore reçue ? "
                       "recommence dans un instant)." if ssid else "."))
            if info.get("gen", 1) == 1:
                redemarrer = self._preparer_gen1_neuf(info, r)
                ip = None
                return
            dev = Shelly(IP_USINE)
            self.log(f"Appareil {info['id']} ({info.get('app')}, firmware {info.get('ver')}) :")
            redemarrer = appliquer_config(dev, r, self.log, avec_wifi=True, modele=r["modele"])

            self.log("  … attente de la connexion de l'appareil à ton Wi-Fi")
            ip, fin = None, time.time() + 45
            while time.time() < fin and not ip:
                time.sleep(2)
                st = dev.rpc("WiFi.GetStatus")
                # "0.0.0.0" : la prise est associée à la box mais n'a pas encore d'adresse
                if st.get("status") == "got ip" and st.get("sta_ip") not in (None, "0.0.0.0"):
                    ip = st["sta_ip"]
            if ip:
                self.log(f"  ✓ connectée à {r['wifi_ssid']}, adresse IP : {ip}")
            else:
                self.log("  ✗ l'appareil n'arrive pas à se connecter à ton Wi-Fi (mot de passe ? "
                         "réseau 5 GHz ? les Shelly ne voient que le 2,4 GHz)")
            if r["mdp"] and not r.get("sans_mdp"):
                dev.definir_mot_de_passe(r["mdp"], info["id"])
                self.log("  ✓ mot de passe défini (utilisateur admin)")
            if ip and r["couper_ap"]:
                try:
                    dev.rpc("WiFi.SetConfig", {"config": {"ap": {"enable": False}}}, timeout=4)
                except Exception:
                    pass  # la liaison avec le PC tombe aussitôt : normal
                self.log("  ✓ Wi-Fi propre de l'appareil coupé")
            elif not ip and redemarrer:
                dev.rpc("Shelly.Reboot")
        finally:
            if ssid:
                if maison:
                    self.log(f"Retour du PC sur {maison}…")
                    netsh("connect", f"name={maison}")
                netsh("delete", "profile", f"name={ssid}")
            if info and info.get("gen", 1) == 1 and redemarrer is not None:
                self._terminer_gen1_neuf(cle, info, r, redemarrer)
        if not ip:
            return
        self.ui(lambda: self._renommer(cle, ip, info, r["nom"],
                                       bool(r["mdp"] and not r.get("sans_mdp"))))
        if not attendre_prise(ip, 60):
            self.log(f"  ! l'appareil ne répond pas encore sur {ip} : relance « Envoyer vers » "
                     "plus tard pour la mise à jour")
            return
        mise_a_jour_ou_redemarrage(Shelly(ip, r["mdp"]), redemarrer, r["maj"], self.log)
        self._nommer_dans_livebox(ip, r["nom"], r)
        self._envoyer_dns(ip, r)
        self.log(f"Terminé pour {r['nom'] or info['id']} : {ip}")
        self._sauvegarder_plus_tard(ip, [r["mdp"], ""])
        if r.get("jeedom"):
            self._jeedom_apres(ip)

    def _preparer_gen1_neuf(self, info, r):
        """Gen1 sur son Wi-Fi d'usine : réglages, mot de passe, puis Wi-Fi de la maison.
        Un Gen1 quitte aussitôt son propre Wi-Fi : la suite se fait depuis la maison."""
        # 2e essai : l'appareil peut déjà avoir reçu le mot de passe
        dev1 = Shelly1(IP_USINE, r["ancien_mdp"] or r["mdp"])
        self.log(f"Appareil {info.get('type')} {info.get('mac')} (1re génération, firmware "
                 f"{version_courte(info.get('fw'))}) :")
        redemarrer = appliquer_config_gen1(dev1, r, self.log, avec_wifi=False, neuf=True)
        if r["mdp"] and not r.get("sans_mdp"):
            definir_mdp_gen1(dev1, r["mdp"])
            self.log("  ✓ mot de passe défini (utilisateur admin)")
        try:
            rep_sta = dev1.get(requete("/settings/sta", {
                "enabled": "true", "ssid": r["wifi_ssid"], "key": r["wifi_mdp"],
                "ipv4_method": "dhcp"}), timeout=6)
            if rep_sta.get("ssid") != r["wifi_ssid"]:
                self.log(f"  ! réponse inattendue de l'appareil : {rep_sta}")
        except ErreurShelly:
            raise  # refus réel de l'appareil (HTTP 400, mot de passe…) : on l'affiche
        except Exception:
            pass  # l'appareil coupe son Wi-Fi propre aussitôt : normal
        self.log(f"  ✓ Wi-Fi : {r['wifi_ssid']} envoyé (l'appareil quitte son propre Wi-Fi)")
        return redemarrer

    def _terminer_gen1_neuf(self, cle, info, r, redemarrer):
        """De retour sur le Wi-Fi de la maison : retrouve le Gen1 par son adresse MAC."""
        self.log("  … recherche de l'appareil sur ton réseau (jusqu'à 2 min)")
        ip, fin = None, time.time() + 120
        while not ip and time.time() < fin:
            time.sleep(8)
            try:
                _, trouves = scanner_reseau()
            except Exception:
                continue
            ip = next((i for i, d in trouves if d.get("mac") == info.get("mac")), None)
        if not ip:
            suffixe = (info.get("mac") or "")[-6:].lower()
            try:
                revenu = [n for n in reseaux_shelly()[2] if suffixe and n.lower().endswith(suffixe)]
            except Exception:
                revenu = []
            if revenu:
                self.log(f"  ✗ l'appareil n'a pas réussi à se connecter à {r['wifi_ssid']} et a "
                         f"rouvert son propre Wi-Fi ({revenu[0]}). Causes possibles : mot de passe "
                         "Wi-Fi du formulaire, filtrage par adresse MAC sur la box, Wi-Fi "
                         "réservé au 5 GHz ou au WPA3. Ses autres réglages sont faits : "
                         "« Chercher les appareils neufs » puis « Envoyer vers » pour réessayer.")
            else:
                self.log("  ✗ appareil introuvable sur ton réseau, et son Wi-Fi propre n'est "
                         "pas visible : relance « Scan du réseau » dans 1 ou 2 min.")
            return
        self.log(f"  ✓ connecté à {r['wifi_ssid']}, adresse IP : {ip}")
        self._nommer_dans_livebox(ip, r["nom"], r)
        self._envoyer_dns(ip, r)
        d = lire_shelly(ip, 3)
        nouvelle, *_ , infos = decrire(ip, d)

        def remplacer():
            if self.liste.exists(cle):
                self.liste.delete(cle)
            self.prises.pop(cle, None)
            self._ajouter_ligne(ip, d)

        self.ui(remplacer)
        self._sauvegarder_plus_tard(ip, [r["mdp"], ""])
        p = {"ip": ip, "ssid": None, **infos}
        lancees = self._mettre_a_jour([(nouvelle, p)], dict(r, ancien_mdp="")) if r["maj"] else []
        if not lancees and redemarrer:
            Shelly1(ip, r["mdp"]).get("/reboot")
            self.log("  ✓ redémarrage pour appliquer les réglages MQTT")
        self.log(f"Terminé pour {r['nom'] or info.get('mac')} : {ip}")
        if r.get("jeedom"):
            self._jeedom_apres(ip)

    def _configurer_existante_gen1(self, cle, p, r):
        dev1 = Shelly1(p["ip"], self._mdp_de(p, r))
        se = dev1.get("/settings")
        self.log(f"{se.get('name') or p['ip']} ({p['ip']}, 1re génération) :")
        actuel_ssid = (se.get("wifi_sta") or {}).get("ssid") or ""
        wifi_change = bool(r["wifi_ssid"] and r["wifi_mdp"] and r["wifi_ssid"] != actuel_ssid)
        if r["wifi_ssid"] and not wifi_change:
            self.log(f"  · Wi-Fi inchangé ({actuel_ssid}) : non renvoyé")
        dev_envoi, log_envoi = self._filtre_envoi(dev1, r, FiltreGen1)
        redemarrer = appliquer_config_gen1(dev_envoi, r, log_envoi, avec_wifi=wifi_change)
        if dev_envoi is not dev1:
            # un Gen1 ne redémarre que pour ses réglages MQTT : seulement s'ils sont partis
            redemarrer = redemarrer and any((x or "").startswith("MQTT")
                                            for x in dev_envoi.envoyes)
        mdp_change = bool(r["mdp"] and not r.get("sans_mdp")
                          and (r["ancien_mdp"] or not (se.get("login") or {}).get("enabled")))
        if mdp_change:
            definir_mdp_gen1(dev1, r["mdp"])
            self.log("  ✓ mot de passe défini (utilisateur admin)")
            self._oublier_mdp_propre(cle)
            if cle in self.prises:
                self.prises[cle]["auth"] = True  # la colonne « Mot de passe » suit
        if wifi_change:
            self.log("  ! Wi-Fi modifié : si l'adresse IP change, relance « Scan du "
                     "réseau »")
        r2 = dict(r, ancien_mdp="") if mdp_change else r
        if wifi_change:
            # l'appareil change de réseau : il n'est plus joignable ici pour l'instant
            lancees, redemarrer = [], False
            self.log("  · firmware et redémarrage non lancés : l'appareil change de Wi-Fi")
        else:
            maj = r["maj"] and bool(self.maj_dispo.get(cle) or cle not in self.maj_dispo)
            if (maj or redemarrer) and not self._redemarrage_accepte(
                    dict(p, cle=cle), r["mdp"] if mdp_change else self._mdp_de(p, r),
                    "mise à jour du firmware" if maj else "réglages MQTT"):
                self.log("  ! redémarrage refusé : "
                         + ("mise à jour non lancée ; " if maj else "")
                         + ("les réglages MQTT seront pris en compte au prochain redémarrage"
                            if redemarrer else ""))
                maj = redemarrer = False
            lancees = self._mettre_a_jour([(cle, p)], r2) if maj else []
        if not lancees and redemarrer:
            dev1.get("/reboot")
            self.log("  ✓ redémarrage de l'appareil pour appliquer les réglages MQTT")
        nom = (r["nom"] if self._nom_envoye(r) else "") or se.get("name") or ""
        if nom:
            self.noms_gen1[cle] = nom
        self._nommer_dans_livebox(p["ip"], nom, r)
        self.ui(lambda: self.liste.exists(cle) and self.liste.set(cle, "nom", nom))
        self.log("Terminé.")
        if not wifi_change:
            self._sauvegarder_plus_tard(p["ip"], [r["mdp"], self._mdp_de(p, r),
                                                  self._mdp_de(p, dict(r, ancien_mdp=""))])

    @staticmethod
    def _trouver_dans_box(box, mac, ip):
        """(équipements de la box, celui de cet appareil ou None) ; un appareil neuf met un
        moment à y apparaître."""
        for essai in range(6):
            if essai:
                time.sleep(10)
            equip = box.equipements()
            e = (next((x for x in equip if mac and x["mac"] == mac), None)
                 or next((x for x in equip if x["ip"] == ip), None))
            if e:
                return equip, e
        return equip, None

    def _envoyer_dns(self, ip, r, mac=""):
        """Écrit dans la Livebox le nom DNS d'un Shelly (ligne « Nom DNS »), puis vérifie."""
        if not r.get("dns_mdp"):
            if LIB_DNS in (r.get("choix") or ()):
                self.log("  · nom DNS non envoyé : pas de mot de passe de la Livebox")
            return
        dns, box = r["dns"], None
        try:
            if not mac:
                try:
                    mac = (lire_shelly(ip, 3).get("mac") or "").replace(":", "").upper()
                except Exception:
                    mac = ""
            box = self._connexion_box(r["dns_mdp"])
            equip, e = self._trouver_dans_box(box, mac, ip)
            if not e:
                raise ErreurShelly("appareil pas encore connu de la Livebox : recommence un peu "
                                   "plus tard")
            if e["dns"] != dns:
                pris = self._dns_pris(dns, e["ip"], equip, e["cle"])
                if pris:
                    raise ErreurShelly(f"déjà pris ({pris})")
                box.nommer_dns(e["cle"], dns)
            self.log(f"  ✓ Livebox, nom DNS : {dns} (vérifié)")
            self.ui(lambda: self.lignes["dns"].set(False))
        except Exception as err:
            self.log(f"  ✗ nom DNS « {dns} » non mis dans la Livebox : {err}")
            self.prevenir("Livebox", f"Nom DNS « {dns} » non mis dans la Livebox :\n\n{err}")
        finally:
            if box:
                box.fermer()
            self.ui(self._lancer_noms_box)
            self.ui(self._prevoir_dns)

    def _nommer_dans_livebox(self, ip, nom, r):
        """Met le nom de l'appareil dans la liste des équipements de la Livebox."""
        if not (r.get("livebox_mdp") and nom):
            return
        try:
            mac = (lire_shelly(ip, 3).get("mac") or "").replace(":", "").upper()
        except Exception:
            mac = ""
        box, e = None, None
        try:
            box = self._connexion_box(r["livebox_mdp"])
            _, e = self._trouver_dans_box(box, mac, ip)
            if not e:
                self.log("  ! Livebox : appareil pas encore connu de la box ; utilise « Livebox… » "
                         "un peu plus tard")
            elif e["nom"] == nom:
                self.log(f"  ✓ Livebox : déjà nommé {nom}")
            else:
                mis = self._renommer_box(box, e["cle"], nom)
                self.log(f"  ✓ Livebox : {e['nom'] or '(sans nom)'} → {mis}" if mis else
                         f"  · Livebox : nom inchangé ({e['nom'] or 'sans nom'})")
        except ErreurShelly as err:
            self.log(f"  ! {err}")
            self._bilan_box([f"{nom} : {err}"])
        except Exception:
            self.log("  ! Livebox injoignable : nom non mis dans la box")
        finally:
            if box:
                box.fermer()

    def _renommer(self, cle, ip, info, nom, auth):
        """Ligne de l'appareil neuf remplacée par celle de l'appareil installé. Ses infos
        (génération, type…) sont gardées, mais « auth » est celui d'après la configuration :
        lu sur le Wi-Fi d'usine, il disait « sans mot de passe »."""
        self.liste.delete(cle)
        ancien = self.prises.pop(cle, None) or {}
        infos = {k: v for k, v in ancien.items() if k not in ("ip", "ssid", "cle")}
        infos["auth"] = auth
        self._mettre_prise("id:" + info["id"], ip, nom=nom, modele=info.get("app", ""),
                           fw=info.get("ver", ""), infos=infos)

    def _configurer_existante(self, cle, p, r):
        if p.get("gen") == 1:
            return self._configurer_existante_gen1(cle, p, r)
        dev = Shelly(p["ip"], self._mdp_de(p, r))
        info = dev.rpc("Shelly.GetDeviceInfo")
        self.log(f"Appareil {info['id']} ({p['ip']}) :")
        actuel_ssid = ((dev.rpc("WiFi.GetConfig").get("sta") or {}).get("ssid")) or ""
        wifi_change = bool(r["wifi_ssid"] and r["wifi_mdp"] and r["wifi_ssid"] != actuel_ssid)
        if r["wifi_ssid"] and not wifi_change:
            self.log(f"  · Wi-Fi inchangé ({actuel_ssid}) : non renvoyé")
        dev_envoi, log_envoi = self._filtre_envoi(dev, r, FiltreGen2)
        redemarrer = appliquer_config(dev_envoi, r, log_envoi, avec_wifi=wifi_change,
                                      modele=r["modele"])
        if r["mdp"] and not r.get("sans_mdp") and (r["ancien_mdp"] or not info.get("auth_en")):
            dev.definir_mot_de_passe(r["mdp"], info["id"])
            self.log("  ✓ mot de passe défini (utilisateur admin)")
            self._oublier_mdp_propre(cle)
            if cle in self.prises:
                self.prises[cle]["auth"] = True  # la colonne « Mot de passe » suit
        # nom affiché : celui envoyé, sinon celui que l'appareil a déjà
        nom_final = (r["nom"] if self._nom_envoye(r) else "") or info.get("name") or ""
        if wifi_change:
            self.log("  ! Wi-Fi modifié : si l'adresse IP change, relance « Scan du réseau »")
        if wifi_change:
            self.log("  · firmware et redémarrage non lancés : l'appareil change de Wi-Fi")
        else:
            maj = r["maj"] and bool(self.maj_dispo.get(cle) or cle not in self.maj_dispo)
            if (maj or redemarrer) and not self._redemarrage_accepte(
                    dict(p, cle=cle), dev.mdp, "mise à jour du firmware" if maj
                    else "réglages qui demandent un redémarrage"):
                self.log("  ! redémarrage refusé : "
                         + ("mise à jour non lancée ; " if maj else "")
                         + ("réglages appliqués au prochain redémarrage" if redemarrer else ""))
                maj = redemarrer = False
            mise_a_jour_ou_redemarrage(dev, redemarrer, maj, self.log)
            self._nommer_dans_livebox(p["ip"], nom_final, r)
        self.ui(lambda: self._mettre_prise(cle, p["ip"], nom=nom_final,
                                           modele=info.get("app", ""), fw=info.get("ver", "")))
        self.log("Terminé.")
        if wifi_change:
            self.log("  · sauvegarde : fais « Relire (remplace le formulaire) » quand il est sur son "
                     "nouveau Wi-Fi")
        else:
            self._sauvegarder_plus_tard(p["ip"], [r["mdp"], self._mdp_de(p, r),
                                                  self._mdp_de(p, dict(r, ancien_mdp=""))])

    # ---- réglages mémorisés (sans aucun mot de passe) -------------------
    # (les cases « à envoyer » ne sont pas retenues : rien n'est coché à l'ouverture)
    CLES_MEMO = ("wifi_ssid", "demarrage", "mqtt_on", "mqtt_hote", "mqtt_port", "mqtt_user",
                 "mqtt_prefixe", "cloud_off", "memo_mdp", "roam")

    def _charger_reglages(self):
        try:
            with open(FICHIER_REGLAGES, encoding="utf-8") as f:
                memo = json.load(f)
        except Exception:
            memo = {"wifi_ssid": wifi_actuel() or ""}
        if not memo.get("mqtt_prefixe"):
            memo["mqtt_prefixe"] = PREFIXE_DEFAUT
        for k in self.CLES_MEMO:
            if k in memo:
                self.v[k].set(memo[k])
        # réglages d'avant « jeedom_hote » : Jeedom était sur la machine du serveur MQTT
        JEEDOM["hote"] = adresse_jeedom(str(memo.get("jeedom_hote", memo.get("mqtt_hote")) or "")) or ""
        if isinstance(memo.get("familles"), list):
            for nom in self.familles:
                self._deplier([nom], nom in memo["familles"])

        self.v_autres.set(bool(memo.get("autres_box")))  # affichés après le premier scan
        if isinstance(memo.get("colonnes"), list):
            self.liste.disposer(memo["colonnes"])
            if not any(x[:1] == ["absent"] for x in memo["colonnes"] if isinstance(x, list)):
                # disposition d'avant « (réservée) » : colonne de l'adresse trop étroite
                self.liste.column("ip", width=max(140, self.liste.column("ip", "width")))
        for c in memo.get("colonnes_cachees") or []:
            if c in self.titres:
                self.liste.montrer(c, False)
        if isinstance(memo.get("ordres_colonnes"), dict):
            ORDRES_COLONNES.update(memo["ordres_colonnes"])
        if memo.get("memo_mdp"):
            for k in MDP_COFFRE:
                valeur = coffre_lire(k)
                if valeur:
                    self.v[k].set(valeur)
            self.mdp_propres = {"id:" + k: v for k, v in coffre_lister("mdp/").items() if v}
            # un « mot de passe propre » identique au commun ne sert à rien, et il ferait
            # exclure l'appareil du changement du mot de passe commun : on l'oublie
            commun = self.v["mdp"].get().strip()
            inutiles = [c for c, v in self.mdp_propres.items() if commun and v == commun]
            for c in inutiles:
                del self.mdp_propres[c]
                coffre_effacer("mdp/" + c[3:])
            if inutiles:
                self.log(f"· {len(inutiles)} mot(s) de passe propre(s) identique(s) au commun "
                         "oublié(s) : ces appareils utilisent le commun")

    # ---- mot de passe maître ---------------------------------------------
    def _ouvrir_coffre(self):
        """Au démarrage : mot de passe maître demandé (créé la première fois). Sans lui,
        la séance se passe sans mots de passe retenus, et rien n'est écrit dans le coffre."""
        self.update()
        self._sans_coffre = False  # « Continuer sans » / « Plus tard » : plus redemandé
        if not maitre_existe():
            if not _brut_lister(""):
                return  # rien de retenu : créé le jour où un mot de passe est à retenir
            self._creer_maitre("Des mots de passe sont retenus dans le coffre de Windows, "
                               "lisibles par tout programme lancé sous ta session.\n"
                               "Choisis un mot de passe maître pour les chiffrer.")
            return
        if recevoir_cles():  # ouvert par le bouton de Chauffage
            self._charger_secrets_session()
            return
        for essai in range(3):
            mdp = demander_secret(self, "Mot de passe maître", (
                "" if not essai else "Mot de passe maître incorrect.\n\n")
                + "Mot de passe maître (il déchiffre les mots de passe retenus) :",
                boutons=("Ouvrir", "Continuer sans"))
            if mdp is None:
                break
            if deverrouiller(mdp):
                self._charger_secrets_session()
                return
        else:
            if messagebox.askyesno(
                    "Mot de passe maître", "Mot de passe maître oublié ?\n\nRien ne permet de "
                    "le retrouver. Effacer TOUS les mots de passe retenus par le programme "
                    "(commun, MQTT, Wi-Fi, propres à un appareil, clé Jeedom, Livebox) et en "
                    "choisir un nouveau ?\n\nLes appareils ne sont pas touchés : il faudra "
                    "seulement retaper leurs mots de passe.", icon="warning", default="no",
                    parent=self):
                oublier_tout()
                self._creer_maitre("Nouveau mot de passe maître :")
                return
        self._sans_coffre = True
        self.log("· mot de passe maître non donné : mots de passe retenus non lus, rien ne "
                 "sera retenu pendant cette séance")

    def _creer_maitre(self, texte):
        """Choix du mot de passe maître (deux saisies). True s'il est posé."""
        while True:
            mdp = demander_secret(self, "Mot de passe maître", texte + "\n\nIl n'est écrit "
                                  "nulle part : s'il est oublié, les mots de passe retenus sont "
                                  "perdus (pas les appareils).", boutons=("OK", "Plus tard"))
            if not mdp:
                self._sans_coffre = True
                self.log("· pas de mot de passe maître : rien ne sera retenu pendant cette "
                         "séance")
                return False
            if demander_secret(self, "Mot de passe maître", "Retape-le :") != mdp:
                texte = "Les deux saisies diffèrent."
                continue
            if len(mdp) < 8 and not messagebox.askyesno(
                    "Mot de passe maître", "Moins de 8 caractères : il serait vite deviné par "
                    "un programme qui lirait le coffre.\n\nLe garder quand même ?",
                    default="no", parent=self):
                continue
            n = creer_maitre(mdp)
            self.log("✓ mot de passe maître posé" + (f" : {n} mot(s) de passe déjà retenu(s) "
                                                      "chiffré(s)" if n else ""))
            self._charger_secrets_session()
            return True

    def _coffre_pret(self):
        """Avant de retenir un secret : coffre ouvert (mot de passe maître demandé ou créé)."""
        if coffre_ouvert():
            return True
        if getattr(self, "_sans_coffre", False):
            return False
        if maitre_existe():
            mdp = demander_secret(self, "Mot de passe maître", "Mot de passe maître, pour "
                                  "retenir les mots de passe :")
            if mdp and deverrouiller(mdp):
                self._charger_secrets_session()
                return True
            if mdp:
                messagebox.showwarning("Mot de passe maître", "Mot de passe maître incorrect : "
                                       "rien n'est retenu pendant cette séance.", parent=self)
            self._sans_coffre = True
            return False
        return self._creer_maitre("Pour retenir les mots de passe, choisis un mot de passe "
                                  "maître : ils seront chiffrés dans le coffre de Windows.")

    def changer_maitre(self):
        """Menu : nouveau mot de passe maître, secrets rechiffrés."""
        if not maitre_existe():
            self._creer_maitre("Mot de passe maître :")
            return
        if not coffre_ouvert():
            messagebox.showinfo("Mot de passe maître", "Le coffre n'est pas ouvert : relance le "
                                "programme et donne le mot de passe maître actuel.", parent=self)
            return
        actuel = demander_secret(self, "Mot de passe maître", "Mot de passe maître ACTUEL :")
        if actuel is None:
            return
        if not deverrouiller(actuel):
            messagebox.showwarning("Mot de passe maître", "Mot de passe maître incorrect.",
                                   parent=self)
            return
        nouveau = demander_secret(self, "Mot de passe maître", "NOUVEAU mot de passe maître :")
        if not nouveau:
            return
        if demander_secret(self, "Mot de passe maître", "Retape le nouveau :") != nouveau:
            messagebox.showwarning("Mot de passe maître", "Les deux saisies diffèrent : rien "
                                   "n'est changé.", parent=self)
            return
        changer_maitre(nouveau)
        self.log("✓ mot de passe maître changé ; mots de passe retenus rechiffrés")

    def _charger_secrets_session(self):
        for genre in self.session:
            if not self.session[genre]:
                self.session[genre] = coffre_lire(genre)

    def _garder_session(self, genre, val):
        """Clé Jeedom / mot de passe Livebox : pour la séance, et retenu (chiffré) si
        « Retenir les mots de passe » ; vide : oublié partout."""
        self.session[genre] = val
        if not val:
            coffre_effacer(genre)
        elif self.v["memo_mdp"].get() and self._coffre_pret():
            coffre_ecrire(genre, val)

    def _sauver_reglages(self):
        memo = {k: self.v[k].get() for k in self.CLES_MEMO}
        memo["familles"] = [n for n, fa in self.familles.items() if fa["ouverte"]]
        memo["autres_box"] = self.v_autres.get()
        memo["jeedom_hote"] = JEEDOM["hote"]
        memo["colonnes"] = self.liste.disposition()  # ordre et largeurs du tableau
        memo["colonnes_cachees"] = self.liste.cachees()  # menu Affichage
        memo["ordres_colonnes"] = ORDRES_COLONNES  # ordre des colonnes des autres tableaux
        if self.autre_memo:
            memo["autre_programme"] = self.autre_memo
        with open(FICHIER_REGLAGES, "w", encoding="utf-8") as f:
            json.dump(memo, f, ensure_ascii=False, indent=2)
        # Mots de passe : jamais dans le fichier, seulement dans le coffre de Windows,
        # chiffrés par le mot de passe maître
        if memo["memo_mdp"] and not self._coffre_pret():
            return
        if not memo["memo_mdp"]:
            for genre in self.session:
                coffre_effacer(genre)
        for k in MDP_COFFRE:
            if not memo["memo_mdp"]:
                coffre_effacer(k)
            elif self.v[k].get():
                coffre_ecrire(k, self.v[k].get())
        # mots de passe propres à un appareil : même règle
        for cle, valeur in self.mdp_propres.items():
            if memo["memo_mdp"] and cle not in self.non_retenus:
                coffre_ecrire("mdp/" + cle[3:], valeur)
            else:
                coffre_effacer("mdp/" + cle[3:])

    def _quitter(self):
        try:
            self._sauver_reglages()
        finally:
            self.destroy()


if __name__ == "__main__":
    Appli().mainloop()
