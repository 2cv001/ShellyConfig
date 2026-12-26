# ShellyConfig

> [!NOTE]
> **Programme expérimental**, testé surtout sur mon installation. Avant de l'essayer, pensez à
> sauvegarder Jeedom et à noter les configurations des Shelly. Fourni sans garantie (voir la
> [licence](LICENSE)).

Application Windows pour configurer, surveiller et piloter les [Shelly](https://www.shelly.com) de la
maison, en local (sans le cloud Shelly), et pour créer leurs équipements dans Jeedom (plugin jMQTT).

Elle gère les Shelly de la 1re génération (Shelly 1, Shelly 2.5 en relais ou en volet, Plug S…) à la
Gen4.

Un seul fichier, `ShellyConfig.py`. Il lui faut Windows et Python, sans aucune
bibliothèque à ajouter.

![Fenêtre principale : liste des Shelly à gauche, réglages à droite](images/fenetre.png)

*Appareils, adresses et pièces inventés, sur toutes les images.*

## Fonctionnalités

**Recherche**
- Trouve les Shelly du réseau et les appareils neufs à installer.
- Liste triable et filtrable, avec la pièce (Jeedom), le point d'accès Wi-Fi (Livebox) et le nom DNS
  donné par la box. Clic droit sur une case : copier sa valeur.
- Affiche aussi, sur demande, les autres équipements de la Livebox, avec leur signal Wi-Fi vu
  par la box.
- Donne le fabricant de chaque appareil, d'après son adresse MAC (affichée aussi), et son système (Windows,
  Android et modèle du téléphone, Apple, Raspberry Pi, Linux…), d'après la Livebox.
- Un clic sur une adresse IP ouvre la page de l'appareil dans le navigateur.
- Colonnes déplaçables en glissant leur titre, dans tous les tableaux ; le menu Affichage masque
  ou réaffiche celles du tableau principal.
- Mémorise l'état du réseau et le compare plus tard : appareils nouveaux, absents ou modifiés.

**Configuration**
- Installe un Shelly neuf : Wi-Fi, nom, mot de passe, MQTT, firmware.
- Modifie les réglages d'un ou de plusieurs appareils à la fois.
- Copie les réglages d'un appareil sur d'autres.
- N'envoie que les réglages cochés, après avoir montré ce qui va changer.
- Explique chaque réglage quand la souris s'arrête dessus.
- Prévient avant un redémarrage si une sortie est allumée ou un volet en mouvement.

![Avant l'envoi : valeurs actuelles et nouvelles valeurs](images/envoi.png)

**Surveillance**
- État des sorties et des volets, puissance et signal Wi-Fi en continu.
- Signale les mises à jour disponibles, les redémarrages et les appareils absents.

**Commandes par MQTT**
- Allume, éteint, ouvre ou ferme, avec confirmation de l'appareil.
- Écoute ce que publie un appareil.

**Firmware**
- Met à jour vers la dernière version stable.
- Dépanne les anciens Shelly Gen1 qui n'arrivent plus à se mettre à jour seuls.

**Jeedom** (plugin jMQTT)
- Crée l'équipement d'un Shelly avec ses commandes.
- Change son nom, sa pièce, sa catégorie et sa visibilité depuis le formulaire, sur un ou plusieurs
  appareils ; les commandes ne sont pas touchées.
- Vérifie un équipement existant et corrige ses commandes sur place : scénarios et historique
  sont conservés.
- Remplace un appareil Zigbee2MQTT par un Shelly en gardant l'équipement.
- Indique quels scénarios utilisent une commande avant de la retirer.
- Sans clé API, donne une fiche à recopier dans jMQTT.

![Comparaison des commandes d'un équipement jMQTT](images/jeedom.png)

L'adresse de Jeedom et sa clé API sont demandées la première fois ; l'adresse se change dans le menu
Configuration.

**Diagnostic**
- Contrôle l'appareil, le Wi-Fi, MQTT, Jeedom, la Livebox et la sauvegarde, sans rien modifier.
- Repère les adresses IP et les noms écrits en dur, qui cassent quand le réseau change.
- Explique chaque problème et propose de corriger les plus courants, après confirmation.

![Diagnostic de tous les appareils](images/diagnostic.png)

**Sauvegarde et restauration**
- Sauvegarde la configuration de tous les appareils, sauf les mots de passe.
- La restaure sur le même appareil ou sur son remplaçant.

**Livebox** (Orange, facultatif)
- Renomme les équipements dans la box.
- Réserve ou libère leurs adresses IP, même s'ils sont absents, et propose une adresse libre.
- Supprime de la box un équipement absent qui ne sert plus, avec sa réservation (clic droit).

**Capteurs Bluetooth** (Shelly BLU)
- Associe les capteurs à un Shelly Gen3 ou Pro qui relaie leurs mesures.
- Affiche leurs mesures, leur pile et leur signal.
- Crée leur équipement dans Jeedom.
- Les capteurs chiffrés ne sont pas encore gérés. Sans chiffrement, ne pas s'en servir pour une
  alarme ou une ouverture.

## Installation

1. **Python** 3.10 ou plus récent, s'il n'est pas déjà là. Pour le savoir, ouvrir
   l'invite de commandes (touche Windows, taper `cmd`, Entrée) et taper
   `python --version`. Si aucun numéro ne s'affiche, l'installer depuis
   [python.org](https://www.python.org/downloads/windows/) ; si l'installateur
   propose la case « Add python.exe to PATH », la cocher.
2. **ShellyConfig** : sur la page GitHub, bouton vert « Code », « Download ZIP »,
   puis extraire le ZIP dans un dossier à garder : le programme y écrit ses réglages.

Pas de `pip install` à faire : tout ce que le programme utilise est fourni avec Python.

## Utilisation

Double-cliquer sur `ShellyConfig.py`, ou taper dans son dossier :

```
python ShellyConfig.py
```

Windows seulement : le passage d'un Wi-Fi à l'autre utilise `netsh`, et les mots
de passe le Gestionnaire d'identification.

- Pour trouver les prises neuves, Windows demande que la **localisation** soit
  activée pour les applications de bureau (Paramètres › Confidentialité ›
  Localisation) : la liste des Wi-Fi voisins est considérée comme une donnée
  de position.
- Les Shelly ne voient que le Wi-Fi 2,4 GHz.
- Pour les commandes et l'écoute MQTT, le mot de passe MQTT doit être rempli.

### Créer un exe (facultatif)

L'exe s'utilise sur un PC sans Python, mais se crée sur un PC qui l'a : installer PyInstaller
(`python -m pip install pyinstaller`), puis double-cliquer sur `creer_exe.bat`. Garder l'exe et les
fichiers `shelly_*.json` dans le même dossier.

## Bouton vers Chauffage (facultatif)

Ouvre Chauffage, un autre programme, pour des radiateurs Atlantic (Cozytouch). Sans lui, ignorer ce
bouton. La commande à lancer reçoit l'accès aux mots de passe retenus : n'y mettre que Chauffage.

## Mots de passe

- Jamais écrits dans un fichier.
- Retenus, si vous le voulez, dans le Gestionnaire d'identification de Windows, chiffrés par un
  mot de passe maître demandé à l'ouverture.
- Mot de passe maître oublié : le programme propose d'effacer les mots de passe retenus et d'en
  choisir un nouveau. Les appareils ne sont pas touchés.
- Les Shelly peuvent avoir un mot de passe commun ou chacun le leur. Le commun se change sur tous
  les appareils en une fois.

Ne partagez pas les fichiers `shelly_*.json` : ils contiennent vos réglages, dont le lieu enregistré
dans vos Shelly (latitude et longitude, entrées par vous ou trouvées d'après votre connexion Internet).

## Accès à Internet

Tout se passe sur le réseau local. Le programme ne va sur Internet que pour :
- les mises à jour du firmware (serveurs de Shelly ; pour les anciens Gen1 qui n'y arrivent plus,
  archive.shelly-tools.de, seulement si le fichier est identique à l'officiel) ;
- la liste publique des fabricants de cartes réseau, téléchargée sur wireshark.org au plus une fois
  par mois et gardée dans `shelly_fabricants.txt`. Rien de votre réseau n'est envoyé : la recherche
  se fait sur le PC. Sans Internet, la colonne Fabricant reste vide.

## Licence

[Apache-2.0](LICENSE). Copyright 2026 2cv001.
