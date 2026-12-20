@echo off
rem Cree ShellyConfig.exe a cote de shelly_config.py. Textes sans accents : la console les afficherait mal.
setlocal
title Creation de ShellyConfig.exe
cd /d "%~dp0"
set "TRAVAIL=%TEMP%\shellyconfig_exe"

set "PY="
for %%P in ("py -3.11" "python" "py") do if not defined PY (
    %%~P -m PyInstaller --version >nul 2>nul && set "PY=%%~P"
)
if not defined PY (
    echo PyInstaller n'est pas installe. Tape d'abord :
    echo   python -m pip install pyinstaller
    goto echec
)

echo Creation de ShellyConfig.exe, moins d'une minute...
if exist "%TRAVAIL%\ShellyConfig.exe" del "%TRAVAIL%\ShellyConfig.exe"
%PY% -m PyInstaller --noconfirm --onefile --windowed --log-level WARN --name ShellyConfig --distpath "%TRAVAIL%" --workpath "%TRAVAIL%\build" --specpath "%TRAVAIL%" "%~dp0shelly_config.py"
if errorlevel 1 goto echec
if not exist "%TRAVAIL%\ShellyConfig.exe" goto echec

:remplacer
copy /y "%TRAVAIL%\ShellyConfig.exe" "%~dp0ShellyConfig.exe" >nul 2>nul
if not errorlevel 1 goto fini
echo.
echo Le nouvel exe est pret, mais l'ancien est encore ouvert.
echo Ferme la fenetre ShellyConfig, puis appuie sur une touche ici.
pause >nul
goto remplacer

:fini
echo.
echo C'est fait : ShellyConfig.exe est a jour, tu peux l'ouvrir.
pause
exit /b 0

:echec
echo.
echo Echec : l'exe n'a pas ete cree, l'ancien n'a pas change.
pause
exit /b 1
