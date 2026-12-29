@echo off
cd /d "%~dp0"
if not exist .venv\Scripts\pythonw.exe (
  echo First start: installing, this takes a minute...
  py -3 -m venv .venv || python -m venv .venv
  .venv\Scripts\python -m pip install -r requirements.txt || (pause & exit /b 1)
)
start "" .venv\Scripts\pythonw.exe -X utf8 laser_control.py
