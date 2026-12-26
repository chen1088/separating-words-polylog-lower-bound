@echo off
setlocal
pushd "%~dp0" || exit /b 1
set "PYTHON=python"
if exist "build\venv\Scripts\python.exe" set "PYTHON=build\venv\Scripts\python.exe"
if exist "build\graphviz\bin\dot.exe" set "PATH=%CD%\build\graphviz\bin;%PATH%"
"%PYTHON%" -X utf8 generate.py %*
set "result=%ERRORLEVEL%"
popd
exit /b %result%
