@echo off
setlocal
pushd "%~dp0" || exit /b 1
set "PATH=%USERPROFILE%\.elan\bin;%PATH%"
lake build && lake env lean Audit.lean
set "result=%ERRORLEVEL%"
popd
exit /b %result%
