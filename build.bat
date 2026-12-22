@echo off
setlocal
echo [Nexovium-SAT v2.0-research] Building bin\nexovium_sat_v2.exe (ISO C99)...

if not exist bin mkdir bin

where gcc >nul 2>nul
if not errorlevel 1 goto :use_gcc

if exist "C:\msys64\ucrt64\bin\gcc.exe" (
    set "PATH=C:\msys64\ucrt64\bin;%PATH%"
    goto :use_gcc
)
if exist "C:\msys64\mingw64\bin\gcc.exe" (
    set "PATH=C:\msys64\mingw64\bin;%PATH%"
    goto :use_gcc
)

where clang >nul 2>nul
if not errorlevel 1 goto :use_clang

where tcc >nul 2>nul
if not errorlevel 1 goto :use_tcc

echo [ERR] No C99 compiler found (install MSYS2 GCC, MinGW-w64, Clang, or TCC).
exit /b 1

:use_gcc
echo Using GCC with -O3 -march=native -std=c99 -Wall -Wextra -Wpedantic...
gcc -O3 -march=native -std=c99 -Wall -Wextra -Wpedantic src\nexovium_sat_v2.c -o bin\nexovium_sat_v2.exe
if errorlevel 1 (
    echo [ERR] GCC build failed.
    exit /b 1
)
echo [OK] Build succeeded: bin\nexovium_sat_v2.exe
exit /b 0

:use_clang
echo Using Clang with -O3 -march=native -std=c99 -Wall -Wextra -Wpedantic...
clang -O3 -march=native -std=c99 -Wall -Wextra -Wpedantic src\nexovium_sat_v2.c -o bin\nexovium_sat_v2.exe
if errorlevel 1 (
    echo [ERR] Clang build failed.
    exit /b 1
)
echo [OK] Build succeeded: bin\nexovium_sat_v2.exe
exit /b 0

:use_tcc
echo Using Tiny C Compiler (TCC)...
tcc src\nexovium_sat_v2.c -o bin\nexovium_sat_v2.exe
if errorlevel 1 (
    echo [ERR] TCC build failed.
    exit /b 1
)
echo [OK] Build succeeded: bin\nexovium_sat_v2.exe
exit /b 0
