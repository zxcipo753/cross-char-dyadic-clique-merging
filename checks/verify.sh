#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build ../results
if command -v pkg-config >/dev/null && pkg-config --exists gmpxx; then
  c++ -std=c++20 -O2 finite.cpp $(pkg-config --cflags --libs gmpxx) -o .build/finite
elif command -v brew >/dev/null; then
  prefix=$(brew --prefix gmp)
  c++ -std=c++20 -O2 -I"$prefix/include" finite.cpp -L"$prefix/lib" -lgmpxx -lgmp -o .build/finite
else
  c++ -std=c++20 -O2 finite.cpp -lgmpxx -lgmp -o .build/finite
fi
if command -v python3.12 >/dev/null; then py=python3.12; else py=python3; fi
"$py" finite.py > .build/python.txt
.build/finite > .build/cpp.txt
diff -u .build/python.txt .build/cpp.txt
cp .build/python.txt ../results/python.txt
cp .build/cpp.txt ../results/cpp.txt
cat .build/python.txt
