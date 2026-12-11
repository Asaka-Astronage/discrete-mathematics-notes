# Further checks of dense completion

The programs accompany Sections 3–6 and the appendices of the [manuscript](../PAPER.md). They use independent implementations of the slice geometry, higher-dimensional recurrence, side-17 plane counts and side-25 subgroup calculations. The four additional coordinate sets complete the examples in Appendix C. The final numerical check includes the sequence terms and the bounds at 25, 35 and 49.

From this directory, run the following with Python 3, NumPy and SciPy installed. Use a C++17 compiler for the additional finite searches.

```sh
python3 spot_checks.py
python3 thmA_geometry.py
python3 thmB_recurrence.py
python3 plane17_audit.py
python3 order25_audit.py
BUILD=$(mktemp -d)
c++ -std=c++17 -O3 pencil.cpp -o "$BUILD/pencil"
"$BUILD/pencil" 11 3
c++ -std=c++17 -O3 trade_brute.cpp -o "$BUILD/trade"
"$BUILD/trade" 7
c++ -std=c++17 -O3 endpoint14_struct.cpp -o "$BUILD/endpoint"
"$BUILD/endpoint" 11
"$BUILD/endpoint" 13
"$BUILD/endpoint" 7 free
```

The pairwise fusion test in Appendix C samples 850 translated pairs for each of five 525-point starting placements, including repeated translates. For each of the 4,250 sampled pairs it constructs a perfect matching in the conflict graph and checks every matched pair against the physical queen moves. This certifies the 525 ceiling inside these particular unions. Run it in a scratch directory.

```sh
SOURCE="$PWD"
BUILD=$(mktemp -d)
mkdir "$BUILD/logs" "$BUILD/witnesses"
(cd "$BUILD" && python3 "$SOURCE/fusion.py" && python3 "$SOURCE/verify_fusion.py")
```

After certificate regeneration as described in the [verification ledger](../VERIFICATION.md), the independent driver also checks the 643 proof pairs and tests the checker against altered inputs. Its arguments are the directory of regenerated cases, the released manifest, and the compiled checker.
