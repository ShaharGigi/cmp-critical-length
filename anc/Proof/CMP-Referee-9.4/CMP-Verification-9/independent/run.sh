#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -std=c++17 -Wall -Wextra -Werror -O3 -fopenmp verify.cpp -lgmpxx -lgmp -o verify
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-5}
./verify <inputs.csv >same.csv
./verify 262144 <inputs.csv >offset.csv
./verify <extra_inputs.csv >extra.csv
python3 compare.py | tee comparisons-log.txt
python3 scalar.py >scalar-log.txt
python3 pivot.py >pivot-log.txt
