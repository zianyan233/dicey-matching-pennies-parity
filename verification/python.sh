#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(0 if __debug__ else "Python assertions required")'
python3 five.py
python3 all_pairs.py
python3 cube.py
echo "PASS: two K5 evaluations and all pairs of binary-cube families."
