#!/usr/bin/env bash
# Unit u829a27061d (HistoryCache): the unit's theorem tests (one per theory section), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u829a27061d
for t in lifecycle seq_num_proj add_change get_change update_min_max remove_by_seqnum remove_by_change round_trip; do
  ./test_u829a27061d_$t
done
ctest --output-on-failure
