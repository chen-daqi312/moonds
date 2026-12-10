# Baseline — the reference (Fast-DDS 2.14.x, ebca8835) on this machine

## Tests (cc-58e31738, 12-09, built with the recipe of build.md **without** `-DSECURITY=ON`)
`BlackboxTests_DDS_PIM`: 1541 cases (with `-DSECURITY=ON` its CI builds 2492: **to be measured again**,
`fdds_measure.sh build && fdds_measure.sh suite`).
- side by side (`-j 16`): 1479 passed, 62 failed
- of the 62, run alone (49 of them rechecked before the run was stopped):
  - 19 **pass alone** — failures of running side by side; required of the port
  - 30 **fail alone** — all IPv6 (network.md); not required here
  - 13 not rechecked (all IPv6 by name)

A failure counts as the reference's only when it fails run alone: run side by side, tests that pass alone fail.

## Throughput — ThroughputTest between the two pods (12-09)
UDP only (`--shared_memory=off --data_sharing=off`), reliable, through the Discovery Server; payload = one
1920×1080 YUYV frame (4,147,200 bytes), 10 s each:

| load | placement | received / sent | lost | Mbit/s (subscriber) |
|---|---|---|---|---|
| 20 fps (50 ms) | unpinned | 201 / 201 | 0 | 662.8 |
| 100 fps (10 ms) | unpinned | 994 / 995 | 1 | 3295.4 |
| as fast as it goes (0 ms) | unpinned | 1963 / 1981 | 18 | **6509.5** |
| as fast as it goes | publisher NUMA 1, subscriber NUMA 2 | 1637 / 1640 | 3 | **5428.6** |
| as fast as it goes | both NUMA 1 | 1959 / 1964 | 5 | **6497.5** |

- Both pods are one machine (hardware.md): this is a path through the host, not a NIC.
- Run the publisher and subscriber as two processes. `ThroughputTest both` delivers within one process and
  gave 72 Gbit/s on one core — not a transport's number.
