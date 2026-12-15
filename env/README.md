# env — the machine moonds is built, tested and measured on

What is written here was measured on the machine, 2026-12-08 to 12-09, unless marked **unverified**.
An unverified line says how to measure it; measure it before relying on it.

| file | what it holds |
|---|---|
| [build.md](build.md) | toolchain, the reference (Fast-DDS 2.14.x) and how it is installed and built with its tests |
| [hardware.md](hardware.md) | the physical machine, its CPUs and NUMA nodes, its accelerators |
| [network.md](network.md) | the pods' addresses, IPv6, multicast, the Discovery Server |
| [baseline.md](baseline.md) | what the reference passes and how fast it is, here |
| [commands.md](commands.md) | the shell commands, in the order they are run |
| [scripts/](scripts/) | `setup_fastdds.sh` (install), `fdds_measure.sh` (build tests, run them, measure throughput), `fdds_ghtar.sh` (the same repositories as GitHub archives, when git's TLS handshake fails), `cyber_baseline.sh` (Apollo Cyber's own tests in Apollo's own image, without docker: the baseline and the acceptance) |
| [cyber-baseline.md](cyber-baseline.md) | the completion standard: Apollo Cyber's tests with Apollo's own Fast-RTPS 1.5.0 — 81 of 83 pass (091c4f44, 2026-12-15), every RTPS test among them — and how they were run |
| [acceptance/](acceptance/) | `eProsima__Fast-DDS.sh`: run by the einsteinOS kernel last in the integration unit at Fast-DDS's last commit; moonds is accepted when every test passing with Apollo's own Fast-RTPS passes with moonds in its place |
| [results/](results/) | raw results pulled back from the pods |

The reference is **eProsima/Fast-DDS, branch 2.14.x, commit ebca8835** — not master (3.x), whose API
differs. Every number in baseline.md is of that commit.
