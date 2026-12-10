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
| [scripts/](scripts/) | `setup_fastdds.sh` (install), `fdds_measure.sh` (build tests, run them, measure throughput) |

The reference is **eProsima/Fast-DDS, branch 2.14.x, commit ebca8835** — not master (3.x), whose API
differs. Every number in baseline.md is of that commit.
