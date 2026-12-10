# Hardware

## The machine (measured 12-09)
- **One physical machine** holds both pods: `/sys/class/dmi/id/product_uuid` is
  `1b9c65d6-d7f1-11f0-01cc-f9c711f31a8c` in both. Their hostnames differ; the machine is one.
- 128 logical CPUs (`nproc`). Each pod may run on all of them (`Cpus_allowed_list: 0-127` in both):
  the pods are not CPU-isolated.
- NUMA: at least nodes 0, 1, 2. Node 1 = CPUs `16-31,80-95`; node 2 = CPUs `32-47,96-111`.

## Accelerators (measured 12-09, `/sys/bus/pci/devices`, `ixsmi`)
8 × **Iluvatar BI-V100**, PCIe 4.0 x16 each (`16.0 GT/s`, x16, running at its maximum):

| PCI | NUMA | pod that is given it |
|---|---|---|
| 0000:4b:00.0 – 0000:4e:00.0 | 1 | cc-a2c4a1f8 |
| 0000:9b:00.0 – 0000:9e:00.0 | 2 | cc-58e31738 |

- Within a pod the 4 cards are `PIX` to each other (one PCIe switch, `ixsmi topo -m`); no NVLink-like link.
- Between the two pods everything crosses NUMA nodes (`SYS`).
- `ixsmi` is the management tool (as `nvidia-smi`); `lspci -vv` link fields are not readable in the
  container — read `/sys/bus/pci/devices/*/current_link_speed` instead.

## Why it matters for measurements
Where a process runs changes its numbers (baseline.md: 6.50 vs 5.43 Gbit/s by NUMA placement alone).
A number is compared with another only when both were taken on the same machine (product_uuid), the same
CPUs and the same devices.
