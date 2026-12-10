# Network

## Addresses (12-09; they change when the machine is reset)
| pod | address |
|---|---|
| cc-a2c4a1f8 | 10.233.64.184 (runs the Discovery Server) |
| cc-58e31738 | 10.233.64.183 |

Read the current one with `hostname -I`.

## IPv6 — off (measured 12-09 on cc-58e31738)
- `/proc/sys/net/ipv6/conf/all/disable_ipv6` is `1`; `lo` has no IPv6 address.
- Every Fast-DDS test of an IPv6 transport fails here, run alone too (TCPv6, UDPv6, `*_udpv6`,
  `*_defaultv6`): they are not the port's to pass on this machine.

## Multicast
- On loopback within a pod: works — `TransportUDP.whitelisting_udp_localhost_multi/TransportUDPv4` passed (12-09).
- Between pods: **unverified**. Discovery between pods has only been run through the Discovery Server.
  To measure: run `DDSHelloWorldExample subscriber` on one pod and `publisher` on the other with
  `ROS_DISCOVERY_SERVER` unset — "matched" or not.

## Discovery Server — how pods find each other
```
# on cc-a2c4a1f8, detached so a closed terminal does not take it down
setsid nohup fastdds discovery -i 0 -l 10.233.64.184 -p 11811 > /root/ds.log 2>&1 &
ss -lun | grep 11811            # must show it listening
# on every pod whose processes talk across pods
export ROS_DISCOVERY_SERVER=10.233.64.184:11811
```
- 12-09 the server of 12-08 was a zombie (`pgrep` showed only "fast-discovery-", nothing listened on 11811)
  and both ends waited forever: check `ss -lun` before blaming the code.
- Do **not** export `ROS_DISCOVERY_SERVER` when running Fast-DDS's own tests: it turns every participant
  into a client of that server, and the tests choose their own discovery.

## TCP
- Multi-participant TCP discovery works here: `large_data_topology/TransportTCPv4` (24 participants) and
  `AddDiscoveryServerToListTCP` passed in 2 s each (12-09). (In a gVisor sandbox they hung; that was the sandbox.)

## docker — **unverified** on the pods
`command -v docker` — Fast-DDS's `dyn_network` system tests need it (`docker compose`, privileged).
