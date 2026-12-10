#!/bin/bash
# fdds_measure.sh — measure Fast-DDS 2.14.x on this pod, the way its own CI builds and tests it.
# Results go to /root/fdds_results/<host>-<step>.txt; send those files back.
#
#   bash fdds_measure.sh env          # this machine's facts (IPv6, /dev/shm, docker, cores)
#   bash fdds_measure.sh build        # build the tests by the reference's own CI recipe (.meta files)
#   bash fdds_measure.sh check        # the cases that failed in the sandbox, one by one
#   bash fdds_measure.sh suite        # all of BlackboxTests_DDS_PIM: side by side, then failures alone
#   bash fdds_measure.sh tp-sub SEED  # cross-pod throughput, subscriber side (start it first)
#   bash fdds_measure.sh tp-pub SEED  # cross-pod throughput, publisher side (same SEED)
set -u
R=/root/fastdds-trial; P=$R/install; SRC=$R/Fast-DDS; B=$R/build/fdds-tests
OUT=/root/fdds_results; mkdir -p $OUT; H=$(hostname | cut -c1-12)
J=$(nproc)
[ -r /etc/profile.d/fastdds.sh ] && . /etc/profile.d/fastdds.sh
[ -r /etc/profile.d/proxy.sh ] && . /etc/profile.d/proxy.sh
noproxy() { env -u ALL_PROXY -u all_proxy -u HTTPS_PROXY -u https_proxy -u HTTP_PROXY -u http_proxy "$@"; }
log() { tee -a "$OUT/$H-$1.txt"; }

clone() { # dir branch url
  [ -d "$1/.git" ] && return 0
  for i in 1 2 3; do
    git -c http.version=HTTP/1.1 clone -q --depth 1 -b "$2" "$3" "$1" && return 0; rm -rf "$1"
    noproxy git -c http.version=HTTP/1.1 clone -q --depth 1 -b "$2" "$3" "$1" && return 0; rm -rf "$1"
  done
  echo "[FAIL] clone $3"; return 1
}

# the reference's own build arguments for itself (package fastrtps), as einsteinOS's ref_recipe.go
# reads them: the .meta files its CI's test step and the build step before it name, and that build
# step's own cmake_args with the workflow's ${{ }} expressions read from its inputs' defaults and env
# (12/09: -DSECURITY=ON is there, not in the .meta files)
meta_args() {
  python3 - "$SRC" "$1" <<'PY'
import re, sys, os
src, want = sys.argv[1], sys.argv[2]
cfg = os.path.join(src, '.github/workflows/config')
out = []
for f in ('fastdds_build.meta', 'fastdds_test.meta'):
    pkg = key = None; pind = -1
    for l in open(os.path.join(cfg, f)):
        t = l.strip(); ind = len(l) - len(l.lstrip(' '))
        if not t or t.startswith('#') or t == 'names:': continue
        k, sep, v = t.partition(':')
        if sep and not t.startswith(('-', '"')):
            if not v.strip() and (pind < 0 or ind <= pind): pkg, pind, key = k, ind, None; continue
            if k in ('cmake-args', 'ctest-args'): key, t = k, v
            elif ind > pind: key = None; continue
        if pkg == 'fastrtps' and key == want: out += re.findall(r'"((?:[^"\\]|\\.)*)"', t)
if want == 'cmake-args':
    wf = open(os.path.join(src, '.github/workflows/reusable-ubuntu-ci.yml')).read()
    inputs, env, name, in_inputs, inind = {}, {}, None, False, -1
    for l in wf.split('\n'):
        t = l.strip(); ind = len(l) - len(l.lstrip(' '))
        if t == 'inputs:': in_inputs, inind = True, ind; continue
        if in_inputs and t and ind <= inind: in_inputs = False
        if in_inputs and t:
            k, _, v = t.partition(':')
            if not v.strip() and ind == inind + 2: name = k; inputs[name] = ''
            elif k == 'default' and name: inputs[name] = v.strip().strip('\'"')
    in_env = False
    for l in wf.split('\n'):
        if l == 'env:': in_env = True; continue
        if in_env and l and not l.startswith(' '): in_env = False
        if in_env and l.strip():
            k, _, v = l.strip().partition(':'); env[k] = v.strip().strip('\'"')
    def ev(e, d=0):
        e = e.strip()
        m = re.match(r"^(.+?)\s*&&\s*'([^']*)'\s*\|\|\s*'([^']*)'$", e)
        if m:
            c = m.group(1); l_, _, r_ = c.partition('==')
            val = ev(l_) if r_ else ev(c)
            ok = (val == r_.strip().strip('\'"')) if r_ else (val not in (None, '', 'false'))
            return m.group(2) if ok else m.group(3)
        if e.startswith('inputs.'): return inputs.get(e[7:])
        if e.startswith('env.') and d < 8: return sub(env.get(e[4:], ''), d + 1)
        return None
    def sub(s, d=0):
        return re.sub(r'\$\{\{\s*(.*?)\s*\}\}', lambda m: ev(m.group(1), d) or '', s)
    lines = wf.split('\n'); build = None
    for i, l in enumerate(lines):
        if re.search(r'uses:\s*\S*/colcon_build@', l): build = i
        if re.search(r'uses:\s*\S*/colcon_test@', l) and build is not None:
            for l2 in lines[build + 1:i]:
                m = re.match(r'^\s*cmake_args:\s*(.+)$', l2)
                if m: out += sub(m.group(1).strip().strip('\'"')).split()
                if re.match(r'^\s*-\s*name:', l2): break
            break
print(' '.join("'" + a.replace("'", "'\\''") + "'" for a in out))
PY
}

case "${1:-}" in
env)
  { echo "== $(date -u +%FT%TZ) $(hostname)"
    echo "cores: $J"; free -m | sed -n 2p; df -h /dev/shm | tail -1
    echo "localhost resolves to:"; getent ahosts localhost | awk '{print "  "$1}' | sort -u
    echo "/etc/hosts localhost lines:"; grep -E '(^|\s)localhost(\s|$)' /etc/hosts | sed 's/^/  /'
    echo "IPv6 on lo: $(ip -6 addr show lo 2>/dev/null | grep -c inet6) address(es); disable_ipv6=$(cat /proc/sys/net/ipv6/conf/all/disable_ipv6 2>/dev/null)"
    echo "multicast route: $(ip route show table all 2>/dev/null | grep -c 224.0.0.0)"; ip -4 addr | grep -E 'inet ' | sed 's/^/  /'
    echo "docker: $(command -v docker || echo none)"; echo "ulimit -n: $(ulimit -n)"
    echo "net.core.rmem_max=$(cat /proc/sys/net/core/rmem_max) wmem_max=$(cat /proc/sys/net/core/wmem_max)"
    echo "kernel: $(uname -r)"; grep PRETTY_NAME /etc/os-release
  } 2>&1 | log env ;;

build)
  { echo "== $(date -u +%FT%TZ) build"
    [ -d "$SRC/.git" ] || { echo "[FAIL] $SRC missing: run the Fast-DDS install first"; exit 1; }
    clone $R/googletest release-1.11.0 https://github.com/google/googletest.git || exit 1
    if [ ! -f $P/lib/libgtest.so ] && [ ! -f $P/lib/libgtest.a ]; then
      cmake -S $R/googletest -B $R/build/googletest -DCMAKE_INSTALL_PREFIX=$P -DBUILD_SHARED_LIBS=ON -DBUILD_GMOCK=ON > $OUT/$H-gtest.log 2>&1 &&
        cmake --build $R/build/googletest -j$J --target install >> $OUT/$H-gtest.log 2>&1 || { echo "[FAIL] googletest"; tail -20 $OUT/$H-gtest.log; exit 1; }
    fi
    ARGS=$(meta_args cmake-args); echo "recipe cmake-args: $ARGS"
    DOCK=""; command -v docker >/dev/null || DOCK="-DDOCKER_EXECUTABLE=/bin/false"  # docker tests register, then fail here
    ASIO=""; [ -d $R/asio/asio/include ] && ASIO="-DAsio_INCLUDE_DIR=$R/asio/asio/include"
    eval cmake -S $SRC -B $B -DCMAKE_PREFIX_PATH=$P -DCMAKE_BUILD_TYPE=Release $ARGS $DOCK $ASIO > $OUT/$H-configure.log 2>&1 ||
      { echo "[FAIL] configure"; grep -A3 'CMake Error' $OUT/$H-configure.log | head -20; exit 1; }
    start=$(date +%s)
    cmake --build $B -j$J --target BlackboxTests_DDS_PIM BlackboxTests_RTPS ThroughputTest LatencyTest > $OUT/$H-compile.log 2>&1 ||
      { echo "[FAIL] compile"; grep -m5 -B2 -A5 'error' $OUT/$H-compile.log; exit 1; }
    echo "built in $(( $(date +%s)-start ))s"; (cd $B && ctest -N | tail -1)
    echo BUILD_DONE
  } 2>&1 | log build ;;

check)
  unset ROS_DISCOVERY_SERVER  # the tests choose their own discovery
  CT=$(meta_args ctest-args)
  { echo "== $(date -u +%FT%TZ) check (one at a time, the recipe's ctest-args: $CT)"
    for t in \
      'BlackboxTests_DDS_PIM.TransportTCP/TransportTCP.large_data_topology/TransportTCPv4' \
      'BlackboxTests_DDS_PIM.DDSDiscovery.AddDiscoveryServerToListTCP' \
      'BlackboxTests_DDS_PIM.TransportTCP/TransportTCP.send_resource_cleanup/TransportTCPv4' \
      'BlackboxTests_DDS_PIM.Discovery.ServerClientEnvironmentSetUp' \
      'BlackboxTests_DDS_PIM.TransportTCP/TransportTCP.TCPDomainHelloWorld_P0_P1_D0_D0/TransportTCPv6' \
      'BlackboxTests_DDS_PIM.TransportUDP/TransportUDP.DefaultMulticastLocatorsParticipant/TransportUDPv6' \
      'BlackboxTests_DDS_PIM.TransportUDP/TransportUDP.whitelisting_udp_localhost_multi/TransportUDPv4' \
      'BlackboxTests_DDS_PIM.DDSDiscovery.ServerClientEnvironmentSetUpDNS'; do
      re=$(printf '%s' "$t" | sed 's/[.]/\\./g')
      s=$(date +%s); r=$(cd $B && eval ctest -R "'^$re\$'" $CT 2>&1 | grep -E 'tests passed|No tests were found' | head -1)
      echo "$t => ${r:-?} ($(( $(date +%s)-s ))s)"
    done
    echo CHECK_DONE
  } 2>&1 | log check ;;

suite)
  unset ROS_DISCOVERY_SERVER
  CT=$(meta_args ctest-args)
  SJ=${SUITE_J:-16}; RT=${RECHECK_TIMEOUT:-120}
  { echo "== $(date -u +%FT%TZ) suite: BlackboxTests_DDS_PIM, -j $SJ, then each failure alone once (timeout ${RT}s, not the recipe's 3x300s)"
    cd $B && eval ctest -R "'^BlackboxTests_DDS_PIM\\.'" $CT -j $SJ --output-junit $OUT/$H-all.xml 2>&1 | tee $OUT/$H-suite-raw.log |
      grep --line-buffered -oE '^ *[0-9]+/[0-9]+ Test +#[0-9]+: \S+ \.+ *\**[A-Za-z]+' | awk '{n++} n%100==0 || /Failed|Timeout/ {print; fflush()}'
    python3 - "$OUT/$H-all.xml" "$B" "$RT" <<'PY'
import subprocess, sys, re, shlex, xml.etree.ElementTree as ET, collections
xmlf, b, rt = sys.argv[1], sys.argv[2], sys.argv[3]
cases = ET.parse(xmlf).getroot().iter('testcase')
st = collections.Counter(); fails = []
for c in cases:
    n = c.get('name')
    if c.find('failure') is not None or c.get('status') not in (None, 'run'): fails.append(n)
    elif c.find('skipped') is not None: st['skipped'] += 1
    else: st['passed'] += 1
alone = []; still = []
print(f"side by side: {st['passed']} passed, {st['skipped']} skipped, {len(fails)} failed; rechecking those alone", flush=True)
for i, n in enumerate(fails, 1):
    r = subprocess.run(['ctest', '-R', '^' + re.escape(n) + '$', '--timeout', rt], cwd=b, capture_output=True, text=True).stdout
    ok = '100% tests passed' in r
    (alone if ok else still).append(n)
    print(f"  [{i}/{len(fails)}] {'passes alone' if ok else 'FAILS ALONE '} {n}", flush=True)
print(f"passed {st['passed']}, skipped by the reference {st['skipped']}, failed side by side {len(fails)}: "
      f"{len(alone)} passed alone, {len(still)} failed alone too")
for n in still: print('  FAILS ALONE', n)
PY
    echo SUITE_DONE
  } 2>&1 | log suite ;;

tp-sub|tp-pub)
  SEED=${2:?give the same SEED on both pods}
  export ROS_DISCOVERY_SERVER=${ROS_DISCOVERY_SERVER:-10.233.64.184:11811}  # no multicast between pods
  DSIP=${ROS_DISCOVERY_SERVER%:*}; DSPORT=${ROS_DISCOVERY_SERVER##*:}
  # the server runs on the pod whose address it is: started here, detached, when nothing listens on its port
  if hostname -I | tr ' ' '\n' | grep -qx "$DSIP" && ! ss -lun | grep -q ":$DSPORT "; then
    pkill -f fast-discovery-server 2>/dev/null
    setsid nohup fastdds discovery -i 0 -l "$DSIP" -p "$DSPORT" > $OUT/discovery-server.log 2>&1 < /dev/null &
    for i in $(seq 50); do ss -lun | grep -q ":$DSPORT " && break; sleep 0.2; done
  fi
  echo "discovery server $ROS_DISCOVERY_SERVER: $(ss -lun 2>/dev/null | grep -q ":$DSPORT " && echo 'listening here' || echo 'on another pod')"
  TP=$B/test/performance/throughput/ThroughputTest
  # Apollo's camera, from its driver configs: 1920x1080 YUYV = 4147200 bytes a frame, 20 fps
  # (50 ms), five cameras' rate (10 ms), and as fast as it goes (0)
  printf '4147200;1\n' > $OUT/payloads.csv; printf '50;10;0;\n' > $OUT/recoveries.csv
  NET="--data_sharing=off --shared_memory=off"  # between pods only the network is there
  if [ "$1" = tp-sub ]; then
    stdbuf -oL $TP subscriber -r reliable --seed=$SEED $NET 2>&1 | sed -u 's/\x1b\[[0-9;]*m//g' | log tp-sub
  else
    { echo "== $(date -u +%FT%TZ) tp-pub to $ROS_DISCOVERY_SERVER seed $SEED"
      stdbuf -oL $TP publisher -r reliable --seed=$SEED $NET -t 10 --file=$OUT/payloads.csv --recoveries_file=$OUT/recoveries.csv 2>&1 |
        sed -u 's/\x1b\[[0-9;]*m//g' | grep --line-buffered -vE '^\s*$|^-+$'
      echo TP_DONE
    } 2>&1 | log tp-pub
  fi ;;

*) sed -n 2,11p "$0" ;;
esac
