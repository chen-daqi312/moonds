#!/bin/bash
# Fast-DDS 2.14.x + Fast-CDR 2.2.x + foonathan_memory + Asio 1.21 -> /root/fastdds-trial/install
# Reproduces the steps that worked in einsteinos_fastdds.md; safe to run again (skips what is done).
set -u
R=/root/fastdds-trial; P=$R/install; J=$(nproc)
[ -r /etc/profile.d/proxy.sh ] && . /etc/profile.d/proxy.sh

write_profile() {
  cat > /etc/profile.d/fastdds.sh <<EOF
export PATH="$P/bin:\$PATH"
export LD_LIBRARY_PATH="$P/lib:\${LD_LIBRARY_PATH:-}"
EOF
  grep -q profile.d/fastdds.sh /root/.bashrc || echo '[ -r /etc/profile.d/fastdds.sh ] && . /etc/profile.d/fastdds.sh' >> /root/.bashrc
}

done_check() {
  [ -x $P/bin/fast-discovery-server ] && [ -x $P/examples/cpp/dds/HelloWorldExample/bin/DDSHelloWorldExample ]
}

if done_check; then
  write_profile; echo '[OK] fastdds already installed'; echo FASTDDS_DONE; exit 0
fi

# Ubuntu 20.04's libasio-dev is 1.12.2 and Fast-DDS 2.14 needs >= 1.13, so Asio comes from git below.
PKGS="cmake g++ libtinyxml2-dev libssl-dev python3 git"
apt-get install -y $PKGS >/dev/null 2>&1 || { apt-get update >/dev/null && apt-get install -y $PKGS >/dev/null; } \
  || { echo '[FAIL] apt-get install'; exit 1; }

# The proxy broke clones ("curl 16 Error in the HTTP2 framing layer", hangs): HTTP/1.1, depth 1,
# through the proxy first and directly second, like bootstrap.sh does for einsteinOS.
noproxy() { env -u ALL_PROXY -u all_proxy -u HTTPS_PROXY -u https_proxy -u HTTP_PROXY -u http_proxy "$@"; }
clone() { # dir branch-or-empty url
  local d=$1 b=$2 u=$3 i
  [ -d "$R/$d/.git" ] && return 0
  local args=(-c http.version=HTTP/1.1 clone -q --depth 1); [ -n "$b" ] && args+=(-b "$b")
  for i in 1 2 3; do
    git "${args[@]}" "$u" "$R/$d" && return 0; rm -rf "${R:?}/$d"
    noproxy git "${args[@]}" "$u" "$R/$d" && return 0; rm -rf "${R:?}/$d"
  done
  echo "[FAIL] clone $u"; return 1
}

# cmake configure+install, logged; foonathan_memory_vendor clones foonathan/memory itself during
# the build, so a failed build is tried once more without the proxy.
build() { # dir extra-cmake-args...
  local d=$1; shift; local log=$R/build_$d.log
  for run in "" noproxy; do
    rm -rf "$R/build/$d"
    $run cmake -S "$R/$d" -B "$R/build/$d" -DCMAKE_INSTALL_PREFIX=$P -DCMAKE_PREFIX_PATH=$P "$@" > "$log" 2>&1 \
      && $run cmake --build "$R/build/$d" -j"$J" --target install >> "$log" 2>&1 && { echo "[OK] $d"; return 0; }
  done
  echo "[FAIL] build $d — last lines of $log:"; tail -20 "$log"; return 1
}

mkdir -p $R
clone foonathan_memory_vendor ""          https://github.com/eProsima/foonathan_memory_vendor.git || exit 1
clone Fast-CDR                2.2.x       https://github.com/eProsima/Fast-CDR.git                || exit 1
clone Fast-DDS                2.14.x      https://github.com/eProsima/Fast-DDS.git                || exit 1
clone asio                    asio-1-21-0 https://github.com/chriskohlhoff/asio.git               || exit 1

build foonathan_memory_vendor -DBUILD_SHARED_LIBS=ON || exit 1
build Fast-CDR                -DBUILD_SHARED_LIBS=ON || exit 1
build Fast-DDS -DCOMPILE_EXAMPLES=ON -DAsio_INCLUDE_DIR=$R/asio/asio/include || exit 1

done_check || { echo '[FAIL] binaries missing after install'; exit 1; }
write_profile
ls $P/bin | grep -i 'fastdds\|discovery'
echo "this pod: $(hostname -I | awk '{print $1}')"
echo FASTDDS_DONE
