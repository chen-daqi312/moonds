# Commands, in order

```bash
# 1. install Fast-DDS 2.14.x (each pod; idempotent) — build.md
bash env/scripts/setup_fastdds.sh && . /etc/profile.d/fastdds.sh

# 2. the Discovery Server (cc-a2c4a1f8) — network.md
setsid nohup fastdds discovery -i 0 -l "$(hostname -I | awk '{print $1}')" -p 11811 > /root/ds.log 2>&1 &
ss -lun | grep 11811

# 3. the two pods talk (HelloWorld; subscriber first)
export ROS_DISCOVERY_SERVER=10.233.64.184:11811
/root/fastdds-trial/install/examples/cpp/dds/HelloWorldExample/bin/DDSHelloWorldExample subscriber   # cc-58e31738
/root/fastdds-trial/install/examples/cpp/dds/HelloWorldExample/bin/DDSHelloWorldExample publisher    # cc-a2c4a1f8
# expected: "Message HelloWorld 1..10 RECEIVED"

# 4. the reference's tests, by its CI's recipe — baseline.md
bash env/scripts/fdds_measure.sh env      # this machine's facts
bash env/scripts/fdds_measure.sh build    # tests built with the 18 arguments of build.md
bash env/scripts/fdds_measure.sh check    # the cases that differ by machine, one by one
bash env/scripts/fdds_measure.sh suite    # all of BlackboxTests_DDS_PIM; failures run again alone

# 5. throughput between the pods (same SEED on both; subscriber may start in either order)
bash env/scripts/fdds_measure.sh tp-sub 4242                               # cc-58e31738
bash env/scripts/fdds_measure.sh tp-pub 4242                               # cc-a2c4a1f8 (starts the server if down)
taskset -c "$(cat /sys/devices/system/node/node1/cpulist)" bash env/scripts/fdds_measure.sh tp-pub 4243   # pinned
```
Results go to `/root/fdds_results/<host>-<step>.txt`.
