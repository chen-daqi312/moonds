/-!
# MODULE: thread_listen_impl
SOURCES: src/cpp/ThreadListen.cpp
Behaviour of `ThreadListen`: a UDP listening thread bound to the port of the first configured locator.

## Source semantics
* The constructor builds an unopened socket on the I/O service.
* `init_thread` does nothing when the locator list is empty; otherwise it binds a UDPv4 socket to the
  port of the FIRST locator (later locators are ignored), opens it, and starts the listen thread.
* `listen` loops forever: each iteration blocks in `receive_from`, stores the received byte count in the
  16-bit `msg.length` and logs it; received messages are not dispatched to any reader or writer.
* The destructor interrupts the thread.

## Form template identifiers
ThreadListen -> ThreadListen ; locList -> locList ; init_thread -> initThread ; listen -> listenStep ;
receive_from -> receive ; msg.length -> recvLen ; b_thread->interrupt -> destroy
-/

namespace ThreadListenImpl

-- § model
structure TL where
  locList : List Nat
  socketOpen : Bool
  boundPort : Option Nat
  running : Bool
  received : Nat
  lastLen : Nat
  dispatched : Nat

/-- Constructor: nothing open, nothing running. -/
def create (locs : List Nat) : TL :=
  { locList := locs, socketOpen := false, boundPort := none, running := false, received := 0,
    lastLen := 0, dispatched := 0 }

/-- `init_thread`. -/
def initThread (t : TL) : TL :=
  match t.locList with
  | [] => t
  | p :: _ => { t with socketOpen := true, boundPort := some p, running := true }

/-- 16-bit storage of the received byte count. -/
def recvLen (n : Nat) : Nat := n % 65536

/-- One iteration of `listen` receiving `n` bytes. -/
def listenStep (t : TL) (n : Nat) : TL :=
  { t with received := t.received + 1, lastLen := recvLen n }

/-- Run the loop over a list of datagram sizes. -/
def run : List Nat → TL → TL
  | [], t => t
  | n :: ns, t => run ns (listenStep t n)

/-- The destructor interrupts the thread. -/
def destroy (t : TL) : TL := { t with running := false }

-- § constructor
/-- A new listener has no open socket. -/
theorem create_closed (l : List Nat) : (create l).socketOpen = false := rfl
/-- A new listener is not running. -/
theorem create_idle (l : List Nat) : (create l).running = false := rfl
/-- A new listener has bound nothing. -/
theorem create_unbound (l : List Nat) : (create l).boundPort = none := rfl

-- § init_thread
/-- With no locators nothing happens. -/
theorem init_empty (t : TL) (h : t.locList = []) : initThread t = t := by
  unfold initThread
  rw [h]

/-- With a locator the socket is opened. -/
theorem init_opens (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).socketOpen = true := rfl

/-- With a locator the thread starts. -/
theorem init_starts (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).running = true := rfl

/-- The bound port is the first locator's port. -/
theorem init_binds_first (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).boundPort = some p := rfl

/-- Later locators do not influence the bound port. -/
theorem init_ignores_rest (p : Nat) (r1 r2 : List Nat) :
    (initThread (create (p :: r1))).boundPort = (initThread (create (p :: r2))).boundPort := rfl

/-- Without locators the thread is never started. -/
theorem init_empty_not_running : (initThread (create [])).running = false := rfl

-- § listen loop
/-- Each iteration counts one received datagram. -/
theorem listenStep_count (t : TL) (n : Nat) : (listenStep t n).received = t.received + 1 := rfl

/-- The stored length is the byte count modulo 2^16. -/
theorem listenStep_len (t : TL) (n : Nat) : (listenStep t n).lastLen = n % 65536 := rfl

/-- A datagram below 65536 bytes is stored faithfully. -/
theorem listenStep_len_faithful (t : TL) (n : Nat) (h : n < 65536) : (listenStep t n).lastLen = n :=
  Nat.mod_eq_of_lt h

/-- Receiving never dispatches to readers or writers. -/
theorem listenStep_no_dispatch (t : TL) (n : Nat) : (listenStep t n).dispatched = t.dispatched := rfl

/-- Receiving does not change the bound socket. -/
theorem listenStep_keeps_port (t : TL) (n : Nat) : (listenStep t n).boundPort = t.boundPort := rfl

/-- After `k` datagrams exactly `k` were counted. -/
theorem run_count (ns : List Nat) (t : TL) : (run ns t).received = t.received + ns.length := by
  induction ns generalizing t with
  | nil => rfl
  | cons n ns ih =>
    have := ih (listenStep t n)
    simp only [run]
    rw [this]
    show t.received + 1 + ns.length = t.received + (ns.length + 1)
    omega

/-- The loop never dispatches anything. -/
theorem run_no_dispatch (ns : List Nat) (t : TL) : (run ns t).dispatched = t.dispatched := by
  induction ns generalizing t with
  | nil => rfl
  | cons n ns ih =>
    simp only [run]
    rw [ih]
    rfl

/-- The loop has no end: it can always take one more datagram. -/
theorem run_extend (ns : List Nat) (n : Nat) (t : TL) :
    (run (ns ++ [n]) t).received = (run ns t).received + 1 := by
  rw [run_count, run_count]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

-- § destructor
/-- The destructor stops the thread. -/
theorem destroy_stops (t : TL) : (destroy t).running = false := rfl

/-- The destructor keeps the counters. -/
theorem destroy_keeps_received (t : TL) : (destroy t).received = t.received := rfl

end ThreadListenImpl