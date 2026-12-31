/-!
# MODULE: cdr_message_creator_interface
SOURCES: include/eprosimartps/CDRMessageCreator.h
Declaration of the `CDRMessageCreator` class: builders for the serialized RTPS header, the
submessage header, and for Data / Heartbeat / AckNack / Gap messages and submessages.

## Source semantics
* The class lives in `eprosima::rtps`, has a default constructor and a virtual destructor, and
  the file is guarded by `CDRMESSAGECREATOR_H_` (the `#include "rtps_all.h"` precedes the guard).
* Ten methods are declared, all returning `bool`.
* `createHeader(msg, H)` takes 2 parameters, `createSubmessageHeader(msg, SubMH, size)` takes 3.
* For each submessage kind K in {Data, Heartbeat, AckNack, Gap} there is a message builder
  `createMessageK(msg, guidprefix, SubM)` (3 parameters) and a submessage builder
  `createSubmessageK(submsg, SubM)` (2 parameters).

## Form template identifiers
CDRMessageCreator -> message_builder; createHeader -> build_rtps_header;
createSubmessageHeader -> build_submessage_header; createMessageK -> build_full_message;
createSubmessageK -> build_submessage.
-/

namespace EinsteinOS.CdrMessageCreatorInterface

/-- The four submessage kinds with builders in the header. -/
inductive SubmessageKind where
  | data | heartbeat | acknack | gap
  deriving DecidableEq

/-- Declared methods with their parameter counts. -/
def methods : List (String × Nat) :=
  [ ("createHeader", 2), ("createSubmessageHeader", 3),
    ("createMessageData", 3), ("createSubmessageData", 2),
    ("createMessageHeartbeat", 3), ("createSubmessageHeartbeat", 2),
    ("createMessageAcknack", 3), ("createSubmessageAcknack", 2),
    ("createMessageGap", 3), ("createSubmessageGap", 2) ]

def messageName : SubmessageKind → String
  | .data => "createMessageData"
  | .heartbeat => "createMessageHeartbeat"
  | .acknack => "createMessageAcknack"
  | .gap => "createMessageGap"

def submessageName : SubmessageKind → String
  | .data => "createSubmessageData"
  | .heartbeat => "createSubmessageHeartbeat"
  | .acknack => "createSubmessageAcknack"
  | .gap => "createSubmessageGap"

/-- Parameter count of a declared method. -/
def arity (n : String) : Option Nat := methods.lookup n

def includeGuard : String := "CDRMESSAGECREATOR_H_"
def namespacePath : List String := ["eprosima", "rtps"]
def hasVirtualDestructor : Bool := true
def hasDefaultConstructor : Bool := true

/-- Every method returns `bool`. -/
def returnsBool (_ : String) : Bool := true

/-- Ten methods are declared. -/
theorem methods_length : methods.length = 10 := rfl

/-- Method names are pairwise distinct. -/
theorem method_names_nodup : (methods.map Prod.fst).Nodup := by decide

/-- The include guard name. -/
theorem include_guard : includeGuard = "CDRMESSAGECREATOR_H_" := rfl

/-- The class is in `eprosima::rtps`. -/
theorem class_namespace : namespacePath = ["eprosima", "rtps"] := rfl

/-- The destructor is virtual. -/
theorem destructor_virtual : hasVirtualDestructor = true := rfl

/-- The class has a default constructor. -/
theorem default_constructor : hasDefaultConstructor = true := rfl

/-- `createHeader` takes two parameters. -/
theorem createHeader_arity : arity "createHeader" = some 2 := by decide

/-- `createSubmessageHeader` takes three parameters (msg, header, size). -/
theorem createSubmessageHeader_arity : arity "createSubmessageHeader" = some 3 := by decide

/-- Every kind has a message builder with three parameters. -/
theorem message_builder_arity (k : SubmessageKind) : arity (messageName k) = some 3 := by
  cases k <;> decide

/-- Every kind has a submessage builder with two parameters. -/
theorem submessage_builder_arity (k : SubmessageKind) : arity (submessageName k) = some 2 := by
  cases k <;> decide

/-- A message builder takes exactly one more parameter (the guid prefix) than its submessage builder. -/
theorem message_has_extra_guidprefix (k : SubmessageKind) :
    arity (messageName k) = (arity (submessageName k)).map (· + 1) := by
  cases k <;> decide

/-- Every message builder name is declared. -/
theorem message_builders_declared (k : SubmessageKind) :
    (messageName k, 3) ∈ methods := by
  cases k <;> decide

/-- Every submessage builder name is declared. -/
theorem submessage_builders_declared (k : SubmessageKind) :
    (submessageName k, 2) ∈ methods := by
  cases k <;> decide

/-- All declared methods return bool. -/
theorem all_return_bool : ∀ m ∈ methods, returnsBool m.1 = true := by
  intro m _; rfl

end EinsteinOS.CdrMessageCreatorInterface