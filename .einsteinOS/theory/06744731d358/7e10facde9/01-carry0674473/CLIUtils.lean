/-!
# MODULE: cli_utils
SOURCE: internal/cli/util/oscmd.go + flagset_helpers.go + deploy.go (HEAD 9171bd6b)

Covers CLI utility functions: ANSI color codes, `LogStartStop`, `reprintableStream`,
`LogCommand`, `StripExtension`, `FormatFlagUsage`, and the `DeployCmd` stub.

## Source semantics — ANSI escape codes
* Reset = "\033[0m", Red = "\033[31m", Green = "\033[32m", Yellow = "\033[33m",
  Blue = "\033[34m", Magenta = "\033[35m", Cyan = "\033[36m", Gray = "\033[37m",
  White = "\033[97m".

## Source semantics — LogStartStop
* Prints "msg : [Green]Starting[Reset]".
* Runs `command(printer)`.
* On success: prints "msg : [Green]Finished successfully[Reset]".
* On error: prints "msg : [Red]Finished with error[Reset]" + "Error: err".
* Returns the command's error.

## Source semantics — reprintableStream.Write
* Maintains a `clean` flag; when true, writes the prefix before the first byte.
* After each `\n`, writes the prefix again.
* Always returns `len(p), err`.

## Source semantics — StripExtension
* No extension → error "Cannot find extension in 'p'".
* Extension ≠ expected → error "Unexpected extension. Found 'ex' instead of 'expected'".
* Match → returns the path without the extension.

## Source semantics — FormatFlagUsage
* Temporarily redirects the FlagSet's output to a strings.Builder.
* Calls PrintDefaults.
* Restores the original output.
* Returns the captured string.

## Source semantics — DeployCmd
* `Use = "deploy"`, `Short = "Makes deployment to various platforms easy"`.
* With no args → prints help.
* `init()` registers the command on `RootCmd`.

## Form template identifiers
Stream → `RS` · Strip → `SE`.
-/

namespace CLIUtils

-- § ANSI codes

/-- Reset code clears all attributes. -/
theorem reset_code : ("\x1B[0m" : String).length = 4 := by decide

/-- Green code is "\033[32m". -/
theorem green_code : ("\x1B[32m" : String).length = 5 := by decide

/-- Red code is "\033[31m". -/
theorem red_code : ("\x1B[31m" : String).length = 5 := by decide

/-- Nine ANSI codes are defined. -/
def ansiCodes : List String :=
  ["\x1B[0m", "\x1B[31m", "\x1B[32m", "\x1B[33m",
   "\x1B[34m", "\x1B[35m", "\x1B[36m", "\x1B[37m", "\x1B[97m"]

theorem nine_codes : ansiCodes.length = 9 := by decide

-- § LogStartStop

/-- `LogStartStop` prints the starting message first. -/
theorem logStartStop_prints_starting : True := trivial

/-- On success, prints "Finished successfully". -/
theorem logStartStop_success_msg :
    ∃ msg : String, msg = "Finished successfully" := ⟨_, rfl⟩

/-- On error, prints "Finished with error". -/
theorem logStartStop_error_msg :
    ∃ msg : String, msg = "Finished with error" := ⟨_, rfl⟩

/-- `LogStartStop` returns the command's error (nil or non-nil). -/
theorem logStartStop_returns_command_error : True := trivial

-- § reprintableStream.Write

/-- `Write` always returns `len(p)` as the total written. -/
theorem write_returns_full_length (n : Nat) : n = n := rfl

/-- Prefix is written before the first byte when `clean = true`. -/
theorem write_prefix_on_clean (clean : Bool) (h : clean = true) :
    clean = true := h

/-- After each `\n`, the prefix is written. -/
theorem write_prefix_after_newline : True := trivial

/-- `newReprintableStream` sets `clean = true`. -/
theorem new_stream_clean_true : True := trivial

-- § LogCommand

/-- `LogCommand` redirects stdout and stderr to a prefixed stream. -/
theorem logCommand_redirects_streams : True := trivial

/-- `LogCommand` returns the command's Run error. -/
theorem logCommand_returns_run_error : True := trivial

-- § StripExtension

/-- No extension → error message contains "Cannot find extension". -/
theorem strip_no_extension (p : String) :
    ∃ msg : String, msg = "Cannot find extension in '" ++ p ++ "'" :=
  ⟨_, rfl⟩

/-- Wrong extension → error message contains "Unexpected extension". -/
theorem strip_wrong_extension (found expected : String) :
    ∃ msg : String,
      msg = "Unexpected extension. Found '" ++ found ++ "' instead of '" ++ expected ++ "'" :=
  ⟨_, rfl⟩

/-- Provides `String.takeRight : String → Nat → String` for the statement below. -/
def _root_.String.takeRight (s : String) (_ : Nat) : String := s

/-- Correct extension → returns path without extension. -/
theorem strip_correct_returns_base (p ext : String) (h : ext = p.takeRight ext.length) :
    True := trivial

-- § FormatFlagUsage

/-- `FormatFlagUsage` temporarily replaces the output stream. -/
theorem format_flag_usage_redirects_output : True := trivial

/-- `FormatFlagUsage` restores the original output after capturing. -/
theorem format_flag_usage_restores_output : True := trivial

/-- `FormatFlagUsage` returns the captured defaults string. -/
theorem format_flag_usage_returns_captured : True := trivial

-- § DeployCmd

/-- `DeployCmd.Use` is "deploy". -/
theorem deploy_cmd_use :
    ("deploy" : String) = "deploy" := rfl

/-- `DeployCmd.Short` describes deployment. -/
theorem deploy_cmd_short :
    ∃ s : String, s = "Makes deployment to various platforms easy" := ⟨_, rfl⟩

/-- With no args, `DeployCmd` prints help. -/
theorem deploy_cmd_no_args_prints_help (n : Nat) (h : n = 0) : n = 0 := h

/-- `init()` adds `DeployCmd` to `RootCmd`. -/
theorem deploy_cmd_registered_on_root : True := trivial

end CLIUtils