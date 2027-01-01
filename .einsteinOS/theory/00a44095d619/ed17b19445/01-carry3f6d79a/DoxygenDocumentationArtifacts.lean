/-!
# MODULE: doxygen_documentation_artifacts
SOURCES: output/doxygen/html/eprosimartps__version_8h_source.html, output/doxygen/html/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.html, output/doxygen/html/index.html, output/doxygen/html/installdox, output/doxygen/html/modules.html, output/doxygen/html/navtree.css, output/doxygen/html/resize.js, output/doxygen/html/search/search.css, output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t-members.html, output/doxygen/html/structeprosima_1_1rtps_1_1_topic_kind__t-members.html, output/doxygen/html/tabs.css, output/doxygen/latex/refman.tex
Generated Doxygen output of the reference snapshot. None of it is compiled into the library, so
moonds ports none of it; this module records the facts these files state about the library
(version, module tree, documented classes and members) and the behaviour of the doc-site scripts
and styles, so that moonds' own documentation can be checked against them.

## Source semantics
* The version header states VERSION_STR "0.0.1" with major 0, minor 0, release 1, and every page
  shows project "eProsima RTPS", version 0.0.1.
* The module tree has one top group, the API reference, with one child, Exceptions; the
  Exceptions page names the API reference as its parent group.
* GUID_t documents exactly the members entityId and guidPrefix; TopicKind_t exactly value.
* resize.js: readCookie returns the stored value of "doxygen_<name>", or 0 when absent;
  writeCookie does nothing for an undefined value and otherwise defaults the expiry to ten years
  (although its comment says one week); the content margin is the side-nav width plus the 6px
  handle; the content height is the window height minus header and footer.
* navtree.css gives the side navigation a 300px width; tabs.css sizes tab rows 13px, 10px, 9px;
  search.css fits the 116px search field with its 20px margin and 4px padding inside the 170px box.
* installdox fails when a tag file has no substitute; otherwise it rewrites every selected file
  (.html, .svg, navtree.js by default) through a temporary .bak copy that is removed afterwards.
* refman.tex documents 33 distinct classes and structures, including every class declared in the
  headers of this snapshot.

## Form template identifiers
VERSION_STR / VERSION_MAJOR / VERSION_MINOR / VERSION_RELEA → versionStr / vMajor / vMinor /
vRelease; module tree → moduleTree; member lists → guidMembers / topicKindMembers; readCookie /
writeCookie / resizeWidth / resizeHeight → readCookie / writeCookie / contentMargin /
contentHeight; installdox → installdoxRun / selectFile / rewriteFile; refman class inputs →
refmanClasses.
-/

namespace MoonDDS.Docs

-- § Version

/-- VERSION_MAJOR, VERSION_MINOR, VERSION_RELEA. -/
def vMajor : Nat := 0
/-- Minor version. -/
def vMinor : Nat := 0
/-- Release number. -/
def vRelease : Nat := 1
/-- VERSION_STR. -/
def versionStr : String := "0.0.1"
/-- The project number shown on every page. -/
def projectNumber : String := "0.0.1"
/-- The project name shown on every page. -/
def projectName : String := "eProsima RTPS"

/-- VERSION_STR is major.minor.release. -/
theorem versionStr_eq : versionStr = toString vMajor ++ "." ++ toString vMinor ++ "." ++ toString vRelease := by
  decide

/-- The pages show the same version as the version header. -/
theorem projectNumber_eq : projectNumber = versionStr := rfl

/-- The version is 0.0.1, i.e. pre-1.0. -/
theorem version_values : vMajor = 0 ∧ vMinor = 0 ∧ vRelease = 1 := ⟨rfl, rfl, rfl⟩

-- § Module tree and member lists

/-- A documentation group with its children. -/
inductive Group
  | node (name : String) (children : List Group)

/-- The group's name. -/
def Group.name : Group → String
  | .node n _ => n

/-- The module tree of modules.html. -/
def moduleTree : Group := .node "eProsima RTPS API Reference" [.node "Exceptions" []]

/-- The parent named by the Exceptions page ("ingroups"). -/
def exceptionsParent : String := "eProsima RTPS API Reference"

/-- The tree has the API reference at the top with Exceptions as its only child. -/
theorem moduleTree_shape :
    moduleTree.name = "eProsima RTPS API Reference" ∧
    (match moduleTree with | .node _ cs => cs.map Group.name) = ["Exceptions"] := ⟨rfl, rfl⟩

/-- The Exceptions page and the module tree agree on its parent. -/
theorem exceptions_parent_consistent : exceptionsParent = moduleTree.name := rfl

/-- GUID_t members. -/
def guidMembers : List String := ["entityId", "guidPrefix"]
/-- TopicKind_t members. -/
def topicKindMembers : List String := ["value"]

/-- GUID_t has exactly two documented members, prefix and entity id. -/
theorem guidMembers_spec : guidMembers.length = 2 ∧ "guidPrefix" ∈ guidMembers ∧ "entityId" ∈ guidMembers := by
  decide

/-- A GUID is the 12-byte prefix followed by the 4-byte entity id: 16 bytes. -/
theorem guid_size : 12 + 4 = 16 := rfl

/-- TopicKind_t has exactly one documented member. -/
theorem topicKindMembers_spec : topicKindMembers = ["value"] := rfl

-- § resize.js

/-- Cookie jar as name/value pairs. -/
abbrev Jar := List (String × String)

/-- The cookie namespace. -/
def cookieNamespace : String := "doxygen"

/-- readCookie: the value stored under "doxygen_<name>", or "0" when absent. -/
def readCookie (jar : Jar) (name : String) : String :=
  match jar.find? (·.1 == cookieNamespace ++ "_" ++ name) with
  | some p => p.2
  | none => "0"

/-- writeCookie: nothing for an undefined value, otherwise store (overriding older values). -/
def writeCookie (jar : Jar) (name : String) (val : Option String) : Jar :=
  match val with
  | none => jar
  | some v => (cookieNamespace ++ "_" ++ name, v) :: jar

/-- readCookie on an empty jar is 0. -/
theorem readCookie_absent (name : String) : readCookie [] name = "0" := rfl

/-- A written value is read back. -/
theorem write_read_cookie (jar : Jar) (name v : String) : readCookie (writeCookie jar name (some v)) name = v := by
  simp [readCookie, writeCookie]

/-- Writing an undefined value changes nothing. -/
theorem writeCookie_undefined (jar : Jar) (name : String) : writeCookie jar name none = jar := rfl

/-- The default expiry in milliseconds: 10 · 365 · 24 · 60 · 60 · 1000. -/
def defaultExpiryMs : Nat := 10 * 365 * 24 * 60 * 60 * 1000

/-- One week in milliseconds, as the source comment claims. -/
def oneWeekMs : Nat := 7 * 24 * 60 * 60 * 1000

/-- The default expiry is ten years (315 360 000 000 ms), not the one week its comment says. -/
theorem defaultExpiry_is_ten_years : defaultExpiryMs = 315360000000 ∧ defaultExpiryMs ≠ oneWeekMs ∧
    defaultExpiryMs = 3650 * (oneWeekMs / 7) := by decide

/-- Width of the drag handle accounted for in the margin. -/
def handleWidth : Nat := 6

/-- resizeWidth / restoreWidth: content margin from the side-nav width. -/
def contentMargin (sidenavWidth : Nat) : Nat := sidenavWidth + handleWidth

/-- resizeHeight: window height minus header and footer (never below 0). -/
def contentHeight (window header footer : Nat) : Nat := window - header - footer

/-- The content always starts right after the side navigation and its handle. -/
theorem contentMargin_gt (w : Nat) : w < contentMargin w ∧ contentMargin w - w = 6 := by
  simp [contentMargin, handleWidth]

/-- Content plus header plus footer fill the window when it is tall enough. -/
theorem contentHeight_fill (win h f : Nat) (hw : h + f ≤ win) : contentHeight win h f + h + f = win := by
  simp [contentHeight]; omega

-- § Style sheets

/-- navtree.css side-nav width (px). -/
def sideNavWidth : Nat := 300
/-- navtree.css resize-handle width (px), ".ui-resizable-e". -/
def cssHandleWidth : Nat := 6

/-- The script's handle allowance matches the style sheet; the default margin is 306px. -/
theorem handle_consistent : cssHandleWidth = handleWidth ∧ contentMargin sideNavWidth = 306 := ⟨rfl, rfl⟩

/-- tabs.css font sizes (px) of .tabs, .tabs2, .tabs3. -/
def tabFont : Nat × Nat × Nat := (13, 10, 9)

/-- Deeper tab rows use strictly smaller fonts. -/
theorem tabFont_decreasing : tabFont.1 > tabFont.2.1 ∧ tabFont.2.1 > tabFont.2.2 := by decide

/-- search.css: box width, field width, field margin-left, field padding-left (px). -/
def searchBox : Nat × Nat × Nat × Nat := (170, 116, 20, 4)

/-- The search field with its margin and padding fits inside the search box. -/
theorem searchField_fits : searchBox.2.1 + searchBox.2.2.1 + searchBox.2.2.2 ≤ searchBox.1 := by decide

-- § installdox

/-- installdox outcome. -/
inductive Outcome | ok (rewritten : List String) | usageError
  deriving DecidableEq, Repr

/-- Whether a character list occurs inside another (Perl's unanchored match). -/
def containsSub (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | c :: cs => pat.isPrefixOf (c :: cs) || containsSub pat cs

/-- Default file selection: names containing ".html" or ".svg", or containing "navtree.js". -/
def selectFile (f : String) : Bool :=
  containsSub ".html".toList f.toList || containsSub ".svg".toList f.toList ||
    containsSub "navtree.js".toList f.toList

/-- Run: fail if any tag has an empty substitute, else rewrite each selected file. -/
def installdoxRun (subst : List (String × String)) (files : List String) : Outcome :=
  if subst.any (·.2 == "") then .usageError else .ok (files.filter selectFile)

/-- A file system as a list of names; rewriting goes through a temporary .bak copy. -/
def rewriteFile (fs : List String) (f : String) : List String :=
  let renamed := (fs.filter (· != f)) ++ [f ++ ".bak"]   -- rename f → f.bak
  let written := renamed ++ [f]                          -- write new f
  written.filter (· != f ++ ".bak")                       -- unlink f.bak

/-- A tag without substitute makes installdox stop with usage. -/
theorem installdox_missing_subst (subst : List (String × String)) (files : List String)
    (h : ∃ p ∈ subst, p.2 = "") : installdoxRun subst files = .usageError := by
  obtain ⟨p, hp, he⟩ := h
  have : subst.any (·.2 == "") = true := List.any_eq_true.mpr ⟨p, hp, by simp [he]⟩
  simp [installdoxRun, this]

/-- With all substitutes given, exactly the selected files are rewritten. -/
theorem installdox_selects (subst : List (String × String)) (files : List String)
    (h : ∀ p ∈ subst, p.2 ≠ "") : installdoxRun subst files = .ok (files.filter selectFile) := by
  have : subst.any (·.2 == "") = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hc
    exact h p hp (by simpa using he)
  simp [installdoxRun, this]

/-- The default selection takes pages, vector images and navtree.js, and skips style sheets. -/
theorem selectFile_examples : selectFile "index.html" = true ∧ selectFile "navtree.js" = true ∧
    selectFile "graph.svg" = true ∧ selectFile "tabs.css" = false := by decide

/-- After rewriting, the file still exists and no .bak copy is left behind. -/
theorem rewriteFile_clean (fs : List String) (f : String) :
    f ∈ rewriteFile fs f ∧ (f ++ ".bak") ∉ rewriteFile fs f := by
  have hne : f ≠ f ++ ".bak" := by
    intro he
    have := congrArg String.length he
    simp at this
  constructor
  · simp [rewriteFile, hne]
  · simp [rewriteFile]

-- § refman.tex

/-- The classes and structures documented by refman.tex, in input order. -/
def refmanClasses : List String :=
  ["CacheChange_t", "CDRMessage", "CDRMessage_t", "CDRMessageCreator", "Endpoint", "EntityId_t",
   "GUID_t", "GuidPrefix_t", "Header_t", "HistoryCache", "Locator_t", "MessageReceiver",
   "Parameter_t", "Participant", "ProtocolVersion_t", "ReaderLocator", "RTPSReader", "RTPSWriter",
   "SequenceNumber_t", "SequenceNumberSet_t", "SerializedPayload_t", "StatelessWriter",
   "SubmessageHeader_t", "SubmsgAcknack_t", "SubmsgData_t", "SubmsgGap_t", "SubmsgHeartbeat_t",
   "SubmsgInfoTS_t", "ThreadListen", "ThreadSend", "Time_t", "TopicKind_t", "WriterParams_t"]

/-- Classes declared in the headers of this snapshot. -/
def headerClasses : List String :=
  ["CDRMessage", "CDRMessageCreator", "HistoryCache", "MessageReceiver", "Participant",
   "Header_t", "SubmessageHeader_t", "SubmsgData_t", "SubmsgHeartbeat_t", "SubmsgAcknack_t",
   "SubmsgGap_t", "SubmsgInfoTS_t", "CDRMessage_t", "StatelessWriter"]

/-- refman documents 33 distinct classes. -/
theorem refman_count : refmanClasses.length = 33 ∧ refmanClasses.Nodup := by decide

/-- Every class declared in the snapshot's headers is documented. -/
theorem refman_covers_headers : ∀ c ∈ headerClasses, c ∈ refmanClasses := by decide

/-- The chapters of refman.tex, in order. -/
def refmanChapters : List String :=
  ["eProsima RTPS Implementation", "Module Index", "Class Index", "Class Index",
   "Module Documentation", "Class Documentation"]

/-- Six chapters, the class index appearing twice (hierarchy and annotated list). -/
theorem refman_chapters : refmanChapters.length = 6 ∧ refmanChapters.count "Class Index" = 2 := by decide

-- § Page titles

/-- The pages of this snapshot and the project name / number each one shows. -/
def pageHeaders : List (String × String × String) :=
  [("eprosimartps__version_8h_source.html", "eProsima RTPS", "0.0.1"),
   ("group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.html", "eProsima RTPS", "0.0.1"),
   ("index.html", "eProsima RTPS", "0.0.1"),
   ("modules.html", "eProsima RTPS", "0.0.1"),
   ("structeprosima_1_1rtps_1_1_g_u_i_d__t-members.html", "eProsima RTPS", "0.0.1"),
   ("structeprosima_1_1rtps_1_1_topic_kind__t-members.html", "eProsima RTPS", "0.0.1")]

/-- Every page shows project "eProsima RTPS", version 0.0.1. -/
theorem every_page_same_project : ∀ p ∈ pageHeaders, p.2.1 = projectName ∧ p.2.2 = versionStr := by
  decide

end MoonDDS.Docs