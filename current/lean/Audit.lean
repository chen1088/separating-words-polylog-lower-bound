import SWP
import Lean

/-! Run with `lake env lean Audit.lean` from the Lean package directory. -/

open Lean Elab Command

namespace Audit

def foundations := #[`propext, `Quot.sound, `Classical.choice]
def groupInputs := #[`SWP.External.generalized_palfy_wolf,
  `SWP.External.outer_automorphisms_by_degree]

abbrev Names := Std.HashSet Name

/-- Check coverage in both directions, including files outside the main proof.
Scan private and generated declarations as well as public theorems. -/
def checkProject : CommandElabM Names := do
  let env ← getEnv
  let mut files : Names := { `SWP }
  for path in ← System.FilePath.walkDir "SWP" do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless env.header.moduleNames.contains mod do throwError m!"Unimported source {path}"
      files := files.insert mod
  let allowed := foundations ++ groupInputs
  let mut project : Names := {}
  let mut proofs : Nat := 0
  let mut classicalCount : Nat := 0
  let mut externalCount : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SWP).isPrefixOf mod do continue
    unless files.contains mod do throwError m!"Module without project source {mod}"
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError m!"No declaration for {n}"
      if project.contains n then continue
      project := project.insert n
      if ci.isTheorem then proofs := proofs + 1
      let deps ← collectAxioms n
      for ax in deps do
        unless allowed.contains ax do throwError m!"{n} depends on unapproved axiom {ax}"
      if deps.any foundations.contains then classicalCount := classicalCount + 1
      if deps.any groupInputs.contains then externalCount := externalCount + 1
  if proofs == 0 then throwError "No project theorems"
  logInfo m!"Checked {files.size} modules, {project.size} declarations and {proofs} theorems."
  logInfo m!"{classicalCount} declarations depend on Lean foundations and {externalCount} on cited axioms."
  return project

/-- Follow actual constants in types and proof terms, independently of imports. -/
def traceProof (project : Names) (label : String) (roots : Array Name)
    (checkCoverage := false) : CommandElabM Names := do
  let env ← getEnv
  let mut todo := roots
  let mut seen := Std.HashSet.ofArray roots
  let mut modules : Names := {}
  let mut proofs : Nat := 0
  for _ in [:project.size] do
    let some n := todo.back? | break
    todo := todo.pop
    let some info := env.find? n | throwError m!"Unknown declaration {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Unknown module for {n}"
    modules := modules.insert env.header.moduleNames[i.toNat]!
    if info.isTheorem then proofs := proofs + 1
    for d in info.getUsedConstantsAsSet do
      if project.contains d && !seen.contains d then
        seen := seen.insert d
        todo := todo.push d
  unless todo.isEmpty do throwError "Incomplete dependency trace"
  if checkCoverage then
    for mod in env.header.moduleNames do
      if (`SWP).isPrefixOf mod && mod != `SWP && !modules.contains mod &&
          !(`SWP.Foundations.Mathlib).isPrefixOf mod then
        throwError m!"No indexed proof uses {mod}"
  logInfo m!"{label} uses {seen.size} project declarations ({proofs} theorems) from {modules.size} modules."
  return seen

def checkEndpoints (project : Names) : CommandElabM Unit := do
  let separation := `SWP.RootCitations.Appendix.separation
  let length := `SWP.RootCitations.Appendix.root_length
  let main ← traceProof project "Theorem 1.1" #[separation]
  let root ← traceProof project "Lemma 8.24" #[length]
  for n in #[`SWP.RootCitations.Inputs.root, `SWP.RootMix.build] do
    unless main.contains n && root.contains n do throwError m!"Missing root construction {n}"
  let bhk := `SWP.PolynomialAlternatingDiameter
  unless main.contains `SWP.PolynomialAlternatingDiameter.short &&
      main.contains `SWP.PolynomialAlternatingDiameter.upper do
    throwError "Missing the deduction of the identity bound from A.17"
  let env ← getEnv
  for n in #[length, `SWP.RootCitations.Appendix.identity_lengths, separation] do
    let some ci := env.find? n | throwError m!"Unknown endpoint {n}"
    unless ci.type.getUsedConstantsAsSet.contains bhk == (n != length) do
      throwError m!"Unexpected A.17 hypothesis in the statement of {n}"
    let cited ← collectAxioms n
    let external := cited.filter fun ax => !foundations.contains ax
    unless external.size == groupInputs.size && groupInputs.all external.contains do
      throwError m!"Unexpected external dependencies of {n} are {external}"

/-- Check a numbered statement against the actual TeX environment and label. -/
def checkPaper (cell : String) : CommandElabM (String × String) := do
  let [link, rest] := cell.splitOn ") " | throwError m!"Malformed paper link {cell}"
  let [key, target] := link.splitOn "](" | throwError m!"Expected a link in {cell}"
  let key := (key.dropPrefix "[").toString
  let [file, pos] := target.splitOn "#L" | throwError m!"Missing TeX line for {key}"
  let some line := pos.toNat? | throwError m!"Bad TeX line for {key}"
  let [_, label, _] := rest.splitOn "`" | throwError m!"Missing TeX label for {key}"
  let manuscript := "../Superpolylogarithmic Lower Bound For the Separating Words Problem_v3.tex"
  unless file == manuscript.replace " " "%20" do
    throwError m!"Invalid TeX path {file}"
  let text := (← IO.FS.readFile manuscript).splitOn "\n"
  let lines := text.drop (line - 1)
  let some first := lines.head? | throwError m!"Bad statement location for {key}"
  let kinds := if key.startsWith "A." then ["externalresult"] else
    ["theorem", "proposition", "lemma", "corollary"]
  unless line > 0 && kinds.any (fun k => first.startsWith ("\\begin{" ++ k ++ "}")) &&
      (lines.take 2).any (fun l => l.contains ("\\label{" ++ label ++ "}")) do
    throwError m!"Stale paper link {key} at {target}"
  return (key, link ++ ")")

def checkLean (key cell : String) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut names := #[]
  for item in cell.splitOn "<br>" do
    let [name, target] := item.splitOn "`](" | throwError m!"Malformed Lean link {item}"
    let n := (name.dropPrefix "[`").toString.toName
    let some info := env.find? n | throwError m!"Missing Lean declaration {n}"
    unless key.startsWith "A." || info.isTheorem do throwError m!"{n} is not a theorem"
    let some idx := env.getModuleIdxFor? n | throwError m!"No declaring module for {n}"
    let some pos ← findDeclarationRangesCore? n | throwError m!"No location for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    let path := (toString mod).replace "." "/"
    unless (`SWP).isPrefixOf mod && target == s!"{path}.lean#L{pos.selectionRange.pos.line})" do
      throwError m!"Stale Lean link for {key} ({n})"
    names := names.push n
  return names

/-- Validate the theorem index in the Lean README independently of the proof-term trace.
Remove vertices without incoming citations, starting at Theorem 1.1. -/
def checkIndex (project : Names) : CommandElabM Unit := do
  let mut graph : Std.HashMap String (Array String) := {}
  let mut numbers : Std.HashSet String := {}
  let mut externalCount : Nat := 0
  let mut links : Array Name := #[]
  let mut beforeDiameter : Array Name := #[]
  let mut edges : Nat := 0
  for line in (← IO.FS.readFile "README.md").splitOn "\n" do
    unless line.startsWith "| [" && line.contains "<br>`" do continue
    let [_, paper, lean, deps, _] := line.splitOn "|" | throwError m!"Bad row {line}"
    let (key, link) ← checkPaper paper.trimAscii.toString
    if numbers.contains key then throwError m!"Duplicate result {key}"
    numbers := numbers.insert key
    let names ← checkLean key lean.trimAscii.toString
    let mut refs := #[]
    if key.startsWith "A." then
      externalCount := externalCount + 1
    else
      links := links ++ names
      if key != "1.1" && key != "2.1" then beforeDiameter := beforeDiameter ++ names
      unless deps.trimAscii == "—".toSlice do
        for dep in deps.trimAscii.toString.splitOn ", " do
          let ref := (dep.dropSuffix "†").toString
          if refs.contains ref then throwError m!"Repeated dependency {ref} for {key}"
          refs := refs.push ref
          edges := edges + 1
    graph := graph.insert link refs
  unless graph.size == 185 && externalCount == 17 && edges == 508 do
    throwError m!"Found {graph.size} results, {externalCount} external results and {edges} citations"
  for (_, refs) in graph do
    for dep in refs do
      unless graph.contains dep do throwError m!"Unknown paper dependency {dep}"
  for i in [:graph.size] do
    if graph.isEmpty then break
    let mut targets : Std.HashSet String := {}
    for (_, refs) in graph do
      for dep in refs do targets := targets.insert dep
    let roots := graph.keys.filter (fun k => !targets.contains k)
    if roots.isEmpty then throwError "Cycle in the manuscript citations"
    if i == 0 && !(roots.length == 1 && roots.head!.startsWith "[1.1]") then
      throwError m!"The paper graph must have unique root 1.1, found {roots}"
    for r in roots do graph := graph.erase r
  logInfo m!"Checked {links.size} theorem links, 168 internal rows, {externalCount} external rows and {edges} paper citations."
  let earlier ← traceProof project "The index excluding 1.1 and 2.1"
    (Std.HashSet.ofArray beforeDiameter).toArray
  if earlier.contains `SWP.PolynomialAlternatingDiameter then
    throwError "An indexed proof other than 1.1 or 2.1 depends on A.17"
  logInfo "A.17 is explicit in 2.1 and 1.1 and absent from every other indexed internal proof."
  discard <| traceProof project "The full theorem index" (Std.HashSet.ofArray links).toArray true

set_option maxHeartbeats 0 in
run_cmd do
  let project ← checkProject
  checkEndpoints project
  checkIndex project
end Audit

#print axioms SWP.RootCitations.Appendix.root_length
#print axioms SWP.RootCitations.Appendix.separation
