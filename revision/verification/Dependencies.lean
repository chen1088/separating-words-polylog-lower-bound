import Lean

/-!
Make a small dependency diagram from the compiled proofs. The vertices
are selected declarations. For each of them, traverse all project
constants in its type and value, then remove edges that factor through
another selected vertex. Arrows point from dependencies to their users.
-/
open Lean

abbrev Vertex := Name × String × String

def models : List Vertex :=
  [(`DFA.Verification.Tables, "tab", "Classification data"),
   (`DFA.Verification.Coverage, "cov", "Degree data"),
   (`DFA.Revision.ClassicalData.registry, "reg", "Classical models"),
   (`DFA.Revision.Composition.primitive_series, "prim", "Primitive series"),
   (`DFA.Revision.natural_rows, "row", "Classical group tests"),
   (`DFA.Averaging.stable, "avg", "Finite averages"),
   (`DFA.DiameterProof.Packing.worst_bound, "diam", "Alternating diameter"),
   (`DFA.Deep.deep_tape, "deep", "Small actions"),
   (`DFA.Revision.total_price, "sum", "Calendar cost"),
   (`DFA.Revision.High.shorter, "combine", "Combine degree ranges"),
   (`DFA.Revision.Paper.transitive_diameter, "tran", "Transitive diameter"),
   (`DFA.Revision.Paper.permutation_bound, "perm", "Permutation identities")]

def consequences : List Vertex :=
  [(`DFA.Revision.Paper.permutation_bound, "perm", "Permutation identities"),
   (`DFA.pair_shortest_transfer, "maps", "Finite transfer"),
   (`DFA.Revision.Rank.code, "code", "Universal block code"),
   (`DFA.Revision.Rank.image, "reset", "Cut automaton"),
   (`DFA.Revision.Paper.identity_lengths, "length", "Identity lengths"),
   (`DFA.Revision.Paper.separation_bound, "states", "State lower bound"),
   (`DFA.Revision.Paper.rank_uniform, "rank", "Uniform rank bound"),
   (`DFA.Revision.Rank.comparison, "finite", "Finite rank comparison")]

partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  let some i := env.getModuleIdxFor? n | return
  unless (`DFA).isPrefixOf env.header.moduleNames[i]! do return
  let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
  modify fun seen => seen.insert n
  for m in ci.getUsedConstantsAsSet do visit env m

def chart (deps : NameMap NameSet) (vertices : List Vertex) : String := Id.run do
  let reaches (x y : Name) := x != y && ((deps.find? y).getD {}).contains x
  let mut lines := #["```mermaid", "flowchart TD"]
  for (_, id, label) in vertices do
    lines := lines.push s!"  {id}[\"{label}\"]"
  for (y, tail, _) in vertices do
    for (x, head, _) in vertices do
      if reaches x y && !vertices.any (fun z => reaches x z.1 && reaches z.1 y) then
        lines := lines.push s!"  {head} --> {tail}"
  return String.intercalate "\n" (lines.push "```").toList

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `DFA}] {}
  let mut deps : NameMap NameSet := {}
  for (n, _, _) in models ++ consequences do
    if deps.contains n then continue
    let (_, seen) ← (visit env n).run {}
    unless seen.contains n do throw (IO.userError s!"Unknown project declaration {n}")
    deps := deps.insert n seen
  let graphs := [chart deps models, chart deps consequences]
  match args with
  | [] => for g in graphs do IO.println g
  | [guide] =>
    let contents ← IO.FS.readFile guide
    for g in graphs do
      unless (contents.splitOn g).length == 2 do
        throw (IO.userError s!"Missing or repeated dependency diagram in {guide}\n{g}")
    IO.println "Both dependency diagrams agree with the compiled declarations."
  | _ => throw (IO.userError "Expected zero arguments or the path to PROOF.md")
