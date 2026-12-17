import Lean
import Lean.Replay

/-!
Standalone verification utility for Lean 4.19.0. Select every theorem from the
project modules, check their axiom dependencies, then ask Lean's kernel to
check them again with only Init.Prelude preloaded. This utility is not imported
by the construction.
-/
open Lean

def roots : List Name :=
  [`DFA.DiameterProof.Cubic.short_section,
   `DFA.DiameterProof.Cubic.Chain.chart,
   `DFA.DiameterProof.Cubic.station_large,
   `DFA.DiameterProof.Cubic.orbit_lift,
   `DFA.DiameterProof.Cubic.common_set,
   `DFA.DiameterProof.Cubic.Chart.correct,
   `DFA.DiameterProof.Cubic.Chart.descend,
   `DFA.DiameterProof.Cubic.Chain.advance,
   `DFA.DiameterProof.Cubic.Run.phase,
   `DFA.DiameterProof.Cubic.cost_of_local,
   `DFA.DiameterProof.Cubic.series_charge,
   `DFA.DiameterProof.Cubic.transitive,
   `DFA.DiameterProof.Cubic.worst_cubic,
   `DFA.DiameterProof.Cubic.alternating_diameter,
   `DFA.DiameterProof.Cubic.transitive_diameter,
   `DFA.DiameterProof.Cubic.Affine.section_size,
   `DFA.DiameterProof.Cubic.Affine.affine_bound,
   `DFA.DiameterProof.Cubic.Factors.one_factor,
   `DFA.DiameterProof.Cubic.Factors.reduced_bound,
   `DFA.DiameterProof.Cubic.Factors.shrink,
   `DFA.DiameterProof.Cubic.alternating_quotients,
   `DFA.Cubic.simple_degree,
   `DFA.Cubic.kohl,
   `DFA.Cubic.order_count,
   `DFA.Cubic.alternating,
   `DFA.Cubic.transitive_groups,
   `DFA.Cubic.diameter_input,
   `DFA.Cubic.permutation_bound,
   `DFA.Cubic.identity_lengths,
   `DFA.Cubic.balanced_identities,
   `DFA.Cubic.integer_separation,
   `DFA.Cubic.separation_bound,
   `DFA.Cubic.family_bound,
   `DFA.Cubic.family_superpolylog,
   `DFA.Cubic.superpolylog,
   `DFA.Cubic.short_word_ranks,
   `DFA.Cubic.rank_fraction,
   `DFA.pair_bound,
   `DFA.pair_shortest_transfer,
   `DFA.separation_threshold,
   `DFA.TransformationLaw.small_image,
   `DFA.two_letter_images,
   `DFA.prefix_rank_bound,
   `DFA.prefix_rank_log,
   `DFA.Selector.Depth.count,
   `DFA.Bounds.natural_price,
   `DFA.Stream.natural_mask,
   `DFA.Linear.universal_gate,
   `DFA.Uniform.open_inverse,
   `DFA.Splitting.period_tree,
   `DFA.Rows.Color.paint,
   `DFA.Rows.Color.sound,
   `DFA.Rows.Color.control,
   `DFA.Physical.Grid.left_child,
   `DFA.Physical.Grid.right_child,
   `DFA.Physical.schedule,
   `DFA.Uniform.comparison,
   `DFA.Assembly.captured,
   `DFA.Assembly.direct_cost,
   `DFA.Verification.OrderCoverage.orders,
   `DFA.Verification.scaled_input,
   `DFA.SharpInput.witnesses]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Inspect the dependencies of all terms, including the prelude. -/
def inspect (src : Environment) (label : String) (names : List Name) : IO Unit := do
  let visit : CollectAxioms.M Unit := do
    for n in names do CollectAxioms.collect n
  let (_, state) := (visit.run src).run {}
  for n in state.axioms do
    unless permitted.contains n do
      throw (IO.userError s!"Unexpected axiom {n} in {label}")
  IO.println s!"{label} axiom dependencies: {state.axioms}"

abbrev Decls := Std.HashMap Name ConstantInfo

partial def gather (src pre : Environment) (n : Name) : StateT Decls IO Unit := do
  if pre.contains n || (← get).contains n then return
  let some ci := src.find? n | throw (IO.userError s!"Missing declaration {n}")
  if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe dependency {n}")
  if let .axiomInfo _ := ci then
    unless permitted.contains n do
      throw (IO.userError s!"Unexpected axiom {n}")
  modify fun s => s.insert n ci
  for d in ci.getUsedConstantsAsSet do gather src pre d
  if let .inductInfo info := ci then
    for d in info.all do gather src pre d

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `DFA}] {}
  let pre ← importModules #[{module := `Init.Prelude}] {}
  -- Select by defining module. This includes private and generated lemmas
  -- regardless of namespace, including those unused in the main argument.
  let mut project : NameSet := {}
  let mut logical : NameSet := {}
  let mut compilerAux := 0
  let mut modules := 0
  for i in [:src.header.moduleNames.size] do
    let m := src.header.moduleNames[i]!
    unless (`DFA).isPrefixOf m do continue
    modules := modules + 1
    let mut count := 0
    for c in src.header.moduleData[i]!.constants do
      -- Compiler auxiliaries marked unsafe or partial are not logical
      -- declarations. Any dependency on one is rejected by gather.
      if let .axiomInfo _ := c then
        if c.isUnsafe then
          -- In Lean 4.19 the compiler registers erased lambdas and
          -- specializations as unsafe declarations of this kind.
          let .str _ suffix := c.name
            | throw (IO.userError s!"Unknown compiler declaration {c.name}")
          unless ["_elambda_", "_spec_"].any (fun p =>
              suffix.startsWith p && (suffix.drop p.length).toNat?.isSome) do
            throw (IO.userError s!"Unknown compiler declaration {c.name}")
          compilerAux := compilerAux + 1
        else
          throw (IO.userError s!"Project axiom {c.name}")
      if !c.isUnsafe && !c.isPartial then
        logical := logical.insert c.name
      if let .thmInfo _ := c then
        if c.isUnsafe || c.isPartial then throw (IO.userError s!"Unsafe theorem {c.name}")
        unless project.contains c.name do
          project := project.insert c.name
          count := count + 1
    IO.println s!"Project module {m}: {count} theorem declarations"
  IO.println s!"Excluded {compilerAux} unsafe compiler placeholders outside the logical declarations."
  let total := project.toList.length
  if total == 0 then throw (IO.userError "No project theorems")
  for root in roots do
    unless project.contains root do throw (IO.userError s!"Missing project theorem {root}")
    IO.println s!"Selected {root}"
  inspect src "All project declarations" logical.toList
  for n in roots do
    inspect src s!"Theorem {n}" [n]
  let gatherAll : StateT Decls IO Unit := do
    for n in logical do gather src pre n
  let (_, declarations) ← gatherAll.run {}
  IO.println s!"Included {logical.toList.length} project declarations."
  IO.println s!"Replaying {declarations.size} declarations beyond Init.Prelude"
  -- Lean 4.19 tracks private names within one module at a time. Recreate
  -- these module boundaries while retaining the checked kernel environment.
  let mut parts : Std.HashMap Nat Decls := {}
  for (n,ci) in declarations do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    parts := parts.insert i ((parts.getD i {}).insert n ci)
  let mut checked := pre
  for i in [:src.header.moduleNames.size] do
    if let some sectionDecls := parts[i]? then
      let next ← Environment.replay sectionDecls checked
      checked := Environment.ofKernelEnv next.toKernelEnv
  for (n,ci) in declarations do
    let some verified := checked.toKernelEnv.find? n
      | throw (IO.userError s!"Missing after replay {n}")
    if verified.type != ci.type then throw (IO.userError s!"Type mismatch for {n}")
  for n in logical do
    unless (checked.toKernelEnv.find? n).isSome do
      throw (IO.userError s!"Missing replay result {n}")
  IO.println s!"Kernel replay accepted all {total} theorem declarations in {modules} project modules."
