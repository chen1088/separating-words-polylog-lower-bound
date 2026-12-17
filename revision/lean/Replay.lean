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
  [`DFA.Revision.Paper.separation_bound,
   `DFA.Revision.Paper.extrema,
   `DFA.Revision.Paper.identity_lengths,
   `DFA.Revision.Paper.balanced_identities,
   `DFA.Revision.Paper.permutation_bound,
   `DFA.Revision.Paper.transformation_bound,
   `DFA.Revision.Paper.integer_separation,
   `DFA.Revision.Paper.family_bound,
   `DFA.Revision.Paper.superpolylog,
   `DFA.Revision.Paper.rank_uniform,
   `DFA.Revision.Paper.rank_fraction,
   `DFA.Revision.Paper.tips,
   `DFA.Revision.Paper.transitive_diameter,
   `DFA.Revision.Paper.alternating_diameter,
   `DFA.Revision.permutation_iff,
   `DFA.Revision.transformation_iff,
   `DFA.Revision.permutation_minimum,
   `DFA.Revision.transformation_minimum,
   `DFA.Revision.balanced_permutation,
   `DFA.Revision.length_comparison,
   `DFA.Revision.transfer,
   `DFA.Revision.invert,
   `DFA.Revision.Inverted.real_bound,
   `DFA.balanced,
   `DFA.law_iff_automata,
   `DFA.Search.price_automata,
   `DFA.Search.pair_valid,
   `DFA.Search.bounds,
   `DFA.Revision.Rank.comparison,
   `DFA.Revision.Rank.endpoint,
   `DFA.Revision.Rank.upto_rank,
   `DFA.Revision.Rank.ordinary_eq,
   `DFA.Revision.Rank.upper,
   `DFA.Revision.Rank.image,
   `DFA.Revision.Rank.code,
   `DFA.Revision.Rank.uniform,
   `DFA.Revision.Tour.block,
   `DFA.Verification.Tables.blocks,
   `DFA.Verification.Tables.numbers,
   `DFA.Verification.Coverage.standard,
   `DFA.Revision.Composition.linear_length,
   `DFA.Revision.Composition.primitive_series,
   `DFA.DiameterProof.Packing.one_good,
   `DFA.DiameterProof.Packing.many_small_factors,
   `DFA.DiameterProof.Packing.chosen_chart,
   `DFA.DiameterProof.Packing.descend,
   `DFA.DiameterProof.Packing.Phase.batch,
   `DFA.DiameterProof.Packing.Phase.advance_threshold,
   `DFA.DiameterProof.Packing.from_local,
   `DFA.DiameterProof.Packing.worst_bound,
   `DFA.DiameterProof.Packing.alternating,
   `DFA.DiameterProof.Packing.connected,
   `DFA.Revision.Series.Rapid.permutations,
   `DFA.Revision.Series.cheap_quotient,
   `DFA.Revision.Series.diameter,
   `DFA.Revision.Solvable.length,
   `DFA.CommWidth.commutator_diameter,
   `DFA.ClassWalk.gap,
   `DFA.ClassWalk.all_classes,
   `DFA.Averaging.uniform_bound,
   `DFA.Averaging.stable,
   `DFA.Averaging.regular_diameter,
   `DFA.Averaging.switch,
   `DFA.Averaging.universal,
   `DFA.Averaging.gate_charge,
   `DFA.Splitting.Resilient.tree,
   `DFA.Deep.gates,
   `DFA.Deep.signed_requests,
   `DFA.Deep.full_rows,
   `DFA.Deep.solve_tree,
   `DFA.Deep.root_tape,
   `DFA.Deep.deep_tape,
   `DFA.Deep.bounded_round,
   `DFA.Revision.MatrixGroup.compress,
   `DFA.Revision.MatrixGroup.Geometry.Frame.generated,
   `DFA.Revision.MatrixGroup.Geometry.Frame.quotient,
   `DFA.Revision.MatrixGroup.rows,
   `DFA.Revision.Orbit.mixed_law,
   `DFA.Revision.Orbit.model,
   `DFA.Revision.ClassicalData.Quad.Cut.onto,
   `DFA.Revision.ClassicalData.tag_unique,
   `DFA.Revision.High.cover,
   `DFA.Revision.High.comparison,
   `DFA.Revision.High.shorter,
   `DFA.Revision.Schedule.primitive,
   `DFA.Revision.Schedule.all_actions,
   `DFA.Revision.natural_seeds,
   `DFA.Revision.natural_rows,
   `DFA.Revision.diameter_price,
   `DFA.Revision.law,
   `DFA.Revision.total_price,
   `DFA.Revision.from_high,
   `DFA.DiameterProof.Cubic.short_section,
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

/-- Check mathematical dependencies separately from foundational axioms.
Every required or excluded name is first checked for existence. -/
def checkProof (src pre : Environment) (label : String)
    (start required excluded : List Name) : IO Unit := do
  for n in start ++ required ++ excluded do
    unless src.contains n do throw (IO.userError s!"Unknown audit name {n}")
  let work : StateT Decls IO Unit := do
    for n in start do gather src pre n
  let (_, used) ← work.run {}
  for n in required do
    unless used.contains n do throw (IO.userError s!"Missing dependency {n} in {label}")
  for n in excluded do
    if used.contains n then throw (IO.userError s!"Unexpected dependency {n} in {label}")
  IO.println s!"Dependency check passed for {label}"
  IO.println s!"  Required {required}"
  IO.println s!"  Excluded {excluded}"

def checkBoundaries (src pre : Environment) : IO Unit := do
  let legacy := [`DFA.Cubic.Inputs, `DFA.Linear.TwoClasses,
    `DFA.Linear.universal_gate, `DFA.Descent.PrimitiveLength]
  let classification := [`DFA.Verification.Tables, `DFA.Verification.OrderCoverage,
    `DFA.Verification.Coverage, `DFA.Reference.Kohl, `DFA.Descent.CoarseLength]
  checkProof src pre "the state lower bound" [`DFA.Revision.Paper.separation_bound]
    [`DFA.Verification.Tables, `DFA.Revision.Composition.primitive_series,
     `DFA.Averaging.gate_charge, `DFA.Revision.ClassicalData.registry,
     `DFA.Revision.Paper.permutation_bound, `DFA.pair_shortest_transfer] legacy
  checkProof src pre "all revision 2 conclusions"
    (roots.filter fun n => (`DFA.Revision.Paper).isPrefixOf n)
    [`DFA.Revision.Paper.rank_uniform, `DFA.Revision.Paper.transitive_diameter] legacy
  checkProof src pre "diameter"
    [`DFA.Revision.Paper.alternating_diameter, `DFA.Revision.Paper.transitive_diameter]
    [`DFA.Verification.Coverage, `DFA.Revision.Composition.primitive_series]
    (`DFA.Verification.Tables :: `DFA.Verification.OrderCoverage :: legacy)
  checkProof src pre "finite rank comparison"
    [`DFA.Revision.Rank.comparison, `DFA.Revision.Rank.endpoint, `DFA.Revision.Rank.upto_rank]
    [`DFA.Revision.Tour.block, `DFA.Revision.Rank.image] (legacy ++ classification)
  checkProof src pre "finite identity comparison"
    [`DFA.Revision.length_comparison, `DFA.Revision.permutation_minimum,
     `DFA.Revision.transformation_minimum, `DFA.Revision.balanced_permutation, `DFA.balanced]
    [`DFA.pair_shortest_transfer] (legacy ++ classification)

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
  checkBoundaries src pre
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
