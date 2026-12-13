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
  [`DFA.regularizer_bound,
   `DFA.shortest_transfer,
   `DFA.balanced,
   `DFA.separation_threshold,
   `DFA.lower_bound_of_permutation_input,
   `DFA.sharp_inverse,
   `DFA.NormalWords.normal_replacement,
   `DFA.Sampling.positive_walk,
   `DFA.Sampling.product_diameter,
   `DFA.Mixed.mixed_schedule,
   `DFA.Inverting.uniform_inverses,
   `DFA.Alt.alt_simple,
   `DFA.Ranking.natural_marking,
   `DFA.Rows.avoiding_layout,
   `DFA.Uniform.all_bounded,
   `DFA.Descent.strong_vanish,
   `DFA.Assembly.direct_cost,
   `DFA.Assembly.direct_agreement,
   `DFA.direct_input,
   `DFA.direct_separation,
   `DFA.direct_superpolylog,
   `DFA.direct_balanced,
   `DFA.Search.fixed_budget,
   `DFA.Search.direct_family_sharp,
   `DFA.Search.direct_family,
   `DFA.Search.bounds,
   `DFA.law_iff_automata,
   `DFA.separation_automata,
   `DFA.exact_extremum,
   `DFA.Search.le_card,
   `DFA.automata_budget,
   `DFA.SharpInput.all_degrees,
   `DFA.Reference.primitive_of_maroti,
   `DFA.Reference.outer_of_kohl,
   `DFA.TransformationLaw.accepts_iff,
   `DFA.Search.price_automata,
   `DFA.Search.pair_valid,
   `DFA.Verification.component_count,
   `DFA.Verification.product_orbit,
   `DFA.Verification.automorphism_action,
   `DFA.Verification.primitive_alternative,
   `DFA.Verification.vanish,
   `DFA.Verification.SimpleGroupData.degree,
   `DFA.Verification.SimpleGroupData.kohl,
   `DFA.Verification.input_from_tables,
   `DFA.Verification.separation_from_tables,
   `DFA.DiameterProof.sparse_descent,
   `DFA.DiameterProof.diameter_of_recurrence,
   `DFA.DiameterProof.Refine.repeat,
   `DFA.DiameterProof.finish_rounds,
   `DFA.DiameterProof.diameter_of_lists,
   `DFA.DiameterProof.small_support,
   `DFA.DiameterProof.Paths.collision,
   `DFA.DiameterProof.central_words,
   `DFA.DiameterProof.giant,
   `DFA.DiameterProof.component_short,
   `DFA.DiameterProof.layer,
   `DFA.DiameterProof.Layer.orbit,
   `DFA.DiameterProof.Layer.descend,
   `DFA.DiameterProof.Layer.create,
   `DFA.DiameterProof.extend_list,
   `DFA.DiameterProof.surviving,
   `DFA.DiameterProof.Layer.inspect,
   `DFA.DiameterProof.refine_list,
   `DFA.DiameterProof.all_lists,
   `DFA.DiameterProof.diameter_of_transitive,
   `DFA.DiameterProof.Covers.join,
   `DFA.DiameterProof.nonabelian_power,
   `DFA.DiameterProof.small_power,
   `DFA.DiameterProof.sym_power,
   `DFA.DiameterProof.near_primitive,
   `DFA.DiameterProof.primitive_orders,
   `DFA.DiameterProof.price_primitive,
   `DFA.DiameterProof.all_blocks,
   `DFA.DiameterProof.price_transitive,
   `DFA.DiameterProof.transitive_estimate,
   `DFA.diameter_from_data,
   `DFA.helfgott_seress_from_data,
   `DFA.from_classification,
   `DFA.Verification.ConjugateRows.degree,
   `DFA.Verification.ConjugateRows.bound,
   `DFA.Verification.HasRows.capacity,
   `DFA.Verification.column_rows,
   `DFA.Verification.square_rows,
   `DFA.Verification.AffineBlock.rows,
   `DFA.Verification.Columns.injective,
   `DFA.Verification.LinearBlock.rows,
   `DFA.Verification.GroupModel.degree,
   `DFA.Verification.Catalogue.finite_bounds,
   `DFA.Verification.Catalogue.line_orders,
   `DFA.Verification.Catalogue.linear_orders,
   `DFA.Verification.Catalogue.symp_orders,
   `DFA.Verification.Catalogue.orth_orders,
   `DFA.Verification.Catalogue.Exceptional.orders,
   `DFA.Verification.Catalogue.rank_one_orders,
   `DFA.Verification.Entry.checked,
   `DFA.Verification.StandardData.degree,
   `DFA.Verification.StandardData.kohl,
   `DFA.Verification.scaled_input,
   `DFA.diameter_from_structure,
   `DFA.helfgott_seress_from_structure,
   `DFA.from_structure,
   `DFA.separation_from_structure,
   `DFA.superpolylog_from_structure,
   `DFA.separation_from_classification,
   `DFA.superpolylog_from_classification,
   `DFA.DiameterProof.Rich.samples,
   `DFA.DiameterProof.splitting,
   `DFA.Reference.diameter_of_helfgott_seress,
   `DFA.SuperPolylog.tendsto,
   `DFA.real_lower_bound,
   `DFA.SharpInput.real_identities,
   `DFA.SharpInput.ratios,
   `DFA.SharpInput.witnesses,
   `DFA.from_references,
   `DFA.Verification.affine_strict_or_reduced,
   `DFA.Verification.automorphism_extension,
   `DFA.Verification.Primitive.transitive_index,
   `DFA.Verification.ActionRow.price,
   `DFA.Verification.ActionData.tables,
   `DFA.Verification.Primitive.count_pieces,
   `DFA.Verification.Primitive.tiny_case,
   `DFA.Verification.Primitive.many_total,
   `DFA.Verification.Primitive.least_return,
   `DFA.Verification.Primitive.large_order,
   `DFA.Verification.Primitive.invariant_layer,
   `DFA.Verification.Primitive.layer_transitive,
   `DFA.Verification.Primitive.contains_return,
   `DFA.Verification.Primitive.local_proper,
   `DFA.Verification.Primitive.local_price,
   `DFA.Verification.Primitive.product_of_coordinates,
   `DFA.Verification.Primitive.normalizer_label,
   `DFA.Verification.Primitive.tuple_action,
   `DFA.Verification.Primitive.tuple_base,
   `DFA.Verification.ActionData.maroti,
   `DFA.references_from_indices,
   `DFA.from_tables,
   `DFA.separation_bound,
   `DFA.superpolylog]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

abbrev Decls := Std.HashMap Name ConstantInfo

partial def gather (src pre : Environment) (n : Name) : StateT Decls IO Unit := do
  if pre.contains n || (← get).contains n then return
  let some ci := src.find? n | throw (IO.userError s!"Missing declaration {n}")
  if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe dependency {n}")
  if let .axiomInfo _ := ci then
    unless permitted.contains n do throw (IO.userError s!"Unexpected axiom {n}")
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
  let mut modules := 0
  for i in [:src.header.moduleNames.size] do
    let m := src.header.moduleNames[i]!
    unless (`DFA).isPrefixOf m do continue
    modules := modules + 1
    let mut count := 0
    for c in src.header.moduleData[i]!.constants do
      -- Compiler auxiliaries marked unsafe or partial are not logical
      -- declarations. Any dependency on one is rejected by gather.
      if !c.isUnsafe && !c.isPartial then
        if let .axiomInfo _ := c then throw (IO.userError s!"Project axiom {c.name}")
        logical := logical.insert c.name
      if let .thmInfo _ := c then
        if c.isUnsafe || c.isPartial then throw (IO.userError s!"Unsafe theorem {c.name}")
        unless project.contains c.name do
          project := project.insert c.name
          count := count + 1
    IO.println s!"Project module {m}: {count} theorem declarations"
  let total := project.toList.length
  if total == 0 then throw (IO.userError "No project theorems")
  for root in roots do
    unless project.contains root do throw (IO.userError s!"Missing project theorem {root}")
    IO.println s!"Selected {root}"
  -- Traverse the union once, with a shared visited set. In particular the
  -- axiom check also descends into the prelude.
  let checkAll : CollectAxioms.M Unit := do
    for n in logical do CollectAxioms.collect n
  let (_, s) := (checkAll.run src).run {}
  for n in s.axioms do
    if !(permitted.contains n) then throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"Combined axiom dependencies: {s.axioms}"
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
