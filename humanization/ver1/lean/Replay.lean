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
  [`DFA.pair_never_merges,
   `DFA.pair_regularizes,
   `DFA.pair_bound,
   `DFA.pair_shortest_transfer,
   `DFA.wordRank_factor,
   `DFA.TransformationLaw.small_image,
   `DFA.two_letter_images,
   `DFA.prefix_rank_bound,
   `DFA.prefix_rank_log,
   `DFA.ShortWords.fixed_budget,
   `DFA.SharpInput.large_images,
   `DFA.regularizer_bound,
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
   `DFA.DiameterProof.tuple_samples,
   `DFA.DiameterProof.PairAction.tuples,
   `DFA.DiameterProof.pair_splitting,
   `DFA.DiameterProof.splitting_all_degrees,
   `DFA.DiameterProof.splitting_log,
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
   `DFA.SharpInput.real_lengths,
   `DFA.separation_of_references,
   `DFA.superpolylog_of_references,
   `DFA.Verification.Models.generated,
   `DFA.Verification.Models.shear_commutator,
   `DFA.Verification.Models.perfect,
   `DFA.Verification.Models.dual_preserves,
   `DFA.Verification.Models.orthogonal_of_pull,
   `DFA.Verification.Models.plane_identity,
   `DFA.Verification.Models.unitary_plane,
   `DFA.Verification.Models.unitary_pairs,
   `DFA.Verification.Models.restrict_kernel,
   `DFA.Verification.Models.subfield_fixed,
   `DFA.Verification.Models.Line.block,
   `DFA.Verification.Models.Linear.block,
   `DFA.Verification.Models.Unitary.block,
   `DFA.Verification.Models.Symplectic.block,
   `DFA.Verification.Models.Omega.block,
   `DFA.Verification.Models.Root.block,
   `DFA.Verification.Models.SmallRee.block,
   `DFA.Verification.Models.LargeRee.block,
   `DFA.Verification.Suzuki.root_square,
   `DFA.Verification.Suzuki.commute,
   `DFA.Verification.Suzuki.faithful,
   `DFA.Verification.Suzuki.Model.block,
   `DFA.Verification.Models.ScalarImage.projective,
   `DFA.Verification.Models.strict_power,
   `DFA.Verification.Models.Projective.upper,
   `DFA.Verification.Models.fixed_diagonal,
   `DFA.Verification.Models.border_injective,
   `DFA.Verification.Models.sl_count,
   `DFA.Verification.Models.linear_count,
   `DFA.Verification.Models.block_count,
   `DFA.Verification.Models.ScalarImage.count,
   `DFA.Verification.Models.trace_one,
   `DFA.Verification.Models.moved_element,
   `DFA.Verification.Models.frobenius_involution,
   `DFA.Verification.Models.skew_injective,
   `DFA.Verification.Models.above_pull,
   `DFA.Verification.Models.below_pull,
   `DFA.Verification.Models.unitary_lower,
   `DFA.Verification.Models.orthogonal_of_polar,
   `DFA.Verification.Models.opposite_elements,
   `DFA.Verification.Models.omega_middle,
   `DFA.Verification.Models.triality_count,
   `DFA.Verification.Models.Line.bounds,
   `DFA.Verification.Models.Linear.bounds,
   `DFA.Verification.Models.Unitary.bounds,
   `DFA.Verification.Models.Symplectic.upper,
   `DFA.Verification.Models.Omega.upper,
   `DFA.Verification.Models.Suzuki_bounds,
   `DFA.Verification.Models.outer_count,
   `DFA.Verification.Models.symplectic_outer,
   `DFA.Verification.Models.triality_outer,
   `DFA.Verification.Models.orthogonal_outer,
   `DFA.Verification.Family.estimates,
   `DFA.Verification.Coverage.standard,
   `DFA.Verification.Indices.points_lower,
   `DFA.Verification.Indices.unitary_lower,
   `DFA.Verification.Indices.symplectic_lower,
   `DFA.Verification.Indices.orthogonal_lower,
   `DFA.Verification.Indices.lie_lower,
   `DFA.Verification.Indices.lie_order,
   `DFA.Verification.Catalogue.product_bound,
   `DFA.Verification.Catalogue.binary_bound,
   `DFA.Verification.Catalogue.even_product,
   `DFA.Verification.Indices.finite_checked,
   `DFA.Verification.Indices.line_checked,
   `DFA.Verification.Indices.linear_checked,
   `DFA.Verification.Indices.symplectic_checked,
   `DFA.Verification.Indices.orthogonal_checked,
   `DFA.Verification.Indices.lie_checked,
   `DFA.Verification.Indices.ree_checked,
   `DFA.Verification.Indices.suzuki_checked,
   `DFA.Verification.Family.checked,
   `DFA.Verification.automorphism_order,
   `DFA.Verification.IndexCoverage.actions,
   `DFA.Verification.IndexCoverage.references,
   `DFA.simple_degree,
   `DFA.transitive_diameter,
   `DFA.integer_separation,
   `DFA.kohl,
   `DFA.helfgott_seress,
   `DFA.permutation_bound,
   `DFA.identity_lengths,
   `DFA.balanced_identities,
   `DFA.separation_bound,
   `DFA.short_word_ranks,
   `DFA.family_bound,
   `DFA.family_superpolylog,
   `DFA.superpolylog,
   `DFA.automorphism_index,
   `DFA.index_estimates,
   `DFA.maroti,
   `DFA.comparison_results,
   `DFA.comparison_bound]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def mainInput : Name := `DFA.Cited.finiteSimpleGroups
def tableInput : Name := `DFA.Cited.subgroupIndices

def mainResults : List Name :=
  [`DFA.simple_degree,
   `DFA.transitive_diameter,
   `DFA.integer_separation,
   `DFA.kohl,
   `DFA.helfgott_seress,
   `DFA.permutation_bound,
   `DFA.identity_lengths,
   `DFA.balanced_identities,
   `DFA.separation_bound,
   `DFA.short_word_ranks,
   `DFA.family_bound,
   `DFA.family_superpolylog,
   `DFA.superpolylog]

def tableResults : List Name :=
  [`DFA.automorphism_index,
   `DFA.index_estimates,
   `DFA.maroti,
   `DFA.comparison_results,
   `DFA.comparison_bound]

/-- Validate the name, module, universe parameters and entire type of
each project axiom. Each type is a closed proposition in the core. -/
def cited (n : Name) : Option (Name × Name) :=
  if n == mainInput then some (`DFA.Cited, `DFA.Verification.Coverage)
  else if n == tableInput then some (`DFA.IndexCited, `DFA.Verification.IndexCoverage)
  else none

/-- Traverse types and proof terms, including the prelude. Check the
external dependencies for equality, so a missing citation is also an error. -/
def inspect (src : Environment) (label : String) (names : List Name)
    (expected : List Name) : IO Unit := do
  let visit : CollectAxioms.M Unit := do
    for n in names do CollectAxioms.collect n
  let (_, state) := (visit.run src).run {}
  for n in state.axioms do
    unless permitted.contains n || expected.contains n do
      throw (IO.userError s!"Unexpected axiom {n} in {label}")
  for n in expected do
    unless state.axioms.contains n do
      throw (IO.userError s!"Missing cited axiom {n} in {label}")
  IO.println s!"{label} axiom dependencies: {state.axioms}"

abbrev Decls := Std.HashMap Name ConstantInfo

partial def gather (src pre : Environment) (n : Name) : StateT Decls IO Unit := do
  if pre.contains n || (← get).contains n then return
  let some ci := src.find? n | throw (IO.userError s!"Missing declaration {n}")
  if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe dependency {n}")
  if let .axiomInfo _ := ci then
    unless permitted.contains n || (cited n).isSome do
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
  let mut core : NameSet := {}
  let mut paper : NameSet := {}
  let mut tables : NameSet := {}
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
      if let .axiomInfo a := c then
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
          let some (owner, prop) := cited c.name
            | throw (IO.userError s!"Undeclared project axiom {c.name}")
          unless m == owner && a.levelParams.isEmpty && a.type == mkConst prop do
            throw (IO.userError s!"Wrong module or type for {c.name}")
          IO.println s!"Cited axiom {c.name} in {m} has type {prop}"
      if !c.isUnsafe && !c.isPartial then
        logical := logical.insert c.name
        if m == `DFA.Paper || m == `DFA.Cited then
          paper := paper.insert c.name
        else if m == `DFA.ReferenceResults || m == `DFA.IndexCited then
          tables := tables.insert c.name
        else
          core := core.insert c.name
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
  inspect src "Core" core.toList []
  inspect src "Paper" paper.toList [mainInput]
  inspect src "Comparison" tables.toList [tableInput]
  for n in mainResults do
    unless paper.contains n && project.contains n do throw (IO.userError s!"Missing main result {n}")
    inspect src s!"Theorem {n}" [n] [mainInput]
  for n in tableResults do
    unless tables.contains n && project.contains n do throw (IO.userError s!"Missing comparison {n}")
    inspect src s!"Theorem {n}" [n] [tableInput]
  inspect src "Combined" logical.toList [mainInput,tableInput]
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
