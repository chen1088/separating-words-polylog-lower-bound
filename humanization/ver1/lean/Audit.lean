import DFA

/-!
Inspect the conclusions, both literature inputs and the independent
proofs with their inputs abstracted. Replay.lean also checks the exact
external dependencies of each public result and of every core module.
-/

-- Results of the paper, with no group-theoretic arguments.
#check DFA.separation_bound
#check DFA.short_word_ranks
#check DFA.family_bound
#check DFA.family_superpolylog
#check DFA.superpolylog
#check DFA.identity_lengths
#check DFA.balanced_identities
#check DFA.permutation_bound
#check DFA.simple_degree
#check DFA.transitive_diameter
#check DFA.integer_separation
#check DFA.kohl
#check DFA.helfgott_seress

-- These applications check the advertised types as a caller would.
-- No group facts are supplied, even as implicit arguments.
section
open Real Filter
universe u

example : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
    x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b : Bool, x.count b = y.count b) ∧
    ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
      ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
      exp (c * (log n / log (log n)) ^ (1 / 4 : ℝ)) ≤ (Fintype.card σ : ℝ) :=
  DFA.separation_bound

example : ∀ a : ℝ,
    Tendsto (fun n : ℕ => (DFA.separationNumber n : ℝ) / (log n)^a) atTop atTop :=
  DFA.superpolylog

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
    DFA.hS k ≤ DFA.hT k ∧ (DFA.hT k : ℝ) ≤ exp (C * log k ^ 4 * log (log k)) :=
  DFA.identity_lengths

end

-- Alternative proof and the results in the forms used here.
#check DFA.automorphism_index
#check DFA.index_estimates
#check DFA.maroti
#check DFA.comparison_results
#check DFA.comparison_bound

-- The ordinary acceptance predicate and the exact extremum.
#print DFA.Word
#print DFA.run
#print DFA.TransformationLaw
#print DFA.PermutationLaw
#print DFA.AtLength
#print DFA.hT
#print DFA.hS
#print DFA.Hard
#print DFA.separationNumber
#check DFA.law_iff_automata
#check DFA.separation_automata
#check DFA.exact_extremum
#check DFA.separation_threshold

-- Positive identities and the unconditional transfer.
#print DFA.Regularizes
#print DFA.Universal
#print DFA.overhead
#check DFA.pair_never_merges
#check DFA.pair_regularizes
#check DFA.pair_bound
#check DFA.pair_shortest_transfer
#check DFA.wordRank_factor
#check DFA.TransformationLaw.small_image
#check DFA.two_letter_images
#check DFA.prefix_rank_bound
#check DFA.prefix_rank_log
#check DFA.ShortWords.fixed_budget
#check DFA.SharpInput.large_images
#check DFA.regularizer_bound
#check DFA.shortest_transfer
#check DFA.balanced

-- The three inputs as read from the references.
#print DFA.Reference.Layer
#print DFA.Reference.Grid
#print DFA.Reference.move
#print DFA.Reference.Acts
#print DFA.Reference.SubsetProduct
#print DFA.Reference.Maroti
#print DFA.Reference.inner
#print DFA.Reference.Kohl
#print DFA.Reference.HelfgottSeress
#check DFA.from_references

-- The numerical input used only by the separate comparison.
#print DFA.Cited.subgroupIndices
#print DFA.Verification.IndexCoverage
#print DFA.Verification.Family.indices
#print DFA.Verification.Indices.finiteMinima
#print DFA.Verification.Indices.points
#print DFA.Verification.Indices.unitary
#print DFA.Verification.Indices.symplectic
#print DFA.Verification.Indices.orthogonal
#print DFA.Verification.Indices.lie
#print DFA.Verification.Indices.level
#print DFA.Verification.Indices.ceiling
#print DFA.Verification.Indices.Checked
#check DFA.Verification.Indices.points_lower
#check DFA.Verification.Indices.unitary_lower
#check DFA.Verification.Indices.symplectic_lower
#check DFA.Verification.Indices.orthogonal_lower
#check DFA.Verification.Indices.lie_lower
#check DFA.Verification.Indices.lie_order
#check DFA.Verification.Catalogue.product_bound
#check DFA.Verification.Catalogue.binary_bound
#check DFA.Verification.Catalogue.even_product
#check DFA.Verification.Indices.finite_checked
#check DFA.Verification.Indices.line_checked
#check DFA.Verification.Indices.linear_checked
#check DFA.Verification.Indices.symplectic_checked
#check DFA.Verification.Indices.orthogonal_checked
#check DFA.Verification.Indices.lie_checked
#check DFA.Verification.Indices.ree_checked
#check DFA.Verification.Indices.suzuki_checked
#check DFA.Verification.Family.checked
#check DFA.Verification.automorphism_order
#check DFA.Verification.IndexCoverage.actions
#check DFA.Verification.IndexCoverage.references

-- Independent proof of the three precise reference statements.
#print DFA.Verification.ActionData
#print DFA.Verification.ActionRow
#print DFA.Verification.Primitive.Within
#check DFA.Verification.affine_strict_or_reduced
#check DFA.Verification.automorphism_extension
#check DFA.Verification.Primitive.transitive_index
#check DFA.Verification.ActionRow.price
#check DFA.Verification.ActionData.tables
#check DFA.Verification.Primitive.count_pieces
#check DFA.Verification.Primitive.tiny_case
#check DFA.Verification.Primitive.many_total
#check DFA.Verification.Primitive.least_return
#check DFA.Verification.Primitive.large_order
#check DFA.Verification.Primitive.invariant_layer
#check DFA.Verification.Primitive.layer_transitive
#check DFA.Verification.Primitive.contains_return
#check DFA.Verification.Primitive.local_proper
#check DFA.Verification.Primitive.local_price
#check DFA.Verification.Primitive.product_of_coordinates
#check DFA.Verification.Primitive.normalizer_label
#check DFA.Verification.Primitive.tuple_action
#check DFA.Verification.Primitive.tuple_base
#check DFA.Verification.ActionData.maroti
#check DFA.references_from_indices

-- The internal group statements and the formal conversions.
#print DFA.Descent.Primitive
#print DFA.Descent.ProductAction
#print DFA.Descent.Maroti
#print DFA.Assembly.OuterBound
#print DFA.Sampling.Diameter
#print DFA.Stream.Diameters
#print DFA.Assembly.DiameterBound
#check DFA.Reference.primitive_of_maroti
#check DFA.Reference.outer_of_kohl
#check DFA.Reference.diameter_of_helfgott_seress

-- The numerical data and the structural proof for primitive groups.
#print DFA.Verification.fieldSize
#print DFA.Verification.linearLower
#print DFA.Verification.exceptional
#print DFA.Verification.Row
#print DFA.Verification.SimpleGroupData
#print DFA.Verification.degreeBits
#print DFA.Verification.capacity
#print DFA.Verification.DegreeBound
#print DFA.Verification.SimpleDegree
#check DFA.Verification.SimpleGroupData.degree
#check DFA.Verification.SimpleGroupData.kohl
#check DFA.Verification.primitive_alternative
#check DFA.Verification.vanish
#check DFA.from_tables

-- The proof of the alternating diameter theorem from the same data.
#print DFA.DiameterProof.Covers
#print DFA.DiameterProof.CoordinateBound
#print DFA.DiameterProof.TransitiveCase
#print DFA.DiameterProof.TransitiveEstimate
#check DFA.DiameterProof.sparse_descent
#print DFA.DiameterProof.Recurrence
#check DFA.DiameterProof.diameter_of_recurrence
#print DFA.DiameterProof.Refine
#print DFA.DiameterProof.ListAlternative
#check DFA.DiameterProof.finish_rounds
#check DFA.DiameterProof.diameter_of_lists
#check DFA.DiameterProof.small_support
#check DFA.DiameterProof.Paths.collision
#check DFA.DiameterProof.central_words
#check DFA.DiameterProof.giant
#check DFA.DiameterProof.component_short
#check DFA.DiameterProof.layer
#check DFA.DiameterProof.Layer.orbit
#check DFA.DiameterProof.Layer.descend
#check DFA.DiameterProof.Layer.create
#check DFA.DiameterProof.extend_list
#check DFA.DiameterProof.surviving
#check DFA.DiameterProof.Layer.inspect
#check DFA.DiameterProof.refine_list
#check DFA.DiameterProof.all_lists
#check DFA.DiameterProof.diameter_of_transitive
#check DFA.DiameterProof.Covers.join
#check DFA.DiameterProof.nonabelian_power
#check DFA.DiameterProof.small_power
#check DFA.DiameterProof.sym_power
#check DFA.DiameterProof.near_primitive
#check DFA.DiameterProof.primitive_orders
#check DFA.DiameterProof.price_primitive
#check DFA.DiameterProof.all_blocks
#check DFA.DiameterProof.price_transitive
#check DFA.DiameterProof.transitive_estimate
#check DFA.diameter_from_data
#check DFA.helfgott_seress_from_data
#check DFA.from_classification

-- The presentation-based input to the paper and the subgroup constructions.
#print DFA.Cited.finiteSimpleGroups
#print DFA.Verification.Coverage
#print DFA.Verification.Family
#print DFA.Verification.Family.orders
#print DFA.Verification.Family.parameters
#print DFA.Verification.Family.model
#print DFA.Verification.OverField
#print DFA.Verification.Models.Projective
#print DFA.Verification.Models.ScalarImage
#print DFA.Verification.Models.HyperbolicPlane
#print DFA.Verification.Models.Coord
#print DFA.Verification.Models.width
#print DFA.Verification.Models.Plane
#print DFA.Verification.Models.Line
#print DFA.Verification.Models.Linear
#print DFA.Verification.Models.Unitary
#print DFA.Verification.Models.Symplectic
#print DFA.Verification.Models.Omega
#print DFA.Verification.Models.planeForm
#print DFA.Verification.Models.pull
#print DFA.Verification.Models.isometries
#print DFA.Verification.Models.quad
#print DFA.Verification.Models.orthogonal
#print DFA.Verification.Models.fixed
#print DFA.Verification.Models.Root
#print DFA.Verification.Models.DirectProduct
#print DFA.Verification.Models.SmallRee
#print DFA.Verification.Models.LargeRee
#print DFA.Verification.Suzuki.Model
#print DFA.Verification.Suzuki.root
#print DFA.Verification.Suzuki.torus
#print DFA.Verification.Suzuki.translation
#check DFA.Verification.Models.generated
#check DFA.Verification.Models.shear_commutator
#check DFA.Verification.Models.perfect
#check DFA.Verification.Models.dual_preserves
#check DFA.Verification.Models.orthogonal_of_pull
#check DFA.Verification.Models.plane_identity
#check DFA.Verification.Models.unitary_plane
#check DFA.Verification.Models.unitary_pairs
#check DFA.Verification.Models.restrict_kernel
#check DFA.Verification.Models.subfield_fixed
#check DFA.Verification.Models.Line.block
#check DFA.Verification.Models.Linear.block
#check DFA.Verification.Models.Unitary.block
#check DFA.Verification.Models.Symplectic.block
#check DFA.Verification.Models.Omega.block
#check DFA.Verification.Models.Root.block
#check DFA.Verification.Models.SmallRee.block
#check DFA.Verification.Models.LargeRee.block
#check DFA.Verification.Suzuki.root_square
#check DFA.Verification.Suzuki.commute
#check DFA.Verification.Suzuki.faithful
#check DFA.Verification.Suzuki.Model.block
-- Size estimates obtained directly from the defining representations.
#check DFA.Verification.Models.ScalarImage.projective
#check DFA.Verification.Models.strict_power
#check DFA.Verification.Models.Projective.upper
#check DFA.Verification.Models.fixed_diagonal
#check DFA.Verification.Models.border_injective
#check DFA.Verification.Models.sl_count
#check DFA.Verification.Models.linear_count
#check DFA.Verification.Models.block_count
#check DFA.Verification.Models.ScalarImage.count
#check DFA.Verification.Models.trace_one
#check DFA.Verification.Models.moved_element
#check DFA.Verification.Models.frobenius_involution
#check DFA.Verification.Models.skew_injective
#check DFA.Verification.Models.above_pull
#check DFA.Verification.Models.below_pull
#check DFA.Verification.Models.unitary_lower
#check DFA.Verification.Models.orthogonal_of_polar
#check DFA.Verification.Models.opposite_elements
#check DFA.Verification.Models.omega_middle
#check DFA.Verification.Models.triality_count
#check DFA.Verification.Models.Line.bounds
#check DFA.Verification.Models.Linear.bounds
#check DFA.Verification.Models.Unitary.bounds
#check DFA.Verification.Models.Symplectic.upper
#check DFA.Verification.Models.Omega.upper
#check DFA.Verification.Models.Suzuki_bounds
#check DFA.Verification.Models.outer_count
#check DFA.Verification.Models.symplectic_outer
#check DFA.Verification.Models.triality_outer
#check DFA.Verification.Models.orthogonal_outer
#check DFA.Verification.Family.estimates
#check DFA.Verification.Coverage.standard

-- The derived data without minimum degrees.
#print DFA.Verification.StandardData
#print DFA.Verification.LinearBlock
#print DFA.Verification.scalarAction
#print DFA.Verification.AffineBlock
#print DFA.Verification.Catalogue.finiteCases
#print DFA.Verification.Catalogue.primePower
#print DFA.Verification.Catalogue.linearCenter
#print DFA.Verification.Catalogue.linearPart
#print DFA.Verification.Catalogue.linearFactor
#print DFA.Verification.Catalogue.evenPart
#print DFA.Verification.Catalogue.sympOuter
#print DFA.Verification.Catalogue.orthCenter
#print DFA.Verification.Catalogue.orthFactor
#print DFA.Verification.Catalogue.orthOuter
#print DFA.Verification.Catalogue.Exceptional
#print DFA.Verification.Catalogue.Exceptional.characteristic
#print DFA.Verification.Catalogue.Exceptional.factors
#print DFA.Verification.Catalogue.value
#print DFA.Verification.Catalogue.Factor.eval
#print DFA.Verification.Catalogue.Exceptional.center
#print DFA.Verification.Catalogue.Exceptional.multiplier
#print DFA.Verification.OrderData
#print DFA.Verification.GroupModel
#check DFA.Verification.ConjugateRows.degree
#check DFA.Verification.ConjugateRows.bound
#check DFA.Verification.HasRows.capacity
#check DFA.Verification.column_rows
#check DFA.Verification.square_rows
#check DFA.Verification.AffineBlock.rows
#check DFA.Verification.Columns.injective
#check DFA.Verification.LinearBlock.rows
#check DFA.Verification.GroupModel.degree
#check DFA.Verification.Catalogue.finite_bounds
#check DFA.Verification.Catalogue.line_orders
#check DFA.Verification.Catalogue.linear_orders
#check DFA.Verification.Catalogue.symp_orders
#check DFA.Verification.Catalogue.orth_orders
#check DFA.Verification.Catalogue.Exceptional.orders
#check DFA.Verification.Catalogue.rank_one_orders
#check DFA.Verification.StandardData.degree
#check DFA.Verification.StandardData.kohl
#check DFA.Verification.scaled_input
#check DFA.diameter_from_structure
#check DFA.helfgott_seress_from_structure
#check DFA.from_structure
#check DFA.DiameterProof.Rich.samples
#check DFA.DiameterProof.splitting
#print DFA.DiameterProof.PairAction
#print DFA.DiameterProof.powerTargets
#check DFA.DiameterProof.tuple_samples
#check DFA.DiameterProof.PairAction.tuples
#check DFA.DiameterProof.pair_splitting
#check DFA.DiameterProof.splitting_all_degrees
#check DFA.DiameterProof.splitting_log

-- Integer estimates, all lengths and degrees, and one fixed family.
#print DFA.scale
#print DFA.SharpInput
#print DFA.SharpConclusion
#print DFA.SuperPolylog
#check DFA.direct_input
#check DFA.sharp_inverse
#check DFA.direct_separation
#check DFA.direct_superpolylog
#check DFA.direct_balanced
#print DFA.Search.pair
#print DFA.Search.states
#check DFA.Search.price_automata
#check DFA.Search.bounds
#check DFA.Search.le_card
#check DFA.SharpInput.all_degrees
#check DFA.SharpInput.real_identities
#check DFA.SharpInput.real_lengths
#check DFA.separation_of_references
#check DFA.superpolylog_of_references
#check DFA.separation_from_structure
#check DFA.superpolylog_from_structure
#check DFA.separation_from_classification
#check DFA.superpolylog_from_classification
#check DFA.SharpInput.witnesses
#check DFA.SharpInput.ratios

-- Axiom-free reductions apart from the standard Lean foundations.
#print axioms DFA.DiameterProof.splitting_log
#print axioms DFA.Verification.Coverage.standard
#print axioms DFA.Verification.IndexCoverage.actions
#print axioms DFA.Verification.IndexCoverage.references
#print axioms DFA.helfgott_seress_from_structure
#print axioms DFA.from_structure
#print axioms DFA.separation_from_structure
#print axioms DFA.superpolylog_from_structure
#print axioms DFA.exact_extremum
#print axioms DFA.pair_bound
#print axioms DFA.pair_shortest_transfer
#print axioms DFA.wordRank_factor
#print axioms DFA.TransformationLaw.small_image
#print axioms DFA.two_letter_images
#print axioms DFA.prefix_rank_bound
#print axioms DFA.prefix_rank_log
#print axioms DFA.ShortWords.fixed_budget
#print axioms DFA.SharpInput.large_images
#print axioms DFA.shortest_transfer
#print axioms DFA.Verification.ActionData.maroti
#print axioms DFA.references_from_indices
#print axioms DFA.from_references
#print axioms DFA.from_tables
#print axioms DFA.helfgott_seress_from_data
#print axioms DFA.from_classification
#print axioms DFA.separation_from_classification
#print axioms DFA.superpolylog_from_classification
#print axioms DFA.SharpInput.real_identities

-- Only the main classification input may appear in this group.
#print axioms DFA.simple_degree
#print axioms DFA.transitive_diameter
#print axioms DFA.integer_separation
#print axioms DFA.kohl
#print axioms DFA.helfgott_seress
#print axioms DFA.permutation_bound
#print axioms DFA.identity_lengths
#print axioms DFA.balanced_identities
#print axioms DFA.separation_bound
#print axioms DFA.short_word_ranks
#print axioms DFA.family_bound
#print axioms DFA.family_superpolylog
#print axioms DFA.superpolylog

-- Only the separate numerical table may appear in this group.
#print axioms DFA.automorphism_index
#print axioms DFA.index_estimates
#print axioms DFA.maroti
#print axioms DFA.comparison_results
#print axioms DFA.comparison_bound
