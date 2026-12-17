import DFA

#print DFA.Cubic.Inputs
#print DFA.Verification.Tables
#print DFA.Verification.Coverage
#print DFA.Verification.OrderCoverage
#print DFA.Verification.Family.parameters
#print DFA.Verification.Family.orders
#print DFA.Verification.Family.model
#print DFA.Linear.TwoClasses
#print DFA.Linear.Covers
#print DFA.Reference.Kohl
#print DFA.Verification.DegreeBound
#print DFA.Descent.PrimitiveLength
#print DFA.DiameterProof.Cubic.AlternatingQuotients
#print DFA.DiameterProof.worst
#print DFA.DiameterProof.Cubic.AlternatingDiameter
#print DFA.DiameterProof.Connects
#print DFA.DiameterProof.Within
#print DFA.Sampling.Cost
#print DFA.Descent.Primitive
#print DFA.Descent.Factors
#print DFA.Assembly.OrderList
#print DFA.SharpInput
#print DFA.scale
#print DFA.SharpConclusion
#print DFA.Word
#print DFA.PermutationLaw
#print DFA.TransformationLaw
#print DFA.hS
#print DFA.hT
#print DFA.separationNumber
#print DFA.wordRank

#print DFA.Descent.CoarseLength
#print DFA.Revision.Short
#print DFA.Revision.Inverted
#print DFA.Revision.gain
#print DFA.Revision.saving
#print DFA.Revision.diameterBits
#print DFA.Revision.Rank.Pair
#print DFA.Revision.Rank.ByStates
#print DFA.Revision.Rank.ByRank
#print DFA.Revision.Rank.maximum
#print DFA.Revision.Rank.ordinary
#print DFA.Revision.Rank.atMost
#print DFA.Revision.Tour.blockLength
#print DFA.Revision.Rank.shrink
#print DFA.Revision.Rank.scale

/- Current revision and intermediate results. -/
#check DFA.Revision.Paper.separation_bound
#print axioms DFA.Revision.Paper.separation_bound
#check DFA.Revision.Paper.extrema
#print axioms DFA.Revision.Paper.extrema
#check DFA.Revision.Paper.identity_lengths
#print axioms DFA.Revision.Paper.identity_lengths
#check DFA.Revision.Paper.balanced_identities
#print axioms DFA.Revision.Paper.balanced_identities
#check DFA.Revision.Paper.permutation_bound
#print axioms DFA.Revision.Paper.permutation_bound
#check DFA.Revision.Paper.transformation_bound
#print axioms DFA.Revision.Paper.transformation_bound
#check DFA.Revision.Paper.integer_separation
#print axioms DFA.Revision.Paper.integer_separation
#check DFA.Revision.Paper.family_bound
#print axioms DFA.Revision.Paper.family_bound
#check DFA.Revision.Paper.superpolylog
#print axioms DFA.Revision.Paper.superpolylog
#check DFA.Revision.Paper.rank_uniform
#print axioms DFA.Revision.Paper.rank_uniform
#check DFA.Revision.Paper.rank_fraction
#print axioms DFA.Revision.Paper.rank_fraction
#check DFA.Revision.Paper.tips
#print axioms DFA.Revision.Paper.tips
#check DFA.Revision.Paper.transitive_diameter
#print axioms DFA.Revision.Paper.transitive_diameter
#check DFA.Revision.Paper.alternating_diameter
#print axioms DFA.Revision.Paper.alternating_diameter
#check DFA.Revision.permutation_iff
#print axioms DFA.Revision.permutation_iff
#check DFA.Revision.transformation_iff
#print axioms DFA.Revision.transformation_iff
#check DFA.Revision.permutation_minimum
#print axioms DFA.Revision.permutation_minimum
#check DFA.Revision.transformation_minimum
#print axioms DFA.Revision.transformation_minimum
#check DFA.Revision.balanced_permutation
#print axioms DFA.Revision.balanced_permutation
#check DFA.Revision.length_comparison
#print axioms DFA.Revision.length_comparison
#check DFA.Revision.transfer
#print axioms DFA.Revision.transfer
#check DFA.Revision.invert
#print axioms DFA.Revision.invert
#check DFA.Revision.Inverted.real_bound
#print axioms DFA.Revision.Inverted.real_bound
#check DFA.balanced
#print axioms DFA.balanced
#check DFA.law_iff_automata
#print axioms DFA.law_iff_automata
#check DFA.Search.price_automata
#print axioms DFA.Search.price_automata
#check DFA.Search.pair_valid
#print axioms DFA.Search.pair_valid
#check DFA.Search.bounds
#print axioms DFA.Search.bounds
#check DFA.Revision.Rank.comparison
#print axioms DFA.Revision.Rank.comparison
#check DFA.Revision.Rank.endpoint
#print axioms DFA.Revision.Rank.endpoint
#check DFA.Revision.Rank.upto_rank
#print axioms DFA.Revision.Rank.upto_rank
#check DFA.Revision.Rank.ordinary_eq
#print axioms DFA.Revision.Rank.ordinary_eq
#check DFA.Revision.Rank.upper
#print axioms DFA.Revision.Rank.upper
#check DFA.Revision.Rank.image
#print axioms DFA.Revision.Rank.image
#check DFA.Revision.Rank.code
#print axioms DFA.Revision.Rank.code
#check DFA.Revision.Rank.uniform
#print axioms DFA.Revision.Rank.uniform
#check DFA.Revision.Tour.block
#print axioms DFA.Revision.Tour.block
#check DFA.Verification.Tables.blocks
#print axioms DFA.Verification.Tables.blocks
#check DFA.Verification.Tables.numbers
#print axioms DFA.Verification.Tables.numbers
#check DFA.Verification.Coverage.standard
#print axioms DFA.Verification.Coverage.standard
#check DFA.Revision.Composition.linear_length
#print axioms DFA.Revision.Composition.linear_length
#check DFA.Revision.Composition.primitive_series
#print axioms DFA.Revision.Composition.primitive_series
#check DFA.DiameterProof.Packing.one_good
#print axioms DFA.DiameterProof.Packing.one_good
#check DFA.DiameterProof.Packing.many_small_factors
#print axioms DFA.DiameterProof.Packing.many_small_factors
#check DFA.DiameterProof.Packing.chosen_chart
#print axioms DFA.DiameterProof.Packing.chosen_chart
#check DFA.DiameterProof.Packing.descend
#print axioms DFA.DiameterProof.Packing.descend
#check DFA.DiameterProof.Packing.Phase.batch
#print axioms DFA.DiameterProof.Packing.Phase.batch
#check DFA.DiameterProof.Packing.Phase.advance_threshold
#print axioms DFA.DiameterProof.Packing.Phase.advance_threshold
#check DFA.DiameterProof.Packing.from_local
#print axioms DFA.DiameterProof.Packing.from_local
#check DFA.DiameterProof.Packing.worst_bound
#print axioms DFA.DiameterProof.Packing.worst_bound
#check DFA.DiameterProof.Packing.alternating
#print axioms DFA.DiameterProof.Packing.alternating
#check DFA.DiameterProof.Packing.connected
#print axioms DFA.DiameterProof.Packing.connected
#check DFA.Revision.Series.Rapid.permutations
#print axioms DFA.Revision.Series.Rapid.permutations
#check DFA.Revision.Series.cheap_quotient
#print axioms DFA.Revision.Series.cheap_quotient
#check DFA.Revision.Series.diameter
#print axioms DFA.Revision.Series.diameter
#check DFA.Revision.Solvable.length
#print axioms DFA.Revision.Solvable.length
#check DFA.CommWidth.commutator_diameter
#print axioms DFA.CommWidth.commutator_diameter
#check DFA.ClassWalk.gap
#print axioms DFA.ClassWalk.gap
#check DFA.ClassWalk.all_classes
#print axioms DFA.ClassWalk.all_classes
#check DFA.Averaging.uniform_bound
#print axioms DFA.Averaging.uniform_bound
#check DFA.Averaging.stable
#print axioms DFA.Averaging.stable
#check DFA.Averaging.regular_diameter
#print axioms DFA.Averaging.regular_diameter
#check DFA.Averaging.switch
#print axioms DFA.Averaging.switch
#check DFA.Averaging.universal
#print axioms DFA.Averaging.universal
#check DFA.Averaging.gate_charge
#print axioms DFA.Averaging.gate_charge
#check DFA.Splitting.Resilient.tree
#print axioms DFA.Splitting.Resilient.tree
#check DFA.Deep.gates
#print axioms DFA.Deep.gates
#check DFA.Deep.signed_requests
#print axioms DFA.Deep.signed_requests
#check DFA.Deep.full_rows
#print axioms DFA.Deep.full_rows
#check DFA.Deep.solve_tree
#print axioms DFA.Deep.solve_tree
#check DFA.Deep.root_tape
#print axioms DFA.Deep.root_tape
#check DFA.Deep.deep_tape
#print axioms DFA.Deep.deep_tape
#check DFA.Deep.bounded_round
#print axioms DFA.Deep.bounded_round
#check DFA.Revision.MatrixGroup.compress
#print axioms DFA.Revision.MatrixGroup.compress
#check DFA.Revision.MatrixGroup.Geometry.Frame.generated
#print axioms DFA.Revision.MatrixGroup.Geometry.Frame.generated
#check DFA.Revision.MatrixGroup.Geometry.Frame.quotient
#print axioms DFA.Revision.MatrixGroup.Geometry.Frame.quotient
#check DFA.Revision.MatrixGroup.rows
#print axioms DFA.Revision.MatrixGroup.rows
#check DFA.Revision.Orbit.mixed_law
#print axioms DFA.Revision.Orbit.mixed_law
#check DFA.Revision.Orbit.model
#print axioms DFA.Revision.Orbit.model
#check DFA.Revision.ClassicalData.Quad.Cut.onto
#print axioms DFA.Revision.ClassicalData.Quad.Cut.onto
#check DFA.Revision.ClassicalData.tag_unique
#print axioms DFA.Revision.ClassicalData.tag_unique
#check DFA.Revision.High.cover
#print axioms DFA.Revision.High.cover
#check DFA.Revision.High.comparison
#print axioms DFA.Revision.High.comparison
#check DFA.Revision.High.shorter
#print axioms DFA.Revision.High.shorter
#check DFA.Revision.Schedule.primitive
#print axioms DFA.Revision.Schedule.primitive
#check DFA.Revision.Schedule.all_actions
#print axioms DFA.Revision.Schedule.all_actions
#check DFA.Revision.natural_seeds
#print axioms DFA.Revision.natural_seeds
#check DFA.Revision.natural_rows
#print axioms DFA.Revision.natural_rows
#check DFA.Revision.diameter_price
#print axioms DFA.Revision.diameter_price
#check DFA.Revision.law
#print axioms DFA.Revision.law
#check DFA.Revision.total_price
#print axioms DFA.Revision.total_price
#check DFA.Revision.from_high
#print axioms DFA.Revision.from_high

/- Shared results and the earlier cube-root interface. -/
#check DFA.DiameterProof.Cubic.short_section
#print axioms DFA.DiameterProof.Cubic.short_section
#check DFA.DiameterProof.Cubic.Chain.chart
#print axioms DFA.DiameterProof.Cubic.Chain.chart
#check DFA.DiameterProof.Cubic.station_large
#print axioms DFA.DiameterProof.Cubic.station_large
#check DFA.DiameterProof.Cubic.orbit_lift
#print axioms DFA.DiameterProof.Cubic.orbit_lift
#check DFA.DiameterProof.Cubic.common_set
#print axioms DFA.DiameterProof.Cubic.common_set
#check DFA.DiameterProof.Cubic.Chart.correct
#print axioms DFA.DiameterProof.Cubic.Chart.correct
#check DFA.DiameterProof.Cubic.Chart.descend
#print axioms DFA.DiameterProof.Cubic.Chart.descend
#check DFA.DiameterProof.Cubic.Chain.advance
#print axioms DFA.DiameterProof.Cubic.Chain.advance
#check DFA.DiameterProof.Cubic.Run.phase
#print axioms DFA.DiameterProof.Cubic.Run.phase
#check DFA.DiameterProof.Cubic.cost_of_local
#print axioms DFA.DiameterProof.Cubic.cost_of_local
#check DFA.DiameterProof.Cubic.series_charge
#print axioms DFA.DiameterProof.Cubic.series_charge
#check DFA.DiameterProof.Cubic.transitive
#print axioms DFA.DiameterProof.Cubic.transitive
#check DFA.DiameterProof.Cubic.worst_cubic
#print axioms DFA.DiameterProof.Cubic.worst_cubic
#check DFA.DiameterProof.Cubic.alternating_diameter
#print axioms DFA.DiameterProof.Cubic.alternating_diameter
#check DFA.DiameterProof.Cubic.transitive_diameter
#print axioms DFA.DiameterProof.Cubic.transitive_diameter
#check DFA.DiameterProof.Cubic.Affine.section_size
#print axioms DFA.DiameterProof.Cubic.Affine.section_size
#check DFA.DiameterProof.Cubic.Affine.affine_bound
#print axioms DFA.DiameterProof.Cubic.Affine.affine_bound
#check DFA.DiameterProof.Cubic.Factors.one_factor
#print axioms DFA.DiameterProof.Cubic.Factors.one_factor
#check DFA.DiameterProof.Cubic.Factors.reduced_bound
#print axioms DFA.DiameterProof.Cubic.Factors.reduced_bound
#check DFA.DiameterProof.Cubic.Factors.shrink
#print axioms DFA.DiameterProof.Cubic.Factors.shrink
#check DFA.DiameterProof.Cubic.alternating_quotients
#print axioms DFA.DiameterProof.Cubic.alternating_quotients
#check DFA.Cubic.simple_degree
#print axioms DFA.Cubic.simple_degree
#check DFA.Cubic.kohl
#print axioms DFA.Cubic.kohl
#check DFA.Cubic.order_count
#print axioms DFA.Cubic.order_count
#check DFA.Cubic.alternating
#print axioms DFA.Cubic.alternating
#check DFA.Cubic.transitive_groups
#print axioms DFA.Cubic.transitive_groups
#check DFA.Cubic.diameter_input
#print axioms DFA.Cubic.diameter_input
#check DFA.Cubic.permutation_bound
#print axioms DFA.Cubic.permutation_bound
#check DFA.Cubic.identity_lengths
#print axioms DFA.Cubic.identity_lengths
#check DFA.Cubic.balanced_identities
#print axioms DFA.Cubic.balanced_identities
#check DFA.Cubic.integer_separation
#print axioms DFA.Cubic.integer_separation
#check DFA.Cubic.separation_bound
#print axioms DFA.Cubic.separation_bound
#check DFA.Cubic.family_bound
#print axioms DFA.Cubic.family_bound
#check DFA.Cubic.family_superpolylog
#print axioms DFA.Cubic.family_superpolylog
#check DFA.Cubic.superpolylog
#print axioms DFA.Cubic.superpolylog
#check DFA.Cubic.short_word_ranks
#print axioms DFA.Cubic.short_word_ranks
#check DFA.Cubic.rank_fraction
#print axioms DFA.Cubic.rank_fraction
#check DFA.pair_bound
#print axioms DFA.pair_bound
#check DFA.pair_shortest_transfer
#print axioms DFA.pair_shortest_transfer
#check DFA.separation_threshold
#print axioms DFA.separation_threshold
#check DFA.TransformationLaw.small_image
#print axioms DFA.TransformationLaw.small_image
#check DFA.two_letter_images
#print axioms DFA.two_letter_images
#check DFA.prefix_rank_bound
#print axioms DFA.prefix_rank_bound
#check DFA.prefix_rank_log
#print axioms DFA.prefix_rank_log
#check DFA.Selector.Depth.count
#print axioms DFA.Selector.Depth.count
#check DFA.Bounds.natural_price
#print axioms DFA.Bounds.natural_price
#check DFA.Stream.natural_mask
#print axioms DFA.Stream.natural_mask
#check DFA.Linear.universal_gate
#print axioms DFA.Linear.universal_gate
#check DFA.Uniform.open_inverse
#print axioms DFA.Uniform.open_inverse
#check DFA.Splitting.period_tree
#print axioms DFA.Splitting.period_tree
#check DFA.Rows.Color.paint
#print axioms DFA.Rows.Color.paint
#check DFA.Rows.Color.sound
#print axioms DFA.Rows.Color.sound
#check DFA.Rows.Color.control
#print axioms DFA.Rows.Color.control
#check DFA.Physical.Grid.left_child
#print axioms DFA.Physical.Grid.left_child
#check DFA.Physical.Grid.right_child
#print axioms DFA.Physical.Grid.right_child
#check DFA.Physical.schedule
#print axioms DFA.Physical.schedule
#check DFA.Uniform.comparison
#print axioms DFA.Uniform.comparison
#check DFA.Assembly.captured
#print axioms DFA.Assembly.captured
#check DFA.Assembly.direct_cost
#print axioms DFA.Assembly.direct_cost
#check DFA.Verification.OrderCoverage.orders
#print axioms DFA.Verification.OrderCoverage.orders
#check DFA.Verification.scaled_input
#print axioms DFA.Verification.scaled_input
#check DFA.SharpInput.witnesses
#print axioms DFA.SharpInput.witnesses

/- Check the headline conclusions independently of the printer and
of any aliases for the functions inside the bounds. -/
open Real
universe u

example (h : DFA.Verification.Tables) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x≠y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b=y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c*(log n * log (log n))^(1/3:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  DFA.Revision.Paper.separation_bound h

example (h : DFA.Verification.Tables) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N,
      DFA.hS k ≤ DFA.hT k ∧ (DFA.hT k:ℝ) ≤ exp (C*log k^3/log (log k)) :=
  DFA.Revision.Paper.identity_lengths h

open DFA.Revision.Rank in
example (n d : ℕ) (pos : 1≤d) (le : d≤n) :
    let b := 2^d+d-1
    let m := (n-b)/(b+1)
    (1≤m → DFA.separationNumber m ≤ maximum false n d) ∧
    maximum false n d ≤ atMost (1+2*(n+1-d)/2^d) ∧
    (2≤m → ordinary true m ≤ maximum true n d) :=
  comparison pos le

example (h : DFA.Verification.Tables) :
    ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, ∀ n d : ℕ, (B:ℝ)≤(n:ℝ)/2^d →
      ∃ x y : List Bool, x≠y ∧ x.length=n ∧ y.length=n ∧
        (∀ b : Bool, x.count b=y.count b) ∧
        ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
          ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
          ∀ z : List Bool, z.length≤d →
            exp (c*(log ((n:ℝ)/2^d)*log (log ((n:ℝ)/2^d)))^(1/3:ℝ)) ≤
              ((Set.range fun s => A.evalFrom s z).ncard:ℝ) :=
  DFA.Revision.Paper.rank_uniform h
