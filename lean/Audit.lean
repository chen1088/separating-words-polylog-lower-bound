import DFA

/-! Inspect both the conclusions and the arguments that are supplied
from the literature. Replay.lean also inspects transitive dependencies. -/

-- The ordinary acceptance predicate and the exact extremum.
#check DFA.separation_from_structure
#check DFA.superpolylog_from_structure
#check DFA.separation_from_classification
#check DFA.superpolylog_from_classification
#check DFA.separation_bound
#check DFA.superpolylog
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

-- The proof without minimum degrees. Show the exact external data.
#print DFA.Verification.StandardData
#print DFA.Verification.Entry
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
#check DFA.Verification.Entry.checked
#check DFA.Verification.StandardData.degree
#check DFA.Verification.StandardData.kohl
#check DFA.Verification.scaled_input
#check DFA.diameter_from_structure
#check DFA.helfgott_seress_from_structure
#check DFA.from_structure
#check DFA.DiameterProof.Rich.samples
#check DFA.DiameterProof.splitting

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
#check DFA.SharpInput.witnesses
#check DFA.SharpInput.ratios

#print axioms DFA.helfgott_seress_from_structure
#print axioms DFA.from_structure
#print axioms DFA.separation_from_structure
#print axioms DFA.superpolylog_from_structure
#print axioms DFA.exact_extremum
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
#print axioms DFA.separation_bound
#print axioms DFA.superpolylog
