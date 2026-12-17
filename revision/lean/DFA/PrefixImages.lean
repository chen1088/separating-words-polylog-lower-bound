import DFA.SmallImage

/-!
# A prefix automaton bounds how long the test words can be

In the automaton for the singleton {x}, the non-sink images of z are
prefixes of x ending in z. For a fixed length d, each long enough
prefix contributes to exactly one z. The overlap of occurrences is harmless.
-/

namespace DFA.PrefixImages
open Finset
variable {x y u v z : Word} {d : ℕ}

abbrev Prefix (x : Word) := ↥(x.inits.toFinset)

def state (h : u <+: x) : Prefix x :=
  ⟨u,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr h)⟩

lemma prefix_of (p : Prefix x) : p.val <+: x :=
  (List.mem_inits _ _).mp (List.mem_toFinset.mp p.property)

def extend (x u : Word) : Option (Prefix x) :=
  if h : u <+: x then some (state h) else none

def path (x : Word) : DFA Bool (Option (Prefix x)) where
  start := some (state List.nil_prefix)
  accept := {some (state (List.prefix_refl x))}
  step s b := s.bind fun p => extend x (p.val ++ [b])

lemma sink (x z : Word) : (path x).evalFrom none z = none := by
  induction z with
  | nil => rfl
  | cons b z ih => exact ih

lemma read (p : Prefix x) (z : Word) :
    (path x).evalFrom (some p) z = extend x (p.val ++ z) := by
  induction z generalizing p with
  | nil => simp [extend,prefix_of p,state]
  | cons b z ih =>
    change (path x).evalFrom (extend x (p.val ++ [b])) z = _
    by_cases h : p.val ++ [b] <+: x
    · rw [show extend x (p.val ++ [b]) = some (state h) by simp [extend,h], ih]
      simp [state]
    · have bad : ¬ (p.val ++ b::z) <+: x := by
        intro good
        apply h
        exact (show p.val ++ [b] <+: p.val ++ b::z from ⟨z,by simp⟩).trans good
      simp [extend,h,bad,sink]

lemma accepts (x z : Word) : z ∈ (path x).accepts ↔ z = x := by
  rw [mem_accepts,eval]
  change (path x).evalFrom (some (state List.nil_prefix)) z = some (state (List.prefix_refl x)) ↔ _
  rw [read]
  change extend x z = _ ↔ _
  constructor
  · intro e
    unfold extend at e
    split at e
    · exact congrArg Subtype.val (Option.some.inj e)
    · contradiction
  · rintro rfl
    simp [extend]

def ends (x z : Word) : Finset ℕ :=
  (Icc z.length x.length).filter (fun i => z <:+ x.take i)

theorem rank_le (x z : Word) : wordRank (path x) z ≤ (ends x z).card + 1 := by
  let atEnd (i : ℕ) : Option (Prefix x) := some (state (List.take_prefix i x))
  have incl : Set.range (fun p => (path x).evalFrom p z) ⊆
      insert none (atEnd '' (↑(ends x z) : Set ℕ)) := by
    rintro _ ⟨p,rfl⟩
    cases p with
    | none => simp [sink]
    | some p =>
      dsimp only
      rw [read,extend]
      split
      · rename_i good
        have take : x.take (p.val ++ z).length = p.val ++ z := by
          obtain ⟨r,eq⟩ := good
          exact (congrArg (List.take (p.val ++ z).length) eq.symm).trans List.take_left
        right
        refine ⟨(p.val ++ z).length,?_,?_⟩
        · change _ ∈ ends x z
          rw [ends,mem_filter,mem_Icc,take]
          exact ⟨⟨(List.suffix_append p.val z).length_le,good.length_le⟩,List.suffix_append _ _⟩
        · exact congrArg some (Subtype.ext take)
      · exact Set.mem_insert _ _
  apply (Set.ncard_le_ncard incl).trans
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact (Set.ncard_image_le (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_Finset _)


lemma size (d : ℕ) : (Search.words d).toFinset.card = 2^d := by
  have nd : (Search.words d).Nodup := by
    induction d with
    | zero => simp [Search.words]
    | succ i ih =>
      rw [Search.words,List.nodup_append]
      refine ⟨ih.map List.cons_injective,ih.map List.cons_injective,?_⟩
      intro w hw ht
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨t,_,eq⟩ := List.mem_map.mp ht
      cases eq
  rw [List.toFinset_card_of_nodup nd]
  clear nd
  induction d with
  | zero => rfl
  | succ i ih => simp [Search.words,ih,pow_succ,Nat.mul_two]

lemma rare (x : Word) (d : ℕ) :
    ∃ z : Word, z.length = d ∧ (ends x z).card ≤ (x.length + 1 - d) / 2^d := by
  let W := (Search.words d).toFinset
  have hw : W.card = 2^d := size d
  have len (u : Word) (h : u ∈ W) : u.length = d :=
    Search.mem_words.mp (List.mem_toFinset.mp h)
  have disjoint : (↑W : Set Word).PairwiseDisjoint (ends x) := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have eq := (len _ hu).trans (len _ hv).symm
    rcases List.suffix_or_suffix_of_suffix (mem_filter.mp hi).2 (mem_filter.mp hj).2 with e|e
    · exact ne (e.eq_of_length eq)
    · exact ne (e.eq_of_length eq.symm).symm
  have sub : W.biUnion (ends x) ⊆ Icc d x.length := by
    intro i hi
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp hi
    rw [← len u hu]
    exact (mem_filter.mp e).1
  have total := Finset.card_le_card sub
  rw [card_biUnion disjoint,Nat.card_Icc] at total
  by_contra! bad
  let b := (x.length + 1 - d) / 2^d
  have many : ∑ _u ∈ W, (b+1) ≤ ∑ u ∈ W, (ends x u).card :=
    sum_le_sum fun u hu => bad u (len u hu)
  rw [sum_const,smul_eq_mul,hw] at many
  exact not_le.mpr (Nat.lt_mul_div_succ (x.length+1-d) (by positivity : 0 < 2^d)) (many.trans total)

end DFA.PrefixImages

namespace DFA

/-- For each pair and every d there is a separator with at least one
d-letter word of small rank. The quotient is integer division. -/
theorem prefix_rank_bound {x y : Word} (ne : x ≠ y) (d : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (A : DFA Bool σ),
      ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) ∧ ∃ z : Word,
        z.length = d ∧ wordRank A z ≤ (x.length + 1 - d) / 2^d + 1 := by
  obtain ⟨z,hz,low⟩ := PrefixImages.rare x d
  refine ⟨_,inferInstance,PrefixImages.path x,?_,z,hz,(PrefixImages.rank_le x z).trans ?_⟩
  · rw [PrefixImages.accepts,PrefixImages.accepts]
    exact fun e => ne (e.mp rfl).symm
  · exact Nat.add_le_add_right low 1

/-- At the logarithmic endpoint the rank guarantee is bounded by two. -/
theorem prefix_rank_log {x y : Word} (ne : x ≠ y) (hx : 2 ≤ x.length) :
    ∃ (σ : Type) (_ : Fintype σ) (A : DFA Bool σ),
      ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) ∧ ∃ z : Word,
        z.length = Nat.log 2 x.length ∧ wordRank A z ≤ 2 := by
  let d := Nat.log 2 x.length
  obtain ⟨σ,f,A,sep,z,hz,h⟩ := prefix_rank_bound ne d
  refine ⟨σ,f,A,sep,z,hz,h.trans ?_⟩
  have pos : 1 ≤ d := Nat.le_log_of_pow_le (by decide) hx
  have hi : x.length < 2^d * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have small : (x.length + 1 - d) / 2^d < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mpr
    rw [Nat.mul_comm]
    omega
  omega

end DFA
