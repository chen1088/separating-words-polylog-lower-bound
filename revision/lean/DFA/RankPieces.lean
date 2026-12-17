import DFA.RankExtrema

/-!
# Cutting words at all occurrences of a rare factor

Every occurrence ends one piece, including an occurrence
overlapping the preceding one. A final piece is included even
if empty. The total number of endpoints in the two words
bounds the number of completed pieces.
-/
namespace DFA.Revision.Rank
noncomputable section
open Classical Finset PrefixImages
variable {x y w z u : Word} {p : List Word} {n d : ℕ}

lemma total (x : Word) (d : ℕ) :
    ∑ z∈(Search.words d).toFinset, (ends x z).card ≤ x.length+1-d := by
  let W := (Search.words d).toFinset
  have len (v : Word) (h : v∈W) : v.length=d :=
    Search.mem_words.mp (List.mem_toFinset.mp h)
  have disjoint : (↑W : Set Word).PairwiseDisjoint (ends x) := by
    intro v hv u hu ne
    apply disjoint_left.mpr
    intro i hi hj
    have same := (len _ hv).trans (len _ hu).symm
    rcases List.suffix_or_suffix_of_suffix (mem_filter.mp hi).2 (mem_filter.mp hj).2 with h|h
    · exact ne (h.eq_of_length same)
    exact ne (h.eq_of_length same.symm).symm
  have incl : W.biUnion (ends x) ⊆ Icc d x.length := by
    intro i hi
    obtain ⟨v,hv,e⟩ := mem_biUnion.mp hi
    rw [← len v hv]
    exact (mem_filter.mp e).1
  have bound := Finset.card_le_card incl
  rw [card_biUnion disjoint,Nat.card_Icc] at bound
  exact bound

def cutBound (n d : ℕ) := 1+(2*(n+1-d))/2^d

lemma sparse (d : ℕ) (hx : x.length=n) (hy : y.length=n) :
    ∃ z : Word, z.length=d ∧ (ends x z).card+1≤cutBound n d ∧
      (ends y z).card+1≤cutBound n d := by
  let W := (Search.words d).toFinset
  have bound : ∑ z∈W, ((ends x z).card+(ends y z).card) ≤ 2*(n+1-d) := by
    rw [sum_add_distrib,two_mul]
    exact Nat.add_le_add (hx ▸ total x d : _ ≤ n+1-d) (hy ▸ total y d : _ ≤ n+1-d)
  suffices ∃ z∈W, (ends x z).card+(ends y z).card≤(2*(n+1-d))/2^d by
    obtain ⟨z,hz,h⟩ := this
    unfold cutBound
    exact ⟨z,Search.mem_words.mp (List.mem_toFinset.mp hz),by omega,by omega⟩
  by_contra! bad
  have m : ∑ _z∈W, (2*(n+1-d)/2^d+1) ≤
      ∑ z∈W, ((ends x z).card+(ends y z).card) := sum_le_sum bad
  rw [sum_const,smul_eq_mul,show W.card=2^d from PrefixImages.size d] at m
  exact not_le.mpr (Nat.lt_mul_div_succ _ (by positivity : 0<2^d)) (m.trans bound)

lemma last_end (w z : Word) (a : Bool) :
    ends (w++[a]) z =
      if z <:+ w++[a] then insert (w.length+1) (ends w z) else ends w z := by
  ext i
  by_cases h : i≤w.length
  · have ne : i≠w.length+1 := by omega
    split <;> simp [ends,ne,List.take_append_of_le_length h,h,show i≤w.length+1 by omega]
  have miss : i∉ends w z := fun t => h (mem_Icc.mp (mem_filter.mp t).1).2
  by_cases e : i=w.length+1
  · subst i
    have len : (w++[a]).length=w.length+1 := by simp
    have finish : (w++[a]).take (w.length+1)=w++[a] := by rw [← len,List.take_length]
    split
    · rename_i hit
      have le := hit.length_le
      simp [ends,finish,le,len,hit,show z.length≤w.length+1 by omega]
    rename_i no
    simp [ends,finish,no]
  split <;> simp [miss,e,ends,show ¬i≤w.length+1 by omega,show ¬i≤w.length by omega]

inductive Split (z : Word) : Word → List Word → Word → Prop where
  | start : Split z [] [] []
  | cut {w p u a} : Split z w p u → z <:+ w++[a] →
      Split z (w++[a]) (p++[u++[a]]) []
  | more {w p u a} : Split z w p u → ¬z <:+ w++[a] →
      Split z (w++[a]) p (u++[a])

lemma split_exists (z w : Word) : ∃ p u, Split z w p u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_,_,.start⟩
  | append_singleton l a ih =>
    obtain ⟨p,u,h⟩ := ih
    by_cases hit : z <:+ l++[a]
    · exact ⟨_,_,h.cut hit⟩
    exact ⟨_,_,h.more hit⟩

lemma Split.recover (h : Split z w p u) : p.flatten++u=w := by
  induction h with
  | start => rfl
  | cut _ _ ih => simp [List.flatten_append,← ih,List.append_assoc]
  | more _ _ ih => simp [← ih,List.append_assoc]

lemma Split.length (h : Split z w p u) (pos : 1≤z.length) : p.length=(ends w z).card := by
  have miss (w : Word) : w.length+1∉ends w z :=
    fun e => (Nat.not_succ_le_self _) (mem_Icc.mp (mem_filter.mp e).1).2
  induction h with
  | start =>
    have empty : ends [] z=∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro i hi
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_filter.mp hi).1
      simp at r
      omega
    rw [empty]; rfl
  | cut _ hit ih =>
    rw [last_end,if_pos hit,card_insert_of_not_mem (miss _),List.length_append,ih]
    rfl
  | more _ no ih => rw [last_end,if_neg no,ih]

lemma label (p q : List Word) (ne : p≠q) :
    ∃ f : Word → Bool, p.map f≠q.map f := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => contradiction
    | cons => exact ⟨fun _ => false,by simp⟩
  | cons x p ih =>
    cases q with
    | nil => exact ⟨fun _ => false,by simp⟩
    | cons y q =>
      by_cases e : x=y
      · subst y
        obtain ⟨f,h⟩ := ih q (fun e => ne (e ▸ rfl))
        exact ⟨f,by simp [h]⟩
      exact ⟨fun u => decide (x=u),by simp [e]⟩

end
end DFA.Revision.Rank
