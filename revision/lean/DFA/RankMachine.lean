import DFA.RankPieces

/-!
# Simulating the shorter separator between cuts

Track the suffix through every step, including across a cut.
The buffer for the unfinished piece can be capped at the input
length. From an arbitrary state, reading the cutting word forces
the suffix and clears that buffer on the final letter.
-/
namespace DFA.Revision.Rank
noncomputable section
open Classical Finset Function
variable {σ : Type} {w x y z u : Word} {n d : ℕ} {p : List Word}

abbrev Box (n : ℕ) :=
  ↥((range (n+1)).biUnion fun i => (Search.words i).toFinset)

def store (w : Word) (le : w.length≤n) : Box n :=
  ⟨w,mem_biUnion.mpr ⟨w.length,mem_range.mpr (Nat.lt_succ_of_le le),
    List.mem_toFinset.mpr (Search.mem_words.mpr rfl)⟩⟩

def buffer (n : ℕ) (w : Word) : Box n :=
  store (w.take n) (by rw [List.length_take]; exact min_le_left _ _)

def recent (d : ℕ) (w : Word) : Box d :=
  store (w.drop (w.length-d)) (by rw [List.length_drop]; omega)

lemma read_buffer (le : w.length≤n) : (buffer n w).val=w :=
  List.take_of_length_le le

lemma read_recent (d : ℕ) (w : Word) (a : Bool) :
    recent d ((recent d w).val++[a])=recent d (w++[a]) := by
  apply Subtype.ext
  simp only [recent,store,List.length_append,List.length_singleton,List.length_drop,
    ← List.drop_append_of_le_length (Nat.sub_le w.length d),List.drop_drop]
  congr 1
  omega

lemma ends_with (z w : Word) : (recent z.length w).val=z ↔ z <:+ w := by
  rw [List.suffix_iff_eq_drop]
  exact eq_comm

abbrev Memory (σ : Type) (d n : ℕ) := σ × Box d × Box n

def step (z : Word) (n : ℕ) (f : Word → Bool) (A : DFA Bool σ)
    (s : Memory σ z.length n) (a : Bool) : Memory σ z.length n :=
  let t := recent z.length (s.2.1.val++[a])
  let v := s.2.2.val++[a]
  if t.val=z then (A.step s.1 (f v),t,buffer n []) else (s.1,t,buffer n v)

def machine (z : Word) (n : ℕ) (f : Word → Bool) (A : DFA Bool σ) :
    DFA Bool (Memory σ z.length n) where
  start := (A.start,recent z.length [],buffer n [])
  step := step z n f A
  accept := {s | A.step s.1 (f s.2.2.val)∈A.accept}

variable (n : ℕ) (f : Word → Bool) (A : DFA Bool σ)

lemma suffix (z : Word) (s : Memory σ z.length n) (w : Word) :
    ((machine z n f A).evalFrom s w).2.1=recent z.length (s.2.1.val++w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have e : s.2.1.val.length≤z.length := by
      obtain ⟨i,l,h⟩ := mem_biUnion.mp s.2.1.property
      have := Search.mem_words.mp (List.mem_toFinset.mp h)
      rw [this]
      exact Nat.le_of_lt_succ (mem_range.mp l)
    apply Subtype.ext
    simp [machine,evalFrom,recent,store,Nat.sub_eq_zero_of_le e]
  | append_singleton l a ih =>
    rw [evalFrom_of_append]
    generalize h : (machine z n f A).evalFrom s l=t at ih ⊢
    change (step z n f A t a).2.1=_
    simp only [step,ih,read_recent,List.append_assoc]
    split <;> rfl

lemma reset (z : Word) (pos : 1≤z.length) (s : Memory σ z.length n) :
    ∃ i : σ, (machine z n f A).evalFrom s z=(i,recent z.length z,buffer n []) := by
  have clear := suffix n f A z s z
  have last : recent z.length (s.2.1.val++z)=recent z.length z := by
    apply Subtype.ext
    simp [recent,store]
  rw [last] at clear
  have e : (recent z.length z).val=z := (ends_with z z).mpr (List.suffix_refl z)
  suffices ∀ w : Word, 1≤w.length →
      ((machine z n f A).evalFrom s w).2.1=recent z.length z →
      ∃ i : σ, (machine z n f A).evalFrom s w=(i,recent z.length z,buffer n []) from
    this z pos clear
  intro w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton l a _ =>
    rw [evalFrom_of_append]
    generalize (machine z n f A).evalFrom s l=t
    intro _
    change (step z n f A t a).2.1=_ → ∃ i, step z n f A t a=_
    simp only [step]
    split
    · intro h
      change recent z.length (t.2.1.val++[a])=recent z.length z at h
      exact ⟨_,by rw [h]⟩
    rename_i miss
    intro h
    exact False.elim (miss ((congrArg Subtype.val h).trans e))

theorem image [Fintype σ] (z : Word) (pos : 1≤z.length) :
    wordRank (machine z n f A) z≤Fintype.card σ := by
  let back (i : σ) : Memory σ z.length n := (i,recent z.length z,buffer n [])
  have incl : Set.range (fun s => (machine z n f A).evalFrom s z) ⊆ Set.range back := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨i,h⟩ := reset n f A z pos s
    exact ⟨i,h.symm⟩
  apply (Set.ncard_le_ncard incl).trans
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans_eq ((Set.ncard_univ σ).trans Nat.card_eq_fintype_card)

end
end DFA.Revision.Rank
