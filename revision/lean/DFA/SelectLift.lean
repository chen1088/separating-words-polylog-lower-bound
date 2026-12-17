import DFA.PrefixLabels

/-!
# Selecting a successful scalar lift

At least one trial starts with an actual matrix of the covering
group. Every successful trial yields the correct projective word
because its output certifies group membership and the candidate
is a scalar multiple of the unknown matrix.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Circuit Selector Sampling
open DFA.Schedule
variable {F I J G K T Q : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    [Group G] [Group Q] [Group K] [Group T] [Fintype Q]
    {ρ : K →* Square I F} {τ : G →* Square I F} {q : G →* Q} {p : K →* T}
    {s : T → K} {n d h l b u r : ℕ} {A : Input T}

def selection (I F : Type) [Fintype I] [Fintype F] (d n h : ℕ) :=
  Attempt.pay d n h+3*(bits I+bits F)+8

lemma scalar_count (I F : Type) [Fintype I] [Fintype F] :
    Fintype.card (I × F)≤2^(bits I+bits F) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (bits_cap I) (bits_cap F)

theorem select (C : Cover ρ τ q) (m : Projective ρ p) (lift : RightInverse s p)
    (t : I) (a : ∀ w, Attempt τ A (candidate ρ s t w) n d) (pos : 1≤d)
    (size : Fintype.card Q≤2^h) :
    ∃ f : ℕ → T → Token τ Q, (∀ i<n, Seen A (selection I F d n h) (f i)) ∧
      ∀ y, product (fun i => C.output p (f i y)) n=y := by
  have ex (y : T) : ∃ w, (a w).accept q y := by
    obtain ⟨w,hw⟩ := some_actual ρ s t y
    exact ⟨w,(a w).complete C y _ hw⟩
  obtain ⟨pick,good,cheap⟩ := Circuit.first (scalar_count I F)
    (fun w => (a w).select q size pos) ex
  refine ⟨fun i y => (a (pick y)).send q i y,?_,?_⟩
  · intro i hi
    have see (w : I × F) := ((a w).sent q size pos i hi).more
      (Nat.le_add_right (Attempt.pay d n h) (2*(bits I+bits F)+5))
    have seen := Seen.select (scalar_count I F) cheap
      (g:=fun w => (a w).send q i) (fun w => (see w).more (by omega))
    exact seen.more (by unfold selection; omega)
  intro y
  exact ((a (pick y)).recover C m y (s y) ⟨_,actual ρ s t (pick y) y⟩
    (good y)).trans (lift y)

variable [Fintype G]

omit [Group Q] in
lemma token_count (faith : Injective τ) (size : Fintype.card Q≤2^h) :
    Fintype.card (Token τ Q)≤2^(h+4*weight (Fintype.card F) (Fintype.card I)+h) := by
  have cap := (letter_bound faith).trans (show Fintype.card F^(4*Fintype.card I) ≤
      2^(4*weight (Fintype.card F) (Fintype.card I)) by
    rw [Nat.mul_comm 4 (Fintype.card I),pow_mul,Nat.mul_comm 4 (weight _ _),pow_mul]
    exact Nat.pow_le_pow_left (vectors _ _) _)
  unfold Token
  rw [Fintype.card_prod,Fintype.card_prod,Nat.add_assoc,pow_add,pow_add]
  exact Nat.mul_le_mul size (Nat.mul_le_mul cap size)

def fullDepth (I F : Type) [Fintype I] [Fintype F] (l u h b : ℕ) :=
  selection I F (Reduction.readTime I F (1+b*pace I F+2*pace I F) l u
    (4*weight (Fintype.card F) (Fintype.card I))) (l+1) h

def readPrice (I F : Type) [Fintype I] [Fintype F] (l u h b r d : ℕ) :=
  let z := weight (Fintype.card F) (Fintype.card I)
  (l+1)*outCost (2^(h+4*z+h)) d (fullDepth I F l u h b)
    (feeBase (Fintype.card F) r (Fintype.card I) d)

theorem read [Fintype T] [IsSimpleGroup T] [Fintype K] [Fintype J]
    (C : Cover ρ τ q) (m : Projective ρ p) (abs : Absolute ρ) (nt : Nonabelian T)
    (R : Reduction τ l u) (size : Fintype.card Q≤2^h) (diam : ClassDiameter T d)
    (pos : 0<d) (depth : 4*bits I≤b) (large : 2*Fintype.card J<Fintype.card I)
    {z : K} (hz : Update J (ρ z)) (nz : p z≠1) :
    Control.ReadCost T (readPrice I F l u h b (Fintype.card J) d) := by
  obtain ⟨s,lift⟩ := m.onto.hasRightInverse
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let t := Classical.choice (inferInstance : Nonempty I)
  have all := all_views m lift large hz nz (Circuit.basis nt diam pos) depth
  have seen := candidate_depth abs (by omega) all t
  let L := 4*weight (Fintype.card F) (Fintype.card I)
  have cap : Fintype.card (Letter τ)≤2^L := by
    apply (letter_bound C.faith).trans
    unfold L
    rw [Nat.mul_comm 4 (Fintype.card I),pow_mul,Nat.mul_comm 4 (weight _ _),pow_mul]
    exact Nat.pow_le_pow_left (vectors _ _) _
  let a := fun w => Classical.choice (R.attempt cap (by omega) (seen w))
  obtain ⟨f,visible,value⟩ := select C m lift t a
    (by unfold Reduction.readTime Reduction.time; omega) size
  exact Circuit.reader nt (Nat.succ_pos _) diam (token_count C.faith size)
    f (C.output p) visible value

end
end DFA.Revision.MatrixGroup
