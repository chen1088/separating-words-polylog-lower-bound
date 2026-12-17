import DFA.CubicGrowth
import DFA.DiameterReduction

/-!
# The phases of list growth

A phase consists of twelve doublings. The cost in log radius is at
most 240 L². The next phase halves the threshold on orbit size.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling

variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)} {A : Finset E}
  {n m b t z Z : ℕ}

structure Run (S : Set (Perm E)) (b z Z : ℕ) : Prop where
  babai : AlternatingQuotients
  rich : Rich S
  big : 2000000 ≤ Fintype.card E
  pos : 1 ≤ b
  price : LocalBound (Fintype.card E) b (2^z)
  ongoing : ¬Complete S Z

lemma Run.iterate (r : Run S b z Z)
    (h : Chain S b (2^t) A) (large : floorSize (Fintype.card E) b < A.card)
    (i : ℕ) (cost : t+i*(10*bits (Fintype.card E))+670*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Chain S b (2^(t+i*(10*bits (Fintype.card E)))) B ∧ A.card ≤ B.card ∧
      i*A.card ≤ (B.card-A.card)*(2*bits (Fintype.card E)) := by
  induction i with
  | zero => exact ⟨A,by simpa using h,le_rfl,by simp⟩
  | succ i ih =>
    rw [Nat.succ_mul] at cost
    obtain ⟨B,hB,ab,g⟩ := ih (by omega)
    obtain ⟨C,hC,bc,d⟩ := hB.advance r.babai r.rich r.big r.pos (large.trans_le ab)
      r.price (by omega) r.ongoing
    refine ⟨C,?_,ab.trans bc,?_⟩
    · rw [Nat.succ_mul,←Nat.add_assoc]; exact hC
    rw [Nat.succ_mul]
    apply (Nat.add_le_add g (ab.trans d)).trans
    rw [←Nat.add_mul,show B.card-A.card+(C.card-B.card) = C.card-A.card by omega]

lemma Run.double (r : Run S b z Z)
    (h : Chain S b (2^t) A) (large : floorSize (Fintype.card E) b < A.card)
    (cost : t+20*bits (Fintype.card E)^2+670*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Chain S b (2^(t+20*bits (Fintype.card E)^2)) B ∧ 2*A.card ≤ B.card := by
  have eq : 20*bits (Fintype.card E)^2 = 2*bits (Fintype.card E)*(10*bits (Fintype.card E)) := by ring
  rw [eq] at cost ⊢
  obtain ⟨B,c,a,u⟩ := r.iterate h large _ cost
  rw [mul_comm (2*bits _)] at u
  have := Nat.le_of_mul_le_mul_right u (Nat.mul_pos (by decide) (bits_pos _))
  exact ⟨B,c,by omega⟩

lemma Run.repeatDouble (r : Run S b z Z)
    (h : Chain S b (2^t) A) (large : floorSize (Fintype.card E) b < A.card)
    (i : ℕ) (cost : t+i*(20*bits (Fintype.card E)^2)+670*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Chain S b (2^(t+i*(20*bits (Fintype.card E)^2))) B ∧ 2^i*A.card ≤ B.card := by
  induction i with
  | zero => exact ⟨A,by simpa using h,by simp⟩
  | succ i ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at cost
    obtain ⟨B,hB,ab⟩ := ih (by omega)
    have le := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)).trans ab
    obtain ⟨C,hC,bc⟩ := r.double hB (large.trans_le le) cost
    refine ⟨C,?_,?_⟩
    · rw [Nat.succ_mul,←Nat.add_assoc]; exact hC
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ab).trans bc

def startTime (n b : ℕ) := 5000000 * (bits n)^2 * b

def reserve (n b : ℕ) := 5001000 * (bits n)^2 * b

lemma room (n : ℕ) (p : 1 ≤ b) :
    startTime n b + 12*(20*bits n^2)+670*bits n ≤ reserve n b := by
  have a : bits n ≤ bits n^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (bits_pos _)
  have b' := Nat.le_mul_of_pos_right (bits n^2) p
  unfold startTime reserve
  rw [Nat.mul_assoc 5000000,Nat.mul_assoc 5001000]
  omega

lemma Run.phase (r : Run S b z Z)
    (h : Chain S b (2^(startTime (Fintype.card E) b)) A)
    (large : floorSize (Fintype.card E) b < A.card) (funds : reserve (Fintype.card E) b+z ≤ Z) :
    ∃ B, Chain S (b+1) (2^(startTime (Fintype.card E) (b+1))) B ∧
      floorSize (Fintype.card E) (b+1) < B.card := by
  obtain ⟨B,c,more⟩ := r.repeatDouble h large 12
    ((Nat.add_le_add_right (room _ r.pos) _).trans funds)
  have len : 12*(20*bits (Fintype.card E)^2) ≤ 5000000*bits (Fintype.card E)^2 := by omega
  refine ⟨B,c.weaken (Nat.le_succ _) (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · unfold startTime
    rw [Nat.mul_succ]
    exact Nat.add_le_add_left len _
  apply lt_of_lt_of_le _ more
  have e := Nat.mul_lt_mul_of_pos_left large (Nat.two_pow_pos 12)
  unfold floorSize at *
  rw [Nat.mul_succ,Nat.add_comm (12*b),pow_add,mul_assoc]
  exact e


def firstSize (n : ℕ) := floorSize n 1 + 1

lemma initial_bounds (big : 2^66 ≤ n) :
    2*firstSize n ≤ n ∧ n^firstSize n ≤ 2^(startTime n 1) := by
  have p := bits_pos n
  have t : firstSize n ≤ 5000000*bits n := by
    unfold firstSize floorSize minimum
    omega
  constructor
  · have pos := show n≠0 by omega
    have a := (seed_space ((Nat.pow_le_iff_le_log (by decide : 1<2) pos).mp big)).trans
      (Nat.pow_log_le_self _ pos)
    have c : 10*(1000000*bits n^2) ≤ n := a
    have q : bits n ≤ bits n^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ p
    omega
  apply (pay_power _ _).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold startTime
  rw [mul_one,sq,←mul_assoc]
  exact Nat.mul_le_mul_right _ t

lemma begin_point (big : 2^66 ≤ Fintype.card E) (rich : Rich S)
    (small : A.card < firstSize (Fintype.card E)) {x : E} (fresh : x∉A) :
    nextPoint S 1 (2^(startTime (Fintype.card E) 1)) A x := by
  obtain ⟨space,c⟩ := initial_bounds big
  have sub : Aᶜ ⊆ targets S (2^(startTime (Fintype.card E) 1)) A x := by
    intro y hy
    let i := Function.Embedding.subtype (· ∈ insert x A)
    have r : Fintype.card (↥(insert x A)) + 2 ≤ Fintype.card E := by
      rw [Fintype.card_coe,card_insert_of_not_mem fresh]
      omega
    obtain ⟨g,cost,e⟩ := rich.represent i (i.trans (swap x y).toEmbedding) r
    rw [Fintype.card_coe,card_insert_of_not_mem fresh] at cost
    have q := (Nat.pow_le_pow_right (by omega : 0 < Fintype.card E) small).trans c
    refine mem_filter.mpr ⟨mem_univ _,g,cost.weaken q,?_,?_⟩
    · intro z hz
      have zx : z ≠ x := fun t => fresh (t ▸ hz)
      have zy : z ≠ y := fun t => mem_compl.mp hy (t ▸ hz)
      exact (e ⟨z,mem_insert_of_mem hz⟩).trans (swap_apply_of_ne_of_ne zx zy)
    exact (e ⟨x,mem_insert_self _ _⟩).trans (swap_apply_left _ _)
  have k := card_le_card sub
  rw [card_compl] at k
  exact ⟨fresh,by omega⟩

lemma begin_list (big : 2^66 ≤ Fintype.card E) (rich : Rich S) :
    ∃ A, Chain S 1 (2^(startTime (Fintype.card E) 1)) A ∧
      floorSize (Fintype.card E) 1 < A.card := by
  have space := (initial_bounds big).1
  obtain ⟨A,_,num⟩ := exists_subset_card_eq (show firstSize (Fintype.card E) ≤
    (univ : Finset E).card by rw [card_univ]; omega)
  have k : ∀ B : Finset E, B.card ≤ firstSize (Fintype.card E) →
      Chain S 1 (2^(startTime (Fintype.card E) 1)) B := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact fun _ => .start
    | @insert x B fresh ih =>
      rw [card_insert_of_not_mem fresh]
      intro size
      exact (ih (by omega)).step (begin_point big rich size fresh)
  exact ⟨_,k _ num.le,by rw [num]; exact Nat.lt_succ_self _⟩

def Affordable (n Z : ℕ) :=
  ∀ b, 1 ≤ b → 2^b ≤ n → ∃ z, LocalBound n b (2^z) ∧ reserve n b+z ≤ Z

/-- A failure of the diameter bound would supply unbounded lists. -/
theorem complete (babai : AlternatingQuotients) (big : 2^66 ≤ Fintype.card E)
    (rich : Rich S) (price : Affordable (Fintype.card E) Z) : Complete S Z := by
  by_contra ongoing
  have grow (b : ℕ) (pos : 1 ≤ b) :
      ∃ A, Chain S b (2^(startTime (Fintype.card E) b)) A ∧
        floorSize (Fintype.card E) b < A.card := by
    induction b,pos using Nat.le_induction with
    | base => exact begin_list big rich
    | succ b p ih =>
      obtain ⟨A,h,large⟩ := ih
      have le := ((phase_limit _ _).trans large.le).trans (card_le_univ _)
      obtain ⟨z,u,f⟩ := price b p le
      have r : Run S b z Z := ⟨babai,rich,by omega,p,u,ongoing⟩
      exact r.phase h large f
  obtain ⟨A,_,large⟩ := grow _ (bits_pos (Fintype.card E))
  exact (not_le_of_gt (bits_up (Fintype.card E)))
    (((phase_limit _ _).trans large.le).trans (card_le_univ _))

theorem cost_of_local (babai : AlternatingQuotients) (big : 2^66 ≤ n)
    (price : Affordable n Z) : worst n ≤ 2^Z := by
  apply worst_le
  intro X gen v
  have h : 2^66 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have c := complete babai h (rich_on_points gen) (Z:=Z) (by rwa [Fintype.card_fin])
  obtain ⟨u,w,e⟩ := lift_one (S:=X) (alternatingGroup (Fin n)).subtype (c v v.property)
  exact (show u=v from Subtype.ext e) ▸ w

end
end DFA.DiameterProof.Cubic
