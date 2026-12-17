import DFA.FactorList
import DFA.CubicPhases

/-!
# The larger batch and the cost of doubling

Fix a gain t throughout the degree induction. In a phase with
threshold b ≥ t we can ask for floor(tm/L) additional points at
one radius, where L is the bit length of the ambient degree.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Equiv Perm Finset Sampling Cubic
variable {n m b t u z Z : ℕ}

lemma longer_exit (u z n : ℕ) :
    n^653 * (4^bits n * (2^z*3+3) * (3*layerCost n (2^u))) ≤ 2^(u+680*bits n+z) := by
  rw [show n^653 * (4^bits n * (2^z*3+3) * (3*layerCost n (2^u))) =
    3*(n^653 * (4^bits n * (2^z*3+3) * layerCost n (2^u))) by ring]
  apply (Nat.mul_le_mul (by decide : 3≤2^2) (exit_cost _ _ _)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := bits_pos n; omega)

lemma longer_growth (big : 3 ≤ n) (u : ℕ) :
    n*3*(3*layerCost n (2^u)) ≤ 2^(u+12*bits n) := by
  rw [show n*3*(3*layerCost n (2^u))=3*(n*3*layerCost n (2^u)) by ring]
  apply (Nat.mul_le_mul (by decide : 3≤2^2) (growth_cost big u)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := bits_pos n; omega)

lemma Wide.mono (w : Wide n b m) {j : ℕ} (le : m≤j) : Wide n b j :=
  ⟨w.1.trans le,w.2.trans le⟩

variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)} {A X : Finset E}

structure Phase (S : Set (Perm E)) (t b z Z : ℕ) : Prop where
  len : Descent.CoarseLength
  rich : Rich S
  big : 2000000 ≤ Fintype.card E
  pos : 1 ≤ t
  le : t ≤ b
  price : LocalBound (Fintype.card E) b (2^z)
  ongoing : ¬Cubic.Complete S Z

lemma Phase.next (r : Phase S t b z Z) (h : Cubic.Chain S b (2^u) A)
    (w : Wide (Fintype.card E) b A.card)
    (limit : X.card*bits (Fintype.card E) ≤ t*A.card)
    (funds : u+680*bits (Fintype.card E)+z ≤ Z) :
    ∃ x, Cubic.nextPoint S b (2^(u+12*bits (Fintype.card E))) (A ∪ X) x := by
  have e : 2^b ≤ Fintype.card E :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤256*b)).trans
      (w.2.trans (card_le_univ _))
  obtain ⟨H,Y,q,c,fix,V,miss,ok⟩ := chosen_chart r.len h (r.pos.trans r.le) w
    (limit.trans (Nat.mul_le_mul_right _ r.le))
  by_cases all : ∀ x, 2^b*(Cubic.orbit q x).card ≤ Fintype.card E
  · obtain ⟨g,cost,ne,small⟩ := descend c V miss ok r.price all
    exfalso
    apply r.ongoing
    intro v hv
    have positive : 0 < Fintype.card E := by have := r.big; omega
    have paid := small_support r.rich r.big (by unfold layerCost; positivity) cost ne small v hv
    exact paid.weaken ((longer_exit _ _ _).trans (Nat.pow_le_pow_right (by decide) funds))
  push_neg at all
  obtain ⟨x,long⟩ := all
  have := r.big
  exact ⟨x,(c.next_of_long fix e long).weaken le_rfl (longer_growth (by omega) u)⟩

theorem Phase.batch (r : Phase S t b z Z) (h : Cubic.Chain S b (2^u) A)
    (w : Wide (Fintype.card E) b A.card) (funds : u+680*bits (Fintype.card E)+z ≤ Z)
    (i : ℕ) (limit : i*bits (Fintype.card E) ≤ t*A.card) :
    ∃ X : Finset E, X.card=i ∧ (A ∪ X).card=A.card+i ∧
      Cubic.Chain S b (2^(u+12*bits (Fintype.card E))) (A ∪ X) := by
  induction i with
  | zero =>
    refine ⟨∅,rfl,by simp,?_⟩
    rw [union_empty]
    exact h.weaken le_rfl (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | succ i ih =>
    rw [Nat.succ_mul] at limit
    obtain ⟨X,c,d,v⟩ := ih (by omega)
    obtain ⟨x,e⟩ := r.next h w (X:=X) (by rw [c]; omega) funds
    refine ⟨insert x X,?_,?_,?_⟩
    · rw [card_insert_of_not_mem (fun hx => e.1 (mem_union.mpr (.inr hx))),c]
    · rw [union_insert,card_insert_of_not_mem e.1,d,Nat.add_assoc]
    rw [union_insert]
    exact v.step e

def rate (n t : ℕ) := 2*(bits n/t+1)

lemma rate_big (n : ℕ) (p : 1 ≤ t) : 2*bits n ≤ rate n t*t := by
  have a := Nat.lt_mul_div_succ (bits n) (by omega : 0<t)
  unfold rate
  rw [mul_assoc,mul_comm _ t]
  omega

lemma rate_small (le : t ≤ bits n) : rate n t*t ≤ 4*bits n := by
  unfold rate
  rw [mul_assoc,add_mul,one_mul]
  have := Nat.div_mul_le_self (bits n) t
  omega

lemma part_growth (p : 1 ≤ t) (large : 2*bits n ≤ m) :
    m ≤ (t*m/bits n)*rate n t := by
  let s := t*m/bits n
  have a : t*m < bits n*(s+1) := Nat.lt_mul_div_succ _ (bits_pos n)
  have e : m ≤ t*m := Nat.le_mul_of_pos_left _ p
  have d : t*m ≤ s*(2*bits n) := by rw [mul_add,mul_one] at a; nlinarith
  apply Nat.le_of_mul_le_mul_left _ p
  exact (d.trans (Nat.mul_le_mul_left _ (rate_big n p))).trans_eq (by unfold s; ring)

lemma Phase.advance (r : Phase S t b z Z) (h : Cubic.Chain S b (2^u) A)
    (w : Wide (Fintype.card E) b A.card) (funds : u+680*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Cubic.Chain S b (2^(u+12*bits (Fintype.card E))) B ∧
      A.card ≤ B.card ∧ A.card ≤ (B.card-A.card)*rate (Fintype.card E) t := by
  obtain ⟨X,_,e,c⟩ := r.batch h w funds _ (Nat.div_mul_le_self _ _)
  refine ⟨_,c,e.ge.trans' (Nat.le_add_right _ _),?_⟩
  rw [e,Nat.add_sub_cancel_left]
  exact part_growth r.pos (by have := w.1; omega)


lemma Phase.iterate (r : Phase S t b z Z)
    (h : Cubic.Chain S b (2^u) A) (large : Wide (Fintype.card E) b A.card)
    (i : ℕ) (cost : u+i*(12*bits (Fintype.card E))+680*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Cubic.Chain S b (2^(u+i*(12*bits (Fintype.card E)))) B ∧ A.card ≤ B.card ∧
      i*A.card ≤ (B.card-A.card)*rate (Fintype.card E) t := by
  induction i with
  | zero => exact ⟨A,by simpa using h,le_rfl,by simp⟩
  | succ i ih =>
    rw [Nat.succ_mul i] at cost
    obtain ⟨B,hB,ab,g⟩ := ih (by omega)
    obtain ⟨C,hC,bc,d⟩ := r.advance hB (large.mono ab) (by omega)
    refine ⟨C,?_,ab.trans bc,?_⟩
    · rw [Nat.succ_mul i,←Nat.add_assoc]; exact hC
    rw [Nat.succ_mul i]
    apply (Nat.add_le_add g (ab.trans d)).trans
    rw [←Nat.add_mul,show B.card-A.card+(C.card-B.card) = C.card-A.card by omega]

def twice (n t : ℕ) := rate n t*(12*bits n)

lemma Phase.double (r : Phase S t b z Z)
    (h : Cubic.Chain S b (2^u) A) (large : Wide (Fintype.card E) b A.card)
    (cost : u+twice (Fintype.card E) t+680*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Cubic.Chain S b (2^(u+twice (Fintype.card E) t)) B ∧ 2*A.card ≤ B.card := by
  obtain ⟨B,c,a,w⟩ := r.iterate h large (rate (Fintype.card E) t) cost
  rw [mul_comm (rate _ _)] at w
  have := Nat.le_of_mul_le_mul_right w (Nat.mul_pos (by decide) (Nat.succ_pos _))
  exact ⟨B,c,by omega⟩

lemma Phase.doublings (r : Phase S t b z Z)
    (h : Cubic.Chain S b (2^u) A) (large : Wide (Fintype.card E) b A.card)
    (i : ℕ) (cost : u+i*twice (Fintype.card E) t+680*bits (Fintype.card E)+z ≤ Z) :
    ∃ B, Cubic.Chain S b (2^(u+i*twice (Fintype.card E) t)) B ∧ 2^i*A.card ≤ B.card := by
  induction i with
  | zero => exact ⟨A,by simpa using h,by simp⟩
  | succ i ih =>
    rw [Nat.succ_mul i,←Nat.add_assoc] at cost
    obtain ⟨B,hB,ab⟩ := ih (by omega)
    have le := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)).trans ab
    obtain ⟨C,hC,bc⟩ := r.double hB (large.mono le) cost
    refine ⟨C,?_,?_⟩
    · rw [Nat.succ_mul i,←Nat.add_assoc]; exact hC
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ab).trans bc

def beginTime (n t b : ℕ) := b*(3000000*(rate n t*bits n))
def budget (n t b : ℕ) := beginTime n t (b+1)

lemma afford (n t b : ℕ) :
    beginTime n t b+256*twice n t+680*bits n ≤ budget n t b := by
  have h : bits n ≤ rate n t * bits n := Nat.le_mul_of_pos_left (bits n) (Nat.mul_pos (by decide) (Nat.succ_pos _) : 0<rate n t)
  unfold budget beginTime twice
  rw [Nat.succ_mul b,mul_left_comm (rate n t) 12]
  omega

theorem Phase.advance_threshold (r : Phase S t b z Z)
    (h : Cubic.Chain S b (2^(beginTime (Fintype.card E) t b)) A)
    (large : Wide (Fintype.card E) b A.card) (funds : budget (Fintype.card E) t b+z ≤ Z) :
    ∃ B, Cubic.Chain S (b+1) (2^(beginTime (Fintype.card E) t (b+1))) B ∧
      Wide (Fintype.card E) (b+1) B.card := by
  obtain ⟨B,c,more⟩ := r.doublings h large 256
    ((Nat.add_le_add_right (afford _ _ _) _).trans funds)
  have le := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 256)).trans more
  refine ⟨B,c.weaken (Nat.le_succ _) (Nat.pow_le_pow_right (by decide) ?_),
    large.1.trans le,?_⟩
  · exact (Nat.le_add_right _ _).trans (afford _ _ _)
  rw [Nat.mul_succ 256,add_comm,pow_add]
  exact (Nat.mul_le_mul_left _ large.2).trans more

lemma starting (p : 1 ≤ t) (n : ℕ) : startTime n 1 ≤ beginTime n t t := by
  have h := Nat.mul_le_mul_right (bits n) (rate_big n p)
  unfold startTime beginTime
  nlinarith only [h,Nat.zero_le (bits n^2)]

def Funded (n t Z : ℕ) :=
  ∀ b, t ≤ b → 2^b ≤ n → ∃ z, LocalBound n b (2^z) ∧ budget n t b+z ≤ Z

theorem finish (len : Descent.CoarseLength) (p : 1≤t)
    (big : 2^66 ≤ Fintype.card E) (ready : 2^(256*t) ≤ bits (Fintype.card E))
    (rich : Rich S) (price : Funded (Fintype.card E) t Z) : Cubic.Complete S Z := by
  by_contra ongoing
  have grow (b : ℕ) (pos : t ≤ b) :
      ∃ A, Cubic.Chain S b (2^(beginTime (Fintype.card E) t b)) A ∧
        Wide (Fintype.card E) b A.card := by
    induction b,pos using Nat.le_induction with
    | base =>
      obtain ⟨A,h,s⟩ := begin_list big rich
      refine ⟨A,h.weaken p (Nat.pow_le_pow_right (by decide) (starting p _)),?_⟩
      unfold floorSize minimum at s
      unfold Wide
      constructor <;> omega
    | succ b l ih =>
      obtain ⟨A,h,large⟩ := ih
      have le := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤256*b)).trans
        (large.2.trans (card_le_univ A))
      obtain ⟨z,u,f⟩ := price b l le
      have r : Phase S t b z Z := ⟨len,rich,by omega,p,l,u,ongoing⟩
      exact r.advance_threshold h large f
  obtain ⟨A,_,large⟩ := grow (bits (Fintype.card E)+t) (by omega)
  have le : bits (Fintype.card E) ≤ 256*(bits (Fintype.card E)+t) := by omega
  exact (not_le_of_gt (bits_up (Fintype.card E)))
    ((Nat.pow_le_pow_right (by decide) le).trans (large.2.trans (card_le_univ _)))

theorem from_local (len : Descent.CoarseLength) (p : 1≤t)
    (big : 2^66 ≤ n) (ready : 2^(256*t) ≤ bits n)
    (price : Funded n t Z) : worst n ≤ 2^Z := by
  apply worst_le
  intro X gen v
  have h : 2^66 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have c := finish len p h (by rwa [Fintype.card_fin]) (rich_on_points gen)
    (Z:=Z) (by rwa [Fintype.card_fin])
  obtain ⟨u,w,e⟩ := lift_one (S:=X) (alternatingGroup (Fin n)).subtype (c v v.property)
  exact (show u=v from Subtype.ext e) ▸ w

end
end DFA.DiameterProof.Packing
