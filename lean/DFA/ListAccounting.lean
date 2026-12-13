import DFA.TripleComponents
import DFA.LayerCreation
import DFA.OrbitRounds
import DFA.SmallSupport
import DFA.ExtendList

/-!
# Charging word length and using the estimate on transitive groups
-/

/-! From a factorial supply to extension of the list. The two powers
of the binary length in the extension bound correspond to the number
of conjugates and the number of bits needed for one image. -/
namespace DFA.DiameterProof
variable {n m d a b c H L w v f : ℕ}

def bits (n : ℕ) := Nat.log 2 n + 1
def seedSize (n : ℕ) := 1000000*(bits n)^2

lemma bits_pos (n : ℕ) : 1 ≤ bits n := Nat.succ_pos _
lemma bits_up (n : ℕ) : n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) n
lemma bits_mono (h : m ≤ n) : bits m ≤ bits n := Nat.succ_le_succ (Nat.log_mono_right h)

lemma seed_large (n : ℕ) : 1000000 ≤ seedSize n :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (bits_pos n))

lemma factorial_gain (big : 2000 ≤ m) (many : 9*m ≤ 10*d) :
    2^(m*Nat.log 2 m) ≤ d.factorial^16 := by
  let k := Nat.log 2 m
  let t := m/4
  have p : 2 ≤ k := (Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : m≠0)).mp (by omega)
  have r : 2^(k-1) ≤ d+1-t := by
    have e : 2^(k-1)*2 ≤ m := by
      rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      exact Nat.pow_log_le_self _ (by omega)
    unfold t
    omega
  have le : m*k ≤ ((k-1)*t)*16 := by
    have a : m ≤ 8*t := by unfold t; omega
    exact (Nat.mul_le_mul a (by omega : k ≤ 2*(k-1))).trans_eq (by ring)
  have u : t ≤ d := by unfold t; omega
  have l : d.descFactorial t ≤ d.factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (d-t))).trans_eq (Nat.factorial_mul_descFactorial u)
  apply (Nat.pow_le_pow_right (by decide) le).trans
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left r t).trans
    ((Nat.pow_sub_le_descFactorial d t).trans l)) _

lemma list_bill (big : 2000 ≤ m) (many : 9*m ≤ 10*d)
    (fact : d.factorial ≤ 2*f) (create : f ≤ w^5)
    (keep : w ≤ n^a*v) (split : v ≤ n^((b+1)*(300*bits n))) :
    m*Nat.log 2 m ≤ 16 + 80*bits n*(a+(b+1)*(300*bits n)) := by
  let z := a+(b+1)*(300*bits n)
  have q : w ≤ (2^bits n)^z := by
    apply le_trans _ (Nat.pow_le_pow_left (bits_up n).le z)
    unfold z
    rw [pow_add]
    exact keep.trans (Nat.mul_le_mul_left _ split)
  have bound := (factorial_gain big many).trans
    (Nat.pow_le_pow_left (fact.trans (Nat.mul_le_mul_left 2 (create.trans
    (Nat.pow_le_pow_left q 5)))) 16)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply bound.trans_eq
  rw [←pow_mul,←pow_mul,←pow_succ',←pow_mul]
  congr 1
  unfold z
  ring

lemma enough_gain (size : 1000000*L^2 ≤ m) (scale : 1000000*L ≤ H)
    (positive : 1 ≤ L) (slow : H*a < m*Nat.log 2 m)
    (bill : m*Nat.log 2 m ≤ 16+80*L*(a+(b+1)*(300*L))) :
    m*Nat.log 2 m ≤ H^2*b := by
  have pl : 1 ≤ L^2 := Nat.pow_pos positive
  have k : 1 ≤ Nat.log 2 m :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : m≠0)).mp (by omega)
  have h := Nat.le_mul_of_pos_right m k
  have s := (Nat.mul_le_mul_right a scale).trans slow.le
  have u := Nat.mul_le_mul_right b (Nat.pow_le_pow_left scale 2)
  linarith only [pl,size,h,s,bill,u]

end DFA.DiameterProof

/-! Bounds on the short-word radii, before converting to the bit clock. -/
namespace DFA.DiameterProof
variable {n r l d : ℕ}

lemma power_layer (big : 4 ≤ n) (p : 1 ≤ d) (l z : ℕ) :
    n^z*(layerCost n l + d*(3*layerCost n l)) ≤ n^(z+10)*l*d := by
  let L := layerCost n l
  have h : L ≤ d*L := Nat.le_mul_of_pos_left _ p
  have t : 4 ≤ n^2 := le_trans (by decide : 4≤4^2) (Nat.pow_le_pow_left big _)
  have e : L + d*(3*L) ≤ n^2*(L*d) := by
    apply le_trans _ (Nat.mul_le_mul_right _ t)
    linarith
  apply (Nat.mul_le_mul_left (n^z) e).trans_eq
  unfold L layerCost
  rw [pow_add n z 10,show n^10=n^2*n^8 from pow_add n 2 8]
  simp only [mul_assoc]

lemma split_price (big : 4 ≤ n) (le : r ≤ n) (l : ℕ) :
    splitLength r * (3*layerCost n l) ≤ n^55*l := by
  have p : 0 < n := by omega
  have a : splitLength r ≤ n^45 := by
    have k := Nat.pow_le_pow_left le 43
    have v : 1 ≤ n^43 := Nat.pow_pos p
    have t := Nat.mul_le_mul_right (n^43) (Nat.pow_le_pow_left big 2)
    unfold splitLength
    rw [show n^45=n^2*n^43 from pow_add n 2 43]
    omega
  have b : 3 ≤ n^2 := le_trans (by decide : 3≤4^2) (Nat.pow_le_pow_left big _)
  apply (Nat.mul_le_mul a (Nat.mul_le_mul_right _ b)).trans_eq
  unfold layerCost
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]

lemma creation_price (big : 4 ≤ n) (le : r ≤ n) (p : 1 ≤ r) (l : ℕ) :
    2*creationCost n r l ≤ n^(12*bits n+41)*l := by
  let L := layerCost n l
  let q := centralLength r
  have q1 : 1 ≤ q := Nat.pow_pos p
  have up : q ≤ n^(12*bits n+31) :=
    (Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (by omega) (by
      have := bits_mono le
      unfold bits at *
      omega))
  have t : 10 ≤ n^2 := le_trans (by decide : 10≤4^2) (Nat.pow_le_pow_left big _)
  calc
    _ = 2*(2*L + q*(3*L)) := rfl
    _ ≤ 10*(q*L) := by linarith [Nat.le_mul_of_pos_left L q1]
    _ ≤ n^2*(n^(12*bits n+31)*L) := Nat.mul_le_mul t (Nat.mul_le_mul_right _ up)
    _ = _ := by
      unfold L layerCost
      rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
      congr 2
      omega

end DFA.DiameterProof

/-! Three costs which must fit into the bit clock. -/
namespace DFA.DiameterProof
variable {n H t r z B : ℕ}

structure Clock (n H B : ℕ) : Prop where
  big : 2^66 ≤ n
  scale : 1000000*bits n ≤ H
  enough : B + 2*H^2 + H ≤ H^3

lemma clock_ready (big : 2^66 ≤ n) (c : ℕ) :
    Clock n ((1000000+c)*rank n) (c*(bits n)^3) := by
  have a := bits_pos n
  have p : 2 ≤ n := by omega
  have ub : bits n ≤ rank n := by
    apply (Nat.pow_le_iff_le_log (by decide) (Nat.pow_pos (by omega : 0<n) : 0<n^16).ne').mp
    unfold bits
    rw [pow_succ]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) p).trans
      ((pow_two n).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  let H := (1000000+c)*rank n
  have sc : 1000000*bits n ≤ H := Nat.mul_le_mul (Nat.le_add_right _ _) ub
  refine ⟨big,sc,?_⟩
  have pr : 4+c*bits n ≤ H := by
    have g := Nat.mul_le_mul_left c ub
    unfold H
    rw [add_mul]
    omega
  have r := Nat.mul_le_mul_right (H^2) pr
  have s := Nat.mul_le_mul_left (c*bits n) (Nat.pow_le_pow_left
    (by omega : bits n ≤ H) 2)
  have pos : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  change c*bits n^3+2*H^2+H ≤ H^3
  linarith only [r,s,pos,Nat.zero_le H]

lemma Clock.large (c : Clock n H B) : 2000000 ≤ n := by have := c.big; omega

lemma Clock.paid (c : Clock n H B) (k : z ≤ 663) : n^z ≤ 2^H := by
  have p := bits_pos n
  have m := c.scale
  apply (Nat.pow_le_pow_left (bits_up n).le z).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ k).trans (by omega))

lemma Clock.split (c : Clock n H B) (le : r ≤ n) (t : ℕ) :
    splitLength r * (3*layerCost n (2^t)) ≤ 2^(t+H) := by
  rw [add_comm,pow_add]
  exact (split_price (by have := c.large; omega) le _).trans
    (Nat.mul_le_mul_right _ (c.paid (by decide)))

lemma Clock.create (c : Clock n H B) (le : r ≤ n) (p : 1 ≤ r) (t : ℕ) :
    2*creationCost n r (2^t) ≤ 2^(t+H^2) := by
  have s := c.scale
  have a := bits_pos n
  rw [add_comm,pow_add]
  apply (creation_price (by have := c.large; omega) le p _).trans
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (bits_up n).le _).trans
  rw [←pow_mul,pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega))

set_option exponentiation.threshold 700 in
lemma Clock.finish (c : Clock n H B) (t : ℕ) {w : ℕ} (pos : 1 ≤ w) :
    n^653 * (layerCost n (2^t) + 2^B*w*(3*layerCost n (2^t))) ≤
      2^(t+B+H)*w := by
  apply (power_layer (by have := c.large; omega)
    (Nat.mul_pos (Nat.two_pow_pos _) pos) _ _).trans
  have e := Nat.mul_le_mul_right (2^B*w)
    (Nat.mul_le_mul_right (2^t) (c.paid (by decide : 653+10≤663)))
  exact e.trans_eq (by rw [pow_add (2:ℕ) (t+B),pow_add]; ring)

end DFA.DiameterProof

/-! Form of the transitive-group estimate needed for descent. Each
alternating degree charged here is strictly smaller than the ambient n. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling

structure Smaller (n : ℕ) (L : List ℕ) : Prop where
  down : ∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*n
  fit : L.prod ≤ n
  positive : 1 ≤ (L.map worst).prod

def TransitiveCase (n B : ℕ) : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (P : Set (Perm F)),
    Fintype.card F ≤ n → Connects P →
    (20*Fintype.card F ≤ 19*n ∨ ¬Rich P) →
    ∃ L, Smaller n L ∧ Within P (2^B * (L.map worst).prod)

def Solved {E : Type} [Fintype E] [DecidableEq E] (S : Set (Perm E)) (t : ℕ) : Prop :=
  ∃ L, Smaller (Fintype.card E) L ∧
    ∀ v∈alternatingGroup E, Sampling.Cost S (2^t*(L.map worst).prod) v

variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {H B t u : ℕ} {A Γ : Finset E} {D : Finset (↥A)}

lemma Solved.weaken (a : Solved S t) (le : t ≤ u) : Solved S u := by
  obtain ⟨L,d,h⟩ := a
  exact ⟨L,d,fun v e => (h v e).weaken
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))⟩

set_option exponentiation.threshold 700 in
lemma terminal (c : Clock (Fintype.card E) H B) (rich : Rich S) {L : List ℕ}
    (h : Smaller (Fintype.card E) L)
    (w : Witness S (layerCost (Fintype.card E) (2^t) +
      2^B*(L.map worst).prod*(3*layerCost (Fintype.card E) (2^t)))) :
    Solved S (t+B+H) := by
  obtain ⟨g,cg,ne,m⟩ := w
  have pos : 0 < layerCost (Fintype.card E) (2^t) := by
    have e : 0 < Fintype.card E := by have := c.large; omega
    unfold layerCost; positivity
  have all := small_support rich c.large (by omega) cg ne m
  exact ⟨L,h,fun v hv => (all v hv).weaken (c.finish t h.positive)⟩

lemma Layer.inspect (c : Clock (Fintype.card E) H B) (rich : Rich S)
    (trans : TransitiveCase (Fintype.card E) B) (h : Layer S (2^t) A D R)
    (o : OrbitData A R Γ) (large : seedSize (Fintype.card E) ≤ A.card) :
    Solved S (t+B+H) ∨
      (19*Fintype.card E < 20*Γ.card ∧ Rich o.alphabet ∧
        ¬Witness S (2*layerCost (Fintype.card E) (2^t))) := by
  have bn := c.large
  by_cases hit : Witness S (2*layerCost (Fintype.card E) (2^t))
  · left
    apply terminal c rich (L:=[]) ⟨by simp,by simp; omega,le_rfl⟩
    apply hit.weaken
    let l := layerCost (Fintype.card E) (2^t)
    have a := Nat.le_mul_of_pos_left (3*l) (Nat.two_pow_pos B)
    simp only [List.map_nil,List.prod_nil,mul_one]
    change 2*l ≤ l+2^B*(3*l)
    omega
  by_cases good : 19*Fintype.card E < 20*Γ.card ∧ Rich o.alphabet
  · exact .inr ⟨good.1,good.2,hit⟩
  left
  have condition : 20*Fintype.card (↥Γ) ≤ 19*Fintype.card E ∨ ¬Rich o.alphabet := by
    rw [Fintype.card_coe]
    by_cases ok : Rich o.alphabet
    · left; exact not_lt.mp (fun k => good ⟨k,ok⟩)
    exact .inr ok
  obtain ⟨L,p,w⟩ := trans _ o.alphabet (by rw [Fintype.card_coe]; exact card_le_univ _)
    o.connects condition
  have size : 160*(Nat.log 2 (Fintype.card E)+1)^2 ≤ A.card := by
    unfold seedSize bits at large; omega
  exact terminal c rich p (h.descend o size w)

end
end DFA.DiameterProof
