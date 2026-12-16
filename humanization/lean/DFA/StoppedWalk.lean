import DFA.Word
import DFA.Averages
import Mathlib.Data.Fintype.BigOperators

/-!
# Green functions and a short walk inside a component
-/

/-!
Finite geometric stopping. Retain the mass of paths stopping strictly before
the cutoff. Its one-sided recursion is enough for the maximum principle.
-/
namespace DFA
noncomputable section
open Finset
open Classical

structure Clock where
  p : ℚ
  pos : 0 < p
  small : p ≤ 1/2

namespace Clock

lemma lo (c : Clock) : 0 ≤ 1-c.p := by linarith [c.small]
lemma hi (c : Clock) : c.p ≤ 1 := by linarith [c.small]

def stop (c : Clock) (L : Law Word) : ℕ → Law Word
  | 0 => .point []
  | n+1 => .mix c.p c.pos.le c.hi (.point [])
      (L.bind fun a => (c.stop L n).map (fun v => a ++ v))

variable {E : Type} (c : Clock) (t : Table E) (L : Law Word)

def mass (c : Clock) (t : Table E) (L : Law Word) : ℕ → E → E → ℚ
  | 0,_,_ => 0
  | n+1,x,y => c.p*bit (x=y)+(1-c.p)*L.avg (fun a => mass c t L n (run t x a) y)

lemma stop_ok {A : Finset Word} (ne : A.Nonempty) {l : ℕ} (short : Short A l)
    {v : Word} {n : ℕ} (ok : (c.stop (Law.uniform A ne) n).ok v) :
    Built (acts A) v ∧ v.length ≤ n*l := by
  induction n generalizing v with
  | zero =>
    change v=[] at ok
    subst v
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    rcases ok with h|⟨a,ha,w,hw,rfl⟩
    · change v=[] at h
      subst v
      exact ⟨.nil,by simp⟩
    · obtain ⟨bw,sw⟩ := ih hw
      have sa := short a ha
      refine ⟨.cat (.letter ha) bw,?_⟩
      rw [List.length_append,Nat.succ_mul]
      omega

lemma nonneg (n : ℕ) (x y : E) : 0 ≤ c.mass t L n x y := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mass]
    exact add_nonneg (mul_nonneg c.pos.le (bit_nonneg _))
      (mul_nonneg c.lo (L.lower fun _ _ => ih _))

lemma grow (n : ℕ) (x y : E) : c.mass t L n x y ≤ c.mass t L (n+1) x y := by
  induction n generalizing x with
  | zero => exact c.nonneg t L 1 x y
  | succ n ih =>
    rw [mass, mass]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.mono fun _ _ => ih _) c.lo)

lemma gap (n : ℕ) (x y : E) :
    let a := (c.stop L n).avg (fun v => bit (run t x v=y)) - c.mass t L n x y
    0 ≤ a ∧ a ≤ (1-c.p)^n := by
  induction n generalizing x with
  | zero =>
    change 0 ≤ bit (x=y) - 0 ∧ bit (x=y) - 0 ≤ (1-c.p)^0
    simpa only [pow_zero,sub_zero] using And.intro (bit_nonneg (x=y)) (bit_le (x=y))
  | succ n ih =>
    let f := fun a => (c.stop L n).avg (fun v => bit (run t (run t x a) v=y))
    let g := fun a => c.mass t L n (run t x a) y
    have calcGap :
        (c.stop L (n+1)).avg (fun v => bit (run t x v=y)) - c.mass t L (n+1) x y =
          (1-c.p) * L.avg (fun a => f a-g a) := by
      rw [mass,L.sub]
      change (c.p * bit (x=y) + (1-c.p)* L.avg (fun a =>
          (c.stop L n).avg (fun v => bit (run t x (a++v)=y)))) -
        (c.p*bit (x=y)+(1-c.p)*L.avg g) = _
      simp only [run_append,f]
      ring
    dsimp only
    rw [calcGap,pow_succ']
    exact ⟨mul_nonneg c.lo (L.lower fun a _ => (ih (run t x a)).1),
      mul_le_mul_of_nonneg_left (L.upper fun a _ => (ih (run t x a)).2) c.lo⟩

lemma le_one (n : ℕ) (x y : E) : c.mass t L n x y ≤ 1 := by
  have h := (c.gap t L n x y).1
  have h' := (c.stop L n).upper (f := fun v => bit (run t x v=y))
    (c := 1) (fun _ _ => bit_le _)
  linarith

variable [Fintype E]

/-- Maximum principle for a nonnegative geometrically discounted function
    with a single exceptional vertex. -/
lemma max_at (f : E → ℚ) (y : E)
    (h : ∀ x, x ≠ y →
       f x ≤ c.p * f y + (1-c.p) * L.avg (fun a => f (run t x a))) (x : E) :
    f x ≤ f y := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ f ⟨x,mem_univ x⟩
  apply (hz x (mem_univ x)).trans
  by_cases eq : z=y
  · exact le_of_eq (congrArg f eq)
  have hm : L.avg (fun a => f (run t z a)) ≤ f z :=
    L.upper fun a _ => hz _ (mem_univ _)
  have step := (h z eq).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm c.lo))
  by_contra! high
  nlinarith [mul_lt_mul_of_pos_left high c.pos]

lemma column (n : ℕ) (x y : E) : c.mass t L n x y ≤ c.mass t L n y y := by
  apply c.max_at t L (fun z => c.mass t L n z y) y _ x
  intro z hz
  have step := c.grow t L n z y
  rw [mass,bit_false hz,mul_zero,zero_add] at step
  exact step.trans (le_add_of_nonneg_left (mul_nonneg c.pos.le (c.nonneg t L n y y)))

lemma two_columns (n : ℕ) (x y z : E) {r : ℚ} (hr : 0 ≤ r)
    (eq : c.mass t L n y x + r*c.mass t L n y y = 1) :
    c.mass t L n z x + r*c.mass t L n z y ≤ 1 := by
  let f := fun a => c.mass t L n a x + r*c.mass t L n a y
  have atY : f y = 1 := eq
  rw [← atY]
  apply c.max_at t L f y _ z
  intro a ha
  have h₁ := c.grow t L n a x
  have h₂ := c.grow t L n a y
  rw [mass] at h₁
  rw [mass,bit_false ha,mul_zero,zero_add] at h₂
  rw [atY]
  dsimp only [f]
  rw [L.add,L.scale]
  have h₃ := mul_le_mul_of_nonneg_left (bit_le (a=x)) c.pos.le
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr]

variable {A : Finset Word}

lemma loss_one (ne : A.Nonempty) (n : ℕ) (x z y : E) (e : One (Graph t A) x z) :
    let G := c.mass t (Law.uniform A ne) n
    G y y - G z y ≤ (2*(A.card:ℚ)) * (G y y - G x y + c.p) := by
  let U := Law.uniform A ne
  let G := c.mass t U n
  have m : (1:ℚ) ≤ A.card := by exact_mod_cast ne.card_pos
  have pos := c.pos
  have diff : 0 ≤ G y y - G x y := sub_nonneg.mpr (c.column t U n x y)
  change G y y - G z y ≤ (2*(A.card:ℚ)) * (G y y - G x y + c.p)
  rcases e with rfl|⟨a,ha,rfl⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr m) diff,
      mul_nonneg (show (0:ℚ) ≤ A.card by positivity) pos.le]
  let D := fun w => G y y - G (run t x w) y
  have nn (w : Word) : 0 ≤ D w := sub_nonneg.mpr (c.column t U n _ y)
  have hsum : D a ≤ A.card * U.avg D :=
    Law.summand_le ne (f := D) (fun w _ => nn w) ha
  have step := c.grow t U n x y
  rw [mass] at step
  have ed : U.avg D = G y y - U.avg (fun w => G (run t x w) y) := by
    unfold D
    rw [U.sub,U.fixed]
  have bound : (1-c.p)*U.avg D ≤ G y y - G x y + c.p := by
    rw [ed]
    change G x y ≤ c.p*bit (x=y)+(1-c.p)*U.avg (fun w => G (run t x w) y) at step
    have nonneg : 0 ≤ G y y := c.nonneg t U n _ _
    nlinarith [mul_le_mul_of_nonneg_left (bit_le (x=y)) pos.le]
  have half : (1/2:ℚ)*D a ≤ A.card*(G y y - G x y + c.p) := by
    calc
      _ ≤ (1-c.p)*D a := mul_le_mul_of_nonneg_right (by linarith [c.small]) (nn a)
      _ ≤ (1-c.p)*(A.card * U.avg D) := mul_le_mul_of_nonneg_left hsum c.lo
      _ = A.card*((1-c.p)*U.avg D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)
  change D a ≤ _
  rw [mul_assoc]
  calc
    D a = 2*((1/2)*D a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left half (by norm_num)

lemma loss_three (ne : A.Nonempty) (n : ℕ) (y z : E) (e : Three (Graph t A) y z) :
    let G := c.mass t (Law.uniform A ne) n
    G y y - G z y ≤ (4*(A.card:ℚ))^3 * c.p := by
  obtain ⟨w,⟨v,e₁,e₂⟩,e₃⟩ := e
  let G := c.mass t (Law.uniform A ne) n
  let m := (A.card:ℚ)
  have mpos : 1 ≤ m := by unfold m; exact_mod_cast ne.card_pos
  have pos := c.pos
  have h₁ : G y y - G v y ≤ 4*m*c.p := by
    have h := c.loss_one t ne n _ _ y e₁
    change G y y - G v y ≤ 2*m*(G y y - G y y + c.p) at h
    nlinarith
  have p₁ : c.p ≤ 4*m*c.p := by nlinarith
  have h₂ : G y y - G w y ≤ (4*m)^2*c.p := by
    have h := c.loss_one t ne n _ _ y e₂
    change G y y - G w y ≤ 2*m*(G y y - G v y + c.p) at h
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ p₁) (show 0 ≤ 2*m by linarith)]
  have p₂ : c.p ≤ (4*m)^2*c.p := by
    nlinarith [mul_le_mul_of_nonneg_left p₁ (show 0 ≤ 4*m by linarith)]
  have h := c.loss_one t ne n _ _ y e₃
  change G y y - G z y ≤ 2*m*(G y y - G w y + c.p) at h
  change G y y - G z y ≤ (4*m)^3*c.p
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₂ p₂) (show 0 ≤ 2*m by linarith)]

end Clock
end
end DFA

/-! A uniform estimate on the number of requirements in a choice. -/
namespace DFA
open Finset
open Classical

def Fits (I : Type) [Fintype I] (q : ℕ) : Prop := Fintype.card I ≤ 2^q

namespace Fits
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E] {p q k : ℕ}

lemma prod (hi : Fits I p) (hj : Fits J q) : Fits (I × J) (p+q) := by
  unfold Fits at *
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul hi hj

lemma all (hi : Fits I p) : (univ : Finset I).card ≤ 2^p := by
  rw [Finset.card_univ]
  exact hi

lemma state (he : Fintype.card E ≤ k) : Fits E k := he.trans (Nat.lt_two_pow_self (n:=k)).le

lemma set (he : Fintype.card E ≤ k) : Fits (Finset E) k := by
  unfold Fits
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by omega) he

lemma flag : Fits Bool 1 := by simp [Fits]

lemma choices [DecidableEq I] (hi : Fintype.card I ≤ p) (hj : Fits J q) :
    Fits (I → J) (q*p) := by
  unfold Fits at *
  rw [Fintype.card_fun,pow_mul]
  exact (Nat.pow_le_pow_left hj _).trans (Nat.pow_le_pow_right (by positivity) hi)

lemma maps [DecidableEq E] (he : Fintype.card E ≤ k) : Fits (E → E) (k*k) :=
  choices he (state he)

lemma tables [DecidableEq E] (he : Fintype.card E ≤ k) : Fits (Table E) (k*k*2) :=
  choices (le_of_eq Fintype.card_bool) (maps he)

end Fits

lemma sample_decay {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (1-(1:ℚ)/m)^(m*d) ≤ 1/d := by
  have mp : (0:ℚ) < m := by exact_mod_cast hm
  have dp : (0:ℚ) < d := by exact_mod_cast hd
  have hn := inverse_le_one hm
  have h := geometric_decay (by positivity : 0 ≤ (1:ℚ)/m) hn (m*d)
  rw [Nat.cast_mul,mul_comm (m:ℚ),mul_assoc,mul_one_div_cancel mp.ne',mul_one] at h
  apply (le_div_iff₀ dp).mpr
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0:ℚ) ≤ 1))
    (pow_nonneg (sub_nonneg.mpr hn) _)) h

lemma upper_card {E : Type} [Fintype E] {k : ℕ} (he : Fintype.card E ≤ k) (s : Finset E) :
    s.card ≤ k := (Finset.card_le_univ s).trans he

end DFA

/-!
The heavy diagonal test. Both estimates are for the same law on words.
The auxiliary function used for the comparison has just one exceptional
point, so no hitting-time or stationary distribution theorem is needed.
-/
namespace DFA
noncomputable section
open Finset
open Classical

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_true hp,bit_true (h hp)]
  · rw [bit_false hp]
    exact bit_nonneg _

lemma bit_union {I : Type} [Fintype I] (P : Prop) (Q : I → Prop)
    (h : P → ∃ i, Q i) : bit P ≤ ∑ i, bit (Q i) := by
  by_cases hp : P
  · obtain ⟨i,hi⟩ := h hp
    have hl := Finset.single_le_sum (f := fun i => bit (Q i))
      (fun i _ => bit_nonneg _) (mem_univ i)
    rwa [bit_true hp,← bit_true hi]
  · rw [bit_false hp]
    exact Finset.sum_nonneg fun i _ => bit_nonneg _

lemma union_estimate {X I : Type} [Fintype I] (L : Law X) (P : X → Prop)
    (Q : I → X → Prop) (h : ∀ a, ¬P a → ∃ i, Q i a)
    {e : ℚ} (hq : ∀ i, L.avg (fun a => bit (Q i a)) ≤ e) :
    1 - (Fintype.card I:ℚ)*e ≤ L.avg (fun a => bit (P a)) := by
  have bound : L.avg (fun a => bit (¬P a)) ≤ Fintype.card I * e := by
    calc
      _ ≤ L.avg (fun a => ∑ i, bit (Q i a)) :=
        L.mono fun a _ => bit_union _ _ (h a)
      _ = ∑ i, L.avg (fun a => bit (Q i a)) :=
        L.sum _ (fun i a => bit (Q i a))
      _ ≤ ∑ _i : I, e := Finset.sum_le_sum fun i _ => hq i
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [L.missing] at bound
  linarith

namespace Clock
variable {E : Type} [Fintype E] {A : Finset Word} (c : Clock)
    (t : Table E) (ne : A.Nonempty) (n : ℕ) (δ : ℚ)

def Heavy (c : Clock) (t : Table E) {A : Finset Word} (ne : A.Nonempty)
    (n : ℕ) (δ : ℚ) (x : E) : Prop :=
  δ ≤ c.mass t (Law.uniform A ne) n x x

lemma enters (cutoff : (1-c.p)^n ≤ δ) :
    1 - (Fintype.card E:ℚ)*Fintype.card E*(2*δ) ≤
      (c.stop (Law.uniform A ne) n).avg (fun w =>
        bit (∀ x, c.Heavy t ne n δ (run t x w))) := by
  let H := c.Heavy t ne n δ
  let L := Law.uniform A ne
  let law := c.stop L n
  let Q := fun (i : E × E) (w : Word) => run t i.1 w = i.2 ∧ ¬H i.2
  have fail (w : Word) (h : ¬∀ x, H (run t x w)) : ∃ i, Q i w := by
    obtain ⟨x,hx⟩ := not_forall.mp h
    exact ⟨(x,run t x w),rfl,hx⟩
  have small (i : E × E) : law.avg (fun w => bit (Q i w)) ≤ 2*δ := by
    obtain ⟨x,y⟩ := i
    by_cases hy : H y
    · have pp : 0 ≤ δ := (pow_nonneg c.lo _).trans cutoff
      apply law.upper
      intro w _
      rw [bit_false (show ¬ Q (x,y) w from fun z => z.2 hy)]
      linarith
    · have hd : c.mass t L n y y ≤ δ := le_of_not_ge hy
      have hg : law.avg (fun w => bit (run t x w = y)) - c.mass t L n x y ≤ δ :=
        (c.gap t L n x y).2.trans cutoff
      have hc := (c.column t L n x y).trans hd
      apply le_trans (b := law.avg (fun w => bit (run t x w = y)))
      · exact law.mono fun _ _ => bit_mono fun h => h.1
      · linarith
  have claim := union_estimate law (fun w => ∀ x, H (run t x w)) Q fail small
  rw [Fintype.card_prod, Nat.cast_mul] at claim
  exact claim

lemma local_lower (pos : 0 < δ) (small : δ ≤ 1)
    (loss : (4*(A.card:ℚ))^3 * c.p ≤ δ^2/8)
    (x y z : E) (hx : c.Heavy t ne n δ x) (hy : c.Heavy t ne n δ y)
    (e : Three (Graph t A) x z) (f : Three (Graph t A) y z) :
    δ/2 ≤ (c.stop (Law.uniform A ne) n).avg (fun w => bit (run t x w = y)) := by
  let L := Law.uniform A ne
  let G := c.mass t L n
  change δ ≤ G x x at hx
  change δ ≤ G y y at hy
  have hyz : G y y - G z y ≤ δ^2/8 := (c.loss_three t ne n _ _ f).trans loss
  have hxz : G x x - G z x ≤ δ^2/8 := (c.loss_three t ne n _ _ e).trans loss
  let r := (1 - G x y) / G x x
  have gpos : 0 < G x x := pos.trans_le hx
  have nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr (c.le_one t L n x y)) gpos.le
  have eq : G x y + r*G x x = 1 := by
    rw [show r*G x x = 1 - G x y from div_mul_cancel₀ _ gpos.ne']
    ring
  have key : G z y + r*G z x ≤ 1 := c.two_columns t L n y x z nn eq
  have a : r*δ ≤ 1 := by
    have h : 0 ≤ G x y := c.nonneg t L n _ _
    linarith [mul_le_mul_of_nonneg_left hx nn]
  have b : r*(G x x - G z x) ≤ δ/8 := by
    apply le_trans (mul_le_mul_of_nonneg_left hxz nn)
    linarith [mul_le_mul_of_nonneg_right a pos.le]
  have gap : 0 ≤ (c.stop L n).avg (fun w => bit (run t x w = y)) - G x y :=
    (c.gap t L n x y).1
  change δ/2 ≤ (c.stop L n).avg (fun w => bit (run t x w = y))
  linarith [mul_le_mul_of_nonneg_left small pos.le]

end Clock
end
end DFA

/-! All binary tables use the same finite list. Its size does not depend
    on the number of letters in the current alphabet. -/
namespace DFA
noncomputable section
open Finset
open Classical

def diagonal (k : ℕ) := 8*k*k
def denom (k m : ℕ) := 8 * diagonal k * diagonal k * (4*m)^3
def depth (k m : ℕ) := denom k m * diagonal k
def listSize (k : ℕ) := (2*diagonal k) * (k*k*2+(k+(k+1))+1)

variable {k m : ℕ}

lemma diagonal_pos (hk : 0 < k) : 0 < diagonal k := by unfold diagonal; positivity

lemma clock_params (hk : 0 < k) (hm : 0 < m) :
    ∃ c : Clock, (1 - c.p)^(depth k m) ≤ 1/diagonal k ∧
      (4*(m:ℚ))^3*c.p ≤ ((1:ℚ)/diagonal k)^2/8 := by
  have hd := diagonal_pos hk
  have hs : 2 ≤ denom k m := by
    unfold denom
    have h : 0 < diagonal k * diagonal k * (4*m)^3 := by positivity
    rw [mul_assoc 8, mul_assoc 8]
    omega
  have hs' : (2:ℚ) ≤ denom k m := by exact_mod_cast hs
  have ps : 0 < denom k m := by omega
  let c : Clock := ⟨1/denom k m,by positivity,one_div_le_one_div_of_le (by norm_num) hs'⟩
  refine ⟨c, sample_decay ps hd, ?_⟩
  change (4*(m:ℚ))^3 * (1/(denom k m:ℚ)) ≤ _
  unfold denom
  push_cast
  apply le_of_eq
  have h₁ : (0:ℚ) < diagonal k := by exact_mod_cast hd
  have h₂ : (0:ℚ) < m := by exact_mod_cast hm
  field_simp
  ring

lemma entry_floor {r : ℕ} (hk : 0 < k) (hr : r ≤ k) :
    (1:ℚ)/(2*diagonal k:ℕ) ≤ 1 - (r:ℚ)*r*(2*(1/diagonal k)) := by
  have hd := diagonal_pos hk
  have hd' : (0:ℚ) < diagonal k := by exact_mod_cast hd
  have hq : (r:ℚ)*r ≤ (k:ℚ)*k := by exact_mod_cast Nat.mul_le_mul hr hr
  have h := mul_le_mul_of_nonneg_right hq
    (by positivity : 0 ≤ (2:ℚ)*(1/diagonal k))
  have e : (k:ℚ)*k*(2*(1/diagonal k)) = 1/4 := by
    unfold diagonal
    push_cast
    field_simp
    ring
  have b : (1:ℚ)/(2*diagonal k:ℕ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ 2*diagonal k by omega))
  linarith

variable {E : Type} [Fintype E] [Nonempty E] {A : Finset Word} {l : ℕ}

theorem local_lists (hk : 0 < k) (he : Fintype.card E ≤ k)
    (ne : A.Nonempty) (hm : A.card ≤ m) (sh : Short A l) :
    ∃ V : List Word, V.length = listSize k ∧
      (∀ v ∈ V, Built (acts A) v ∧ v.length ≤ depth k m * l) ∧
      ∀ t : Table E, ∃ H, LocalList t (acts A) V H := by
  obtain ⟨c,tail,loss⟩ := clock_params hk (ne.card_pos.trans_le hm)
  let n := depth k m
  let δ := (1:ℚ)/diagonal k
  let law := c.stop (Law.uniform A ne) n
  let H := fun t : Table E => c.Heavy t ne n δ
  let req := fun (t : Table E) x y => H t x ∧ H t y ∧ ∃ z,
    Three (Graph t A) x z ∧ Three (Graph t A) y z
  let test := fun (i : Table E × E × E × Bool) v =>
    if i.2.2.2 then ∀ a, H i.1 (run i.1 a v)
    else req i.1 i.2.1 i.2.2.1 → run i.1 i.2.1 v = i.2.2.1
  have hd := diagonal_pos hk
  have prob (i : Table E × E × E × Bool) (_hi : i ∈ (univ : Finset _)) :
      (1:ℚ)/(2*diagonal k:ℕ) ≤ law.avg (fun v => bit (test i v)) := by
    obtain ⟨t,x,y,b⟩ := i
    cases b
    · by_cases h : req t x y
      · obtain ⟨hx,hy,z,e,f⟩ := h
        have le : (4*(A.card:ℚ))^3*c.p ≤ δ^2/8 := by
          apply le_trans _ loss
          apply mul_le_mul_of_nonneg_right _ c.pos.le
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by norm_num)) _
        have a := c.local_lower t ne n δ (by unfold δ; positivity) (inverse_le_one hd)
          le x y z hx hy e f
        have d : (1:ℚ)/(2*diagonal k:ℕ) = δ/2 := by
          unfold δ
          push_cast
          field_simp
          ring
        rw [d]
        exact a.trans (law.mono fun v _ => bit_mono fun hv _ => hv)
      · have p : 0 < 2*diagonal k := by positivity
        apply law.lower
        intro v _
        have hit : test (t,x,y,false) v := fun hr => (h hr).elim
        rw [bit_true hit]
        exact inverse_le_one p
    · exact (entry_floor hk he).trans (c.enters t ne n δ tail)
  have fit := (Fits.tables he).prod ((Fits.state he).prod ((Fits.state he).prod Fits.flag))
  obtain ⟨V,len,ok,hit⟩ := covers_static law _ test
    (show 0 < 2*diagonal k by positivity) fit.all prob
  refine ⟨V,len,fun v hv => c.stop_ok ne sh (ok v hv),?_⟩
  intro t
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨w,hw,ew⟩ := hit (t,a,a,true) (mem_univ _)
  refine ⟨H t,⟨w,hw,ew⟩,?_⟩
  intro x y z hx hy e f
  obtain ⟨v,hv,tv⟩ := hit (t,x,y,false) (mem_univ _)
  change req t x y → run t x v = y at tv
  exact ⟨v,hv,tv ⟨hx,hy,z,e,f⟩⟩

end
end DFA
