import DFA.OrbitLaw
import DFA.HighVisit

/-!
# Pricing the interval and the positive law

The only order used in the number of rounds is the order of
the matrix group. The simultaneous power can be much larger.
The exponent bound on changes must hold simultaneously as well.
-/
namespace DFA.Revision.Orbit
noncomputable section
open Classical Function Sampling Series Bounds Subdirect
variable {C K T : Type} [Group C] [Group K] [Group T] [Fintype K]
    {a : C →* K} {p : K →* T} {r D E z b c k w j e : ℕ}

structure Changes (a : C →* K) (D E : ℕ) : Prop where
  size : ∀ u∈letters a, ∀ y : K, Fintype.card (conjugates ⁅u,y⁆)≤D
  pos : 0<E
  exp : ∀ u∈letters a, ∀ y : K, ⁅u,y⁆^E=1

omit [Fintype K] in
lemma in_letters {s : ℕ} {v : system a}
    (hv : v∈chunk (panel (slice a)) s (r+1)) (x : K) : axis a x v∈letters a := by
  obtain ⟨i,_,hi⟩ := hv
  obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp hi
  exact ⟨_,u,axis_slice a _ u x⟩

lemma Changes.local_size (ch : Changes a D E) (cap : Fintype.card (system a)≤2^r) (s : ℕ) :
    Small (chunk (panel (slice a)) s (r+1)) (axis a) D := by
  refine ⟨faithful a,(stream a).generates s r cap,fun x v hv y => ?_⟩
  rw [map_commutatorElement]
  exact ch.size _ (in_letters hv x) _

lemma Changes.local_order (ch : Changes a D E) (s : ℕ)
    (v : system a) (hv : v∈chunk (panel (slice a)) s (r+1)) (y : system a) :
    orderOf ⁅v,y⁆ ≤ E := by
  apply Nat.le_of_dvd ch.pos
  apply orderOf_dvd_of_pow_eq_one
  apply faithful
  intro x
  rw [map_pow,map_commutatorElement]
  exact ch.exp _ (in_letters hv x) _

def signedLength (b z : ℕ) := 2^(totalRate b 2*(z+1)*gain z^2)

theorem expand (length : Descent.CoarseLength) (out : Assembly.OuterBound)
    (sol : SolubleParts K ((z+1)^2)) (ch : Changes a D E)
    (cap : Fintype.card (system a)≤2^r)
    (wide : Diameter (commutatorSet (system a)) (r+1))
    (size : Fintype.card K≤2^((z+1)^2))
    (u : Upper z b r) (v : Upper z b D) (h : Upper z b E)
    (onto : Surjective p) :
    Expand (letters (p.comp a)) (duration r (signedLength b z)) := by
  apply fill a p onto cap
  intro s
  have d := Series.diameter length out sol (ch.local_size cap s) (ch.local_order s)
    cap wide size
  exact d.weaken (Series.price u v h (show (z+1)^2+1≤2*(z+1)^2 by
    have t : 0<(z+1)^2 := by positivity
    omega))

def budget (c b : ℕ) := c+b+totalRate b 2+10

lemma budget_small (h : rowAmount (budget c b) 2 z≤w) :
    (c+b+5)*(z+1)≤w ∧ signedLength b z≤2^w := by
  have g : 1≤gain z^2 := Nat.one_le_pow _ _ (gain_pos _)
  have l := h
  unfold rowAmount at l
  constructor
  · exact (Nat.mul_le_mul_right _ (show c+b+5 ≤ budget c b by unfold budget; omega)).trans
      ((Nat.le_mul_of_pos_right _ g).trans l)
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show totalRate b 2 ≤ budget c b by unfold budget; omega))).trans l

lemma upper_duration {d : ℕ} (u : Upper w 1 r) (v : Upper w 1 d) :
    Upper w 10 (duration r d) :=
  (((u.plus.mul (v.plus.times 2)).mul u.plus).times 2)

lemma small_index {M n m : ℕ} (u : Upper w 1 M) (v : Upper w 1 e)
    (h : Upper w 1 m) (d : Upper w 10 n) :
    Upper w 1637 (index M e m n) := (u.mul (v.mul (h.mul d))).mono (by decide)

variable [Fintype T] [Fintype C] [IsSimpleGroup C]

theorem row (classes : ClassDiameter T (2^(c*(z+1)))) (length : Descent.CoarseLength) (out : Assembly.OuterBound)
    (sol : SolubleParts K ((z+1)^2)) (ch : Changes a D E)
    (cap : Fintype.card (system a)≤2^r)
    (wide : Diameter (commutatorSet (system a)) (r+1))
    (size : Fintype.card K≤2^((z+1)^2))
    (u : Upper z b r) (v : Upper z b D) (h : Upper z b E)
    (onto : Surjective p) (inj : Injective (p.comp a))
    (na : Nonabelian C)
    (sc : Upper z b (Fintype.card C))
    (prime : ∀ l : ℕ, l.Prime → l ∣ Fintype.card T → l ≤ 2^z)
    (read : Control.ReadCost T e) (re : e≤2^rowAmount b 2 z)
    (limit : rowAmount (budget c b) 2 z≤w) : Nonempty (Deep.RowData T w) := by
  have ex := expand length out sol ch cap wide size u v h onto
  obtain ⟨M⟩ := model (p.comp a) inj na classes read ex
  obtain ⟨low,sl⟩ := budget_small limit
  have pay {x l : ℕ} (hx : Upper z l x) (hl : l≤c+b+5) : Upper w 1 x :=
    Upper.initial (hx.out.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right _ hl).trans low)))
  have priceC := pay sc (by omega)
  have priceE : Upper w 1 e := by
    apply Upper.initial
    apply re.trans
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ limit
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold budget; omega))
  have priceN := upper_duration (pay u (by omega)) (Upper.initial sl)
  have priceM := pay (show Upper z c (2^(c*(z+1))) from ⟨le_rfl⟩) (by omega)
  refine ⟨_,_,_,M,fun l hl div => (prime l hl div).trans (Nat.pow_le_pow_right (by decide) ?_),
    small_index priceC priceE priceM priceN,priceM.mono (by decide),priceE.mono (by decide)⟩
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega : 0<c+b+5)).trans low)

end
end DFA.Revision.Orbit
