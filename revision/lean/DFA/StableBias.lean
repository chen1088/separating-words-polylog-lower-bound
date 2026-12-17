import DFA.BracketCorrelation

/-!
# Eight commutators suffice to propagate small bias

Each commutator gets a fresh conjugating word. Its distribution
may differ from uniform on any bounded test by one sixty-fourth
of the bound. No uniformity among different projections is required.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

def Close (L : Law H) := ∀ (f : H → ℚ) (u : ℚ), (∀ x, |f x|≤u) →
  |L.avg f-(flat H).avg f|≤1/64*u

lemma flat_close (H : Type) [Group H] [Fintype H] : Close (flat H) := by
  intro f u h
  rw [sub_self,abs_zero]
  exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (h 1))

lemma Close.bias (a : Close L) : Bias L (1/64) := by
  intro f
  rw [average]
  exact a _ _ (corr_bound f)

lemma close_near {u v : ℚ} (p : 0<u) (le : 128*v≤u)
    (h : Near L (flat H) u v) : Close L := by
  intro f z k
  have nn := (abs_nonneg _).trans (k 1)
  rcases nn.eq_or_lt with e|pos
  · subst z
    have eq : f=fun _ => 0 := funext fun x => abs_nonpos_iff.mp (k x)
    rw [eq,Law.fixed,Law.fixed,sub_self,abs_zero,mul_zero]
  let t (x) := (2*z)⁻¹*(f x+z)
  have lo (x) : 0≤t x := mul_nonneg (by positivity) (by linarith [(abs_le.mp (k x)).1])
  have hi (x) : t x≤1 := by
    unfold t
    rw [show (2*z)⁻¹*(f x+z)=(f x+z)/(2*z) by rw [div_eq_inv_mul]]
    exact (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (k x)).2])
  have e (M : Law H) : M.avg t=(2*z)⁻¹*(M.avg f+z) := by
    unfold t
    rw [Law.scale,Law.add,Law.fixed]
  have a := h t lo hi
  have d := h.symm t lo hi
  rw [e,e,← mul_sub,add_sub_add_right_eq_sub,inv_mul_eq_div] at a d
  rw [← mul_div_assoc] at a d
  rw [div_le_iff₀ (by positivity : 0<2*z)] at a d
  have fz := mul_le_mul_of_nonneg_right le pos.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ p <;> linarith

def twisted (M L : Law H) := (braced L).bind (fun z => M.map fun g => g⁻¹*z*g)
def raised (M L : Law H) := repeated (twisted M L) 8

lemma sym_twist (M L : Law H) : Sym (twisted M L) := by
  intro f
  have h := sym_braced L (fun z => M.avg fun g => f (g⁻¹*z*g))
  change (braced L).avg (fun z => M.avg fun g => f (g⁻¹*z*g)⁻¹)=_
  simp only [mul_inv_rev,inv_inv,← mul_assoc]
  exact h

lemma changed (a : Close M) (L : Law H) (f : H → ℚ) :
    |(twisted M L).avg (corr f) - L.avg (fun x => L.avg (response f x))| ≤ 1/64*mass f := by
  change |(braced L).avg (fun z => M.avg fun g => corr f (g⁻¹*z*g))-
    (braced L).avg (fun z => (flat H).avg fun g => corr f (g⁻¹*z*g))|≤_
  rw [← Law.sub]
  exact modulus _ (fun z => a _ _ (fun _ => corr_bound _ _))

lemma twisted_bound (pf : commutator H=⊤) (a : Close M) (k : Bias L (1/64)) :
    Bias (twisted M L) (37/64) := by
  intro f
  rw [average]
  have u := uniform_bound pf f
  have v := joint k f
  rw [average] at u
  rw [invariance] at v
  exact abs_le.mpr (by
    rcases abs_le.mp (changed a L f) with ⟨p,q⟩
    rcases abs_le.mp u with ⟨r,s⟩
    rcases abs_le.mp v with ⟨x,y⟩
    constructor <;> linarith)

theorem stable (pf : commutator H=⊤) (a : Close M) (k : Bias L (1/64)) :
    Sym (raised M L) ∧ Bias (raised M L) (1/64) := by
  have s := sym_twist M L
  have t := (power_bias s 3 (by norm_num : (0:ℚ)<37/64)).mpr (twisted_bound pf a k)
  exact ⟨sym_power s 3,bias_mono t (by norm_num)⟩

end
end DFA.Averaging
