import DFA.FiniteAverages

/-!
# A rational quadratic form for the bias of a walk
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

def dot (f g : H → ℚ) := (flat H).avg (fun t => f t * g t)
def mass (f : H → ℚ) := dot f f
def feed (L : Law H) (f : H → ℚ) (t : H) := L.avg fun x => f (x*t)
def diff (L : Law H) (f : H → ℚ) (t : H) := feed L f t - (flat H).avg f
def corr (f : H → ℚ) (x : H) := dot f (fun t => f (x*t))
def Bias (L : Law H) (b : ℚ) :=
  ∀ f : H → ℚ, |dot f (diff L f)|≤b*mass f

lemma dot_comm (f g : H → ℚ) : dot f g=dot g f :=
  (flat H).congr fun _ _ => mul_comm _ _

lemma mass_nn (f : H → ℚ) : 0≤mass f :=
  (flat H).lower (fun _ _ => mul_self_nonneg _)

lemma dot_add (f g v : H → ℚ) : dot f (g+v)=dot f g+dot f v := by
  simp only [dot,Pi.add_apply,mul_add,Law.add]

lemma dot_sub (f g v : H → ℚ) : dot f (g-v)=dot f g-dot f v := by
  simp only [dot,Pi.sub_apply,mul_sub,Law.sub]

lemma dot_scale (c : ℚ) (f g : H → ℚ) : dot f (c • g)=c*dot f g := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,Law.scale]

lemma mass_add (f g : H → ℚ) : mass (f+g)=mass f+2*dot f g+mass g := by
  unfold mass
  rw [dot_add,dot_comm _ f,dot_comm _ g,dot_add,dot_add,dot_comm g f]
  ring

lemma mass_sub (f g : H → ℚ) : mass (f-g)=mass f-2*dot f g+mass g := by
  unfold mass
  rw [dot_sub,dot_comm _ f,dot_comm _ g,dot_sub,dot_sub,dot_comm g f]
  ring

lemma mass_scale (c : ℚ) (f : H → ℚ) : mass (c • f)=c^2*mass f := by
  unfold mass
  rw [dot_scale,dot_comm,dot_scale,sq,mul_assoc]

lemma young (f g : H → ℚ) : 2*|dot f g|≤mass f+mass g := by
  have u := mass_nn (f+g)
  have v := mass_nn (f-g)
  rw [mass_add] at u
  rw [mass_sub] at v
  cases le_total 0 (dot f g) with
  | inl h => rw [abs_of_nonneg h]; linarith
  | inr h => rw [abs_of_nonpos h]; linarith

lemma corr_bound (f : H → ℚ) (x : H) : |corr f x|≤mass f := by
  have h := young f (fun t => f (x*t))
  have eq : mass (fun t => f (x*t))=mass f := flat_perm (Equiv.mulLeft x) (fun t => f t*f t)
  rw [eq] at h
  unfold corr
  linarith

lemma turn (f g : H → ℚ) (x : H) :
    dot f (fun t => g (x*t)) = dot g (fun t => f (x⁻¹*t)) := by
  rw [dot_comm f]
  have h := flat_perm (Equiv.mulLeft x) (fun t => g t*f (x⁻¹*t))
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left] at h
  exact h

lemma corr_inv (f : H → ℚ) (x : H) : corr f x⁻¹=corr f x := (turn _ _ _).symm

lemma test (L : Law H) (f g : H → ℚ) :
    dot f (diff L g)=L.avg (fun x => dot f (fun t => g (x*t)))-(flat H).avg f*(flat H).avg g := by
  unfold dot diff feed
  simp only [mul_sub,Law.sub]
  rw [← flat_swap]
  simp only [Law.scale,mul_comm _ ((flat H).avg g)]

lemma average (L : Law H) (f : H → ℚ) :
    dot f (diff L f)=L.avg (corr f)-(flat H).avg (corr f) := by
  have e : diff (flat H) f=0 := by
    ext t
    exact sub_eq_zero.mpr (flat_perm (Equiv.mulRight t) f)
  have a := test (flat H) f f
  change _=(flat H).avg (corr f)-_ at a
  rw [e,show dot f 0=0 from by simp [dot,Law.fixed],eq_comm,sub_eq_zero] at a
  rw [test,a]
  rfl

lemma self_adjoint (h : Sym L) (f g : H → ℚ) : dot f (diff L g)=dot g (diff L f) := by
  rw [test,test,mul_comm ((flat H).avg g)]
  congr 1
  rw [← h (fun x => dot g (fun t => f (x*t)))]
  exact L.congr fun _ _ => turn _ _ _

lemma diff_add (L : Law H) (f g : H → ℚ) : diff L (f+g)=diff L f+diff L g := by
  ext t
  simp only [diff,feed,Pi.add_apply,Law.add]
  rw [show (flat H).avg (f+g)=_ from (flat H).add f g]
  ring

lemma diff_sub (L : Law H) (f g : H → ℚ) : diff L (f-g)=diff L f-diff L g := by
  ext t
  simp only [diff,feed,Pi.sub_apply,Law.sub]
  rw [show (flat H).avg (f-g)=_ from (flat H).sub f g]
  ring

lemma diff_times (L M : Law H) (f : H → ℚ) : diff (times L M) f=diff M (diff L f) := by
  have zero : (flat H).avg (diff L f)=0 := by
    unfold diff feed
    rw [Law.sub,Law.fixed,flat_swap]
    have e (x : H) : (flat H).avg (fun t => f (x*t))=(flat H).avg f :=
      flat_perm (Equiv.mulLeft x) f
    simp only [e,Law.fixed,sub_self]
  ext t
  rw [diff,diff,zero,sub_zero]
  simp only [feed,diff,Law.sub,Law.fixed,times_avg,mul_assoc]
  rw [swap L M]

end
end DFA.Averaging
