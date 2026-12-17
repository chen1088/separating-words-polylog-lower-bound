import DFA.UniformBrackets

/-!
# A change of variables for conjugated commutators

Average the translate of f by a conjugate of the commutator of x
and y. With x fixed the result is an average of ordinary correlations
in y. The sum of the corresponding squared norms is independent of x.
This permits replacement of one input distribution at a time.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

def window (f : H → ℚ) (x d g : H) := f (g⁻¹*x*g*d)

def response (f : H → ℚ) (x y : H) :=
  (flat H).avg fun g => corr f (g⁻¹*⁅x,y⁆*g)

lemma flip (f : H → ℚ) (x y : H) : response f x y=response f y x := by
  apply Law.congr
  intro g _
  rw [← corr_inv, mul_inv_rev,mul_inv_rev,inv_inv,commutatorElement_inv,mul_assoc]

lemma window_mass (f : H → ℚ) (x : H) :
    (flat H).avg (fun d => mass (window f x d))=mass f := by
  unfold mass dot
  rw [flat_swap]
  have e (g : H) : (flat H).avg (fun d => window f x d g * window f x d g)=dot f f :=
    flat_perm (Equiv.mulLeft (g⁻¹*x*g)) (fun t => f t*f t)
  simp only [e,Law.fixed]
  rfl

lemma window_test (f : H → ℚ) (x y : H) :
    response f x y=(flat H).avg fun d => corr (window f x d) y := by
  rw [flip]
  have conv (g : H) : corr f (g⁻¹*⁅y,x⁆*g)=
      (flat H).avg (fun d => window f x d g * window f x d (y⁻¹*g)) := by
    unfold corr dot
    rw [← flat_perm (Equiv.mulLeft (g⁻¹*x*g))
      (fun t => f t * f (g⁻¹*⁅y,x⁆*g*t))]
    apply Law.congr
    intro d _
    simp only [Equiv.coe_mulLeft,window,commutatorElement_def,mul_inv_rev,inv_inv,
      mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
  unfold response
  simp only [conv]
  rw [flat_swap]
  exact (flat H).congr fun d _ => corr_inv (window f x d) y

lemma one_change (k : Bias L b) (f : H → ℚ) (x : H) :
    |L.avg (response f x)-(flat H).avg (response f x)|≤b*mass f := by
  have eq (M : Law H) :
      M.avg (response f x)=(flat H).avg (fun d => M.avg (corr (window f x d))) := by
    rw [flat_swap]
    exact M.congr (fun _ _ => window_test _ _ _)
  rw [eq,eq (flat H),← Law.sub,← window_mass f x,← Law.scale]
  have h (d : H) := abs_le.mp ((average L (window f x d)) ▸ k (window f x d) :
      |L.avg (corr (window f x d))-(flat H).avg (corr (window f x d))|≤b*mass (window f x d))
  refine abs_le.mpr ⟨?_,Law.mono _ (fun d _ => (h d).2)⟩
  rw [← neg_one_mul,← Law.scale]
  exact Law.mono _ fun d _ => by rw [neg_one_mul]; exact (h d).1

lemma joint (k : Bias L b) (f : H → ℚ) :
    |L.avg (fun x => L.avg (response f x))-
      (flat H).avg (fun x => (flat H).avg (response f x))|≤2*b*mass f := by
  have e : L.avg (fun x => (flat H).avg (response f x))=
      (flat H).avg (fun x => L.avg (response f x)) := by
    rw [flat_swap]
    exact L.congr fun _ _ => Law.congr _ fun _ _ => flip _ _ _
  have same (M : Law H) :
      |M.avg (fun x => L.avg (response f x))-M.avg (fun x => (flat H).avg (response f x))|≤
        b*mass f := by
    rw [← Law.sub]
    exact modulus _ (one_change k f)
  have h := abs_sub_le (L.avg (fun x => L.avg (response f x)))
    (L.avg (fun x => (flat H).avg (response f x)))
    ((flat H).avg (fun x => (flat H).avg (response f x)))
  apply h.trans
  apply (add_le_add (same L) (by rw [e]; exact same (flat H) :
    |L.avg (fun x => (flat H).avg (response f x))-
      (flat H).avg (fun x => (flat H).avg (response f x))|≤b*mass f)).trans
  exact le_of_eq (by ring)

lemma invariance (f : H → ℚ) :
    (flat H).avg (fun x => (flat H).avg (response f x))=(braced (flat H)).avg (corr f) := by
  unfold response
  simp_rw [show ∀ x, (flat H).avg (fun y => (flat H).avg fun g => corr f (g⁻¹*⁅x,y⁆*g))=
      (flat H).avg (fun g => (flat H).avg fun y => corr f (g⁻¹*⁅x,y⁆*g)) from
      fun _ => flat_swap _ _] -- switch the two inner variables
  rw [flat_swap]
  suffices eq : ∀ g, (flat H).avg (fun x => (flat H).avg fun y => corr f (g⁻¹*⁅x,y⁆*g))=
      (braced (flat H)).avg (corr f) by simp only [eq,Law.fixed]
  intro g
  let e := MulAut.conj g⁻¹
  have c (x y) : g⁻¹*⁅x,y⁆*g=⁅e x,e y⁆ := by
    rw [← map_commutatorElement]
    simp [e]
  have a (x : H) : (flat H).avg (fun y => corr f ⁅x,e y⁆)=(flat H).avg (fun y => corr f ⁅x,y⁆) :=
    flat_perm e.toEquiv (fun y => corr f ⁅x,y⁆)
  simp only [c,a]
  exact flat_perm e.toEquiv (fun x => (flat H).avg (fun y => corr f ⁅x,y⁆))

end
end DFA.Averaging
