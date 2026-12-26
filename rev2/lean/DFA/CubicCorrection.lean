import DFA.CubicAverage

/-!
# Short corrections on individual kernel orbits

When the kernel has a long orbit, shortest paths give the next point.
Otherwise a diameter bound for transitive actions gives a short
pointwise correction on any one admissible orbit.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {S : Set (Perm E)} {H : Subgroup (Perm E)} {Y : Set H} {k n m b d : ℕ}
  {π : H →* alternatingGroup F} {x : E} {D : Finset F}

omit [Fintype E] [DecidableEq E] in
lemma Chart.onto (h : Chart S k H Y π) : Function.Surjective π := by
  intro v
  obtain ⟨g,_,a⟩ := h.lift v
  exact ⟨g,a⟩

omit [Fintype E] [DecidableEq E] in
lemma Chart.kernel_gen (h : Chart S k H Y π) :
    Subgroup.closure (schreier Y π.ker 1) = ⊤ := by
  apply schreier_generates h.gen
  intro g
  obtain ⟨a,c,e⟩ := h.lift (π g)
  exact ⟨a,Sampling.Cost.letter c,by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩

omit [Fintype E] [DecidableEq E] in
lemma kernel_price {a : π.ker} (c : Sampling.Cost (schreier Y π.ker 1) m a) :
    Sampling.Cost Y (m*3) a.val := by
  apply (c.project π.ker.subtype).bind
  rintro _ ⟨u,hu,rfl⟩
  exact hu

omit [Fintype E] [DecidableEq E] in
lemma Chart.price (h : Chart S k H Y π) {g : H} (c : Sampling.Cost Y m g) :
    Sampling.Cost S (m*k) g.val := by
  apply (c.project H.subtype).bind
  rintro _ ⟨u,hu,rfl⟩
  exact h.short _ hu

lemma Chart.reachable (h : Chart S k H Y π) {y : E} (hy : y ∈ orbit π x) :
    ∃ a : H, π a=1 ∧ Sampling.Cost S (Fintype.card E*3*k) a.val ∧ a.val x=y := by
  obtain ⟨u,hu,rfl⟩ := mem_orbit.mp hy
  have ok : DiameterProof.Respects (fun v : π.ker => v.val.val x) := by
    intro a g t e
    simp only [Subgroup.coe_mul,Perm.mul_apply,e]
  let g : π.ker := ⟨u,hu⟩
  obtain ⟨a,c,t⟩ := short_path ok (show g ∈ Subgroup.closure (schreier Y π.ker 1)
    from h.kernel_gen.ge (Subgroup.mem_top _))
  exact ⟨a.val,a.property,h.price (kernel_price c),t⟩

lemma Chart.next_of_long (h : Chart S k H Y π) {A : Finset E}
    (fix : ∀ g ∈ π.ker, Fixed A g.val) (enough : 2^b ≤ Fintype.card E)
    (large : Fintype.card E < 2^b * (orbit π x).card) :
    nextPoint S b (Fintype.card E*3*k) A x := by
  constructor
  · intro hx
    have s : orbit π x ⊆ {x} := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_orbit.mp hy
      exact mem_singleton.mpr (fix u hu x hx)
    have t := Nat.mul_le_mul_left (2^b) (card_le_card s)
    rw [card_singleton,mul_one] at t
    exact (not_le_of_gt large) (t.trans enough)
  apply large.le.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨u,hu,c,e⟩ := h.reachable hy
  exact mem_filter.mpr ⟨mem_univ _,u.val,c,fix _ hu,e⟩

/-- Diameter bound needed only for connected actions of smaller degree. -/
def LocalBound (n b d : ℕ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (P : Set (Perm Z)),
    2^b * Fintype.card Z ≤ n → Connects P → Within P d

def restrictK (π : H →* alternatingGroup F) (x : E) :
    π.ker →* Perm (↥(orbit π x)) where
  toFun g := g.val.val.subtypePerm (moves_within
    (a:=g.val) (b:=(1 : H)) (x:=x) ((show π g.val=1 from g.property).trans (map_one π).symm) rfl)
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

def shortK (π : H →* alternatingGroup F) (Y : Set H) (x : E) :
    Set (Perm (↥(orbit π x))) :=
  restrictK π x '' schreier Y π.ker 1

lemma Chart.proj (h : Chart S k H Y π) (a : π.ker) (x : E) :
    restrictK π x a ∈ Subgroup.closure (shortK π Y x) := by
  rw [shortK,←MonoidHom.map_closure,h.kernel_gen]
  exact ⟨a,Subgroup.mem_top _,rfl⟩

lemma Chart.connected (h : Chart S k H Y π) (x : E) : Connects (shortK π Y x) := by
  intro y z
  obtain ⟨g,hg,t⟩ := same_orbit y.property z.property
  let a : π.ker := ⟨g,hg⟩
  exact ⟨_,h.proj a x,Subtype.ext t⟩

lemma Chart.kernel_word (h : Chart S k H Y π)
    (price : LocalBound (Fintype.card E) b d) (small : 2^b*(orbit π x).card ≤ Fintype.card E)
    (a : π.ker) :
    ∃ v : π.ker, Sampling.Cost Y (d*3) v.val ∧
      ∀ y ∈ orbit π x, v.val.val y = a.val.val y := by
  have t : Within (shortK π Y x) d :=
    price _ _ (by rwa [Fintype.card_coe]) (h.connected x)
  obtain ⟨v,c,e⟩ := lift_one (restrictK π x) (t _ (h.proj a x))
  refine ⟨v,kernel_price c,fun y hy => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun e (⟨y,hy⟩ : ↥(orbit π x)))

lemma Chart.correct (h : Chart S k H Y π)
    (price : LocalBound (Fintype.card E) b d) (small : 2^b*(orbit π x).card ≤ Fintype.card E)
    (ok : Correctable π D x) (v : alternatingGroup (↥D)) :
    ∃ g : H, Sampling.Cost Y (d*3+1) g ∧ π g=incl D v ∧ Fixed (orbit π x) g.val := by
  obtain ⟨a,c,e⟩ := h.lift (incl D v)
  obtain ⟨g,p,f⟩ := ok v
  have ker : g*a⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,p,e,mul_inv_cancel]
  obtain ⟨t,tc,eq⟩ := h.kernel_word price small ⟨_,ker⟩
  have q : π t.val = 1 := t.property
  refine ⟨t.val*a,tc.mul (Sampling.Cost.letter c),by rw [map_mul,q,one_mul,e],?_⟩
  intro y hy
  have stay := equivalent_lift (e.trans p.symm) (f x (self_orbit _ _)) hy
  rw [Subgroup.coe_mul,Perm.mul_apply,eq _ stay]
  change (g*a⁻¹).val (a.val y)=y
  rw [Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,inv_apply_self,f y hy]

end
end DFA.DiameterProof.Cubic
