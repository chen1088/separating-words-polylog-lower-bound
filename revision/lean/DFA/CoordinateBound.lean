import DFA.LayerDescent
import DFA.Descent

/-!
# Schreier representatives and simultaneous control of projections
-/

/-! A multiplicative measure for diameter: twice the radius plus one.
The representatives work for arbitrary subgroups, with no normality
assumption for this step. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Sampling Descent
variable {G : Type} [Group G] {S : Set G} {H K : Subgroup G} {d e m : ℕ}

def Covers (S : Set G) (H : Subgroup G) (d : ℕ) : Prop :=
  ∃ l, 2*l+1 ≤ d ∧ ∀ g : G, ∃ a, Sampling.Cost S l a ∧ a⁻¹*g ∈ H

lemma Covers.weaken (h : Covers S H d) (le : d ≤ e) : Covers S H e := by
  obtain ⟨l,a,p⟩ := h
  exact ⟨l,a.trans le,p⟩

lemma Covers.enlarge (h : Covers S H d) (le : H ≤ K) : Covers S K d := by
  obtain ⟨l,a,p⟩ := h
  refine ⟨l,a,?_⟩
  intro g
  obtain ⟨v,c,k⟩ := p g
  exact ⟨v,c,le k⟩

lemma Covers.top (S : Set G) : Covers S ⊤ 1 :=
  ⟨0,le_rfl,fun _ => ⟨1,.one _ _,Subgroup.mem_top _⟩⟩

def schreier (S : Set G) (H : Subgroup G) (m : ℕ) : Set H :=
  {h | Sampling.Cost S (2*m+1) h.val}

lemma schreier_generates (gen : Subgroup.closure S = ⊤)
    (rep : ∀ g : G, ∃ a, Sampling.Cost S m a ∧ a⁻¹*g∈H) :
    Subgroup.closure (schreier S H m) = ⊤ := by
  let V := (Subgroup.closure (schreier S H m)).map H.subtype
  have one {u : G} (c : Sampling.Cost S (2*m+1) u) (hu : u∈H) : u∈V :=
    ⟨⟨u,hu⟩,Subgroup.subset_closure (show (⟨u,hu⟩ : H) ∈ schreier S H m from c),rfl⟩
  have reach (w : List G) (ok : ∀ b∈w, b∈S ∨ b⁻¹∈S)
      (u : G) (price : Sampling.Cost S m u) (land : u⁻¹*w.prod ∈ H) : u⁻¹*w.prod ∈ V := by
    induction w generalizing u with
    | nil =>
      rw [List.prod_nil,mul_one] at *
      exact one (price.inv.weaken (by omega)) land
    | cons b w ih =>
      obtain ⟨v,c,tail⟩ := rep w.prod
      have t := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) v c tail
      have cb : Sampling.Cost S 1 b := by
        rcases ok b List.mem_cons_self with e|e
        · exact .letter e
        simpa only [inv_inv] using (Sampling.Cost.letter e).inv
      have step : u⁻¹*(b*v) ∈ H := by
        have h := H.mul_mem land (H.inv_mem tail)
        simpa only [List.prod_cons,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using h
      have r := one ((price.inv.mul (cb.mul c)).weaken (by omega)) step
      simpa [mul_assoc] using V.mul_mem r t
  apply top_unique
  intro g _
  obtain ⟨_,w,eq,_,ok⟩ := (short_iff g.val).mp (gen.ge (Subgroup.mem_top _))
  have mem : g.val ∈ V := by
    simpa [eq] using reach w ok 1 (.one _ _) (by simp [eq])
  obtain ⟨v,h,e⟩ := mem
  exact (show v=g from Subtype.ext e) ▸ h

lemma Covers.join (gen : Subgroup.closure S = ⊤) (first : Covers S H d)
    (second : ∀ T : Set H, Subgroup.closure T = ⊤ → Covers T (K.comap H.subtype) e) :
    Covers S K (d*e) := by
  obtain ⟨m,a,rep⟩ := first
  let T := schreier S H m
  obtain ⟨n,b,next⟩ := second T (schreier_generates gen rep)
  refine ⟨m+n*(2*m+1),le_trans (le_of_eq (by ring)) (Nat.mul_le_mul a b),?_⟩
  intro g
  obtain ⟨u,c,land⟩ := rep g
  obtain ⟨v,k,h⟩ := next ⟨_,land⟩
  have w : Sampling.Cost S (n*(2*m+1)) v.val := (k.project H.subtype).bind (by
    rintro _ ⟨x,hx,rfl⟩
    exact hx)
  refine ⟨u*v.val,c.mul w,?_⟩
  rw [mul_inv_rev,mul_assoc]
  exact h

end
end DFA.DiameterProof

/-! A uniform diameter bound for a group of tuples whose coordinate
images are subnormal. The joint kernel need not be trivial. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Sampling Descent
variable {G T U I J : Type} [Group G] [Group T] [Group U] {s r d e : ℕ}

def coords (p : I → G →* T) : G →* (I → T) where
  toFun x i := p i x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma ker_coords {p : I → G →* T} {x : G} :
    x ∈ (coords p).ker ↔ ∀ i, p i x=1 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h i => congrFun h i,fun h => funext h⟩

lemma sub_comp {f : G →* T} {g : T →* U} (a : Below ⊤ f.range) (b : Below ⊤ g.range) :
    Below ⊤ (g.comp f).range := by
  rw [MonoidHom.range_comp]
  have h := a.map g
  rw [←MonoidHom.range_eq_map] at h
  exact b.trans h

lemma sub_normal (H : Subgroup G) [H.Normal] : Below ⊤ H :=
  .step .same le_top (Subgroup.normalizer_eq_top _).ge

lemma sub_restrict {f : G →* T} (a : Below ⊤ f.range) (H : Subgroup G) [H.Normal] :
    Below ⊤ (f.comp H.subtype).range :=
  sub_comp (by rw [Subgroup.range_subtype]; exact sub_normal _) a

def CoordinateBound (T : Type) [Group T] (r d : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G), Subgroup.closure S = ⊤ →
    ∀ (I : Type) [Fintype I], Fintype.card I ≤ r →
      ∀ p : I → G →* T, (∀ i, Below ⊤ (p i).range) → Covers S (coords p).ker d

lemma CoordinateBound.weaken (h : CoordinateBound T r d) (le : d ≤ e) :
    CoordinateBound T r e :=
  fun _ _ _ S gen I _ cap p sub => (h _ S gen I cap p sub).weaken le

lemma CoordinateBound.fewer (h : CoordinateBound T r d) (le : s ≤ r) :
    CoordinateBound T s d :=
  fun _ _ _ S gen I _ cap p sub => h _ S gen I (cap.trans le) p sub

lemma CoordinateBound.transport [Fintype J] (h : CoordinateBound U s d)
    (q : J → T →* U) (sub : ∀ j, Below ⊤ (q j).range)
    (inj : ∀ x, (∀ j, q j x=1) → x=1) (cap : r*Fintype.card J ≤ s) :
    CoordinateBound T r d := by
  intro G _ _ S gen I _ size p a
  let w := fun z : I × J => (q z.2).comp (p z.1)
  have b : Fintype.card (I × J) ≤ s := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ size).trans cap
  apply (h _ S gen _ b w (fun z => sub_comp (a z.1) (sub z.2))).enlarge
  intro x hx
  exact ker_coords.mpr fun i => inj _ fun j => ker_coords.mp hx (i,j)

lemma CoordinateBound.extension (q : T →* U) (sub : Below ⊤ q.range)
    (up : CoordinateBound U r d) (inside : CoordinateBound q.ker r e) :
    CoordinateBound T r (d*e) := by
  intro G _ _ S gen I _ size p a
  let v := fun i => q.comp (p i)
  let H := (coords v).ker
  apply Covers.join gen (up _ S gen I size v (fun i => sub_comp (a i) sub))
  intro T' hT
  have inK (i : I) (x : H) : p i x.val ∈ q.ker :=
    MonoidHom.mem_ker.mpr (ker_coords.mp x.property i)
  let w := fun i => ((p i).comp H.subtype).codRestrict q.ker (inK i)
  have good (i : I) : Below ⊤ (w i).range := (sub_restrict (a i) H).inside (inK i)
  apply (inside _ T' hT I size w good).enlarge
  intro x hx
  exact ker_coords.mpr fun i => congrArg (fun y : q.ker => y.val) (ker_coords.mp hx i)

lemma CoordinateBound.pull (h : CoordinateBound U r d) (q : T →* U)
    (inj : Injective q) (sub : Below ⊤ q.range) : CoordinateBound T r d := by
  apply h.transport (fun _ : Unit => q) (fun _ => sub) _ (by simp)
  intro x hx
  exact inj ((hx ()).trans (map_one q).symm)

end
end DFA.DiameterProof
