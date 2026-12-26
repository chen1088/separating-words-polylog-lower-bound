import DFA.OrbitSystem

/-!
# From a signed reader to a positive mixed law

A prescribed interval can realize a fixed conjugate of any
element in the source subgroup. This property descends through
any surjection. It also holds after simultaneous conjugation,
so the cost for one subgroup works for its entire normal closure,
with a factor for the number of letters.
-/
namespace DFA.Revision.Orbit
noncomputable section
open Classical Function Sampling Mixed
open DFA.Schedule

variable {C K T G : Type} [Group C] [Group K] [Group T] [Group G]
  {n m d r : ℕ} {u v : T → T}

def Slots (n : ℕ) (u : T → T) :=
  ∀ b, ∃ c : ℕ → T, product (fun i => diag T (b+i) (c i)) n=u

lemma idle (n : ℕ) : Slots n (1:T → T) :=
  fun _ => ⟨fun _ => 1,by simp [product]⟩

lemma Slots.mul (hu : Slots n u) (hv : Slots m v) : Slots (n+m) (u*v) := by
  intro b
  obtain ⟨a,ea⟩ := hu b
  obtain ⟨e,eb⟩ := hv (b+n)
  let c := fun j => if j<n then a j else e (j-n)
  refine ⟨c,?_⟩
  rw [Control.prod_join]
  have head : product (fun i => diag T (b+i) (c i)) n=u :=
    Eq.trans (Control.prod_agree fun i hi => by simp only [c,if_pos hi]) ea
  rw [head,← eb]
  apply congrArg (u * ·)
  apply Control.prod_agree
  intro i _
  simp only [c,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceIte,Nat.add_sub_cancel_left,
    Nat.add_assoc]

lemma Slots.more (hu : Slots n u) (le : n≤m) : Slots m u := by
  simpa only [Nat.add_sub_of_le le,mul_one] using hu.mul (idle (m-n))

theorem assemble {S : Set G} {x : G} (f : G →* (T → T)) (h : Sampling.Cost S d x)
    (hs : ∀ z ∈ S, Slots n (f z) ∧ Slots n (f z⁻¹)) :
    Slots (d*n) (f x) := by
  obtain ⟨w,rfl,le,ok⟩ := h
  apply Slots.more _ (Nat.mul_le_mul_right n le)
  clear le
  induction w with
  | nil => rw [List.prod_nil,map_one]; exact idle _
  | cons t w ih =>
    have slot : Slots n (f t) := by
      rcases ok t List.mem_cons_self with e|e
      · exact (hs t e).1
      simpa only [inv_inv] using (hs _ e).2
    rw [List.prod_cons,map_mul,List.length_cons,Nat.succ_mul,add_comm]
    exact slot.mul (ih fun z hz => ok z (List.mem_cons_of_mem _ hz))

def project (p : K →* T) (s : T → K) : (K → K) →* (T → T) where
  toFun f x := p (f (s x))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma project_diag (p : K →* T) (s : T → K) (h : RightInverse s p) (j : ℕ) (c : K) :
    project p s (diag K j c)=diag T j (p c) := by
  funext x
  change p ((s x)^j*c*((s x)^j)⁻¹)=x^j*p c*(x^j)⁻¹
  rw [map_mul,map_mul,map_inv,map_pow,h x]

lemma Slots.projected (p : K →* T) (onto : Surjective p) {j : ℕ} {c : K}
    (hu : Slots n (diag K j c)) : Slots n (diag T j (p c)) := by
  obtain ⟨s,h⟩ := onto.hasRightInverse
  intro b
  obtain ⟨e,he⟩ := hu b
  refine ⟨fun i => p (e i),?_⟩
  have eq := congrArg (project p s) he
  simpa only [product,MonoidHom.map_list_prod,List.map_map,Function.comp_def,
    project_diag p s h] using eq

lemma realize_one [Fintype K] (a : C →* K)
    (cap : Fintype.card (system a)≤2^r)
    (bound : ∀ s, Diameter (chunk (Subdirect.panel (slice a)) s (r+1)) d)
    (j : ℕ) (c : C) : Slots (duration r d) (diag K j (a c)) := by
  intro b
  obtain ⟨e,he⟩ := prescribe a cap bound b (slice a j c)
  refine ⟨fun i => a (e i),?_⟩
  have eq := congrArg (system a).subtype he
  rw [product,MonoidHom.map_list_prod,List.map_map] at eq
  exact eq

def letters (a : C →* T) : Set T := {x | ∃ h c, x=MulAut.conj h (a c)}

theorem fill [Fintype K] (a : C →* K) (p : K →* T) (onto : Surjective p)
    (cap : Fintype.card (system a)≤2^r)
    (bound : ∀ s, Diameter (chunk (Subdirect.panel (slice a)) s (r+1)) d)
    (j : ℕ) (z : T) (hz : z∈letters (p.comp a)) :
    Slots (duration r d) (diag T j z) ∧ Slots (duration r d) (diag T j z⁻¹) := by
  obtain ⟨h,c,rfl⟩ := hz
  let f := (MulAut.conj h).toMonoidHom.comp p
  have epi : Surjective f := (MulAut.conj h).surjective.comp onto
  constructor
  · exact (realize_one a cap bound j c).projected f epi
  change Slots _ (diag T j (f (a c))⁻¹)
  rw [← map_inv,← map_inv]
  exact (realize_one a cap bound j c⁻¹).projected f epi

end
end DFA.Revision.Orbit
