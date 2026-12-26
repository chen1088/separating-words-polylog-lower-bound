import SWP.S06FactorActions.Models.RootClassicalField

/-! # Isolating the first block in any translate of an invariant space -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat Ambient)
variable {R : Type} [Field R] {a b d e h l n t q p r u : Nat}
open SWP.ClassicalReader (extend)
open SWP.BlockReader (Rep)
open SWP.LinearSeries (flatten unpack flatten_unpack castVec cast_mv)
open SWP.Rank (mv zeros)
open SWP.Pairing (unit combine Space)
open SWP.Restriction (Subspace)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {G : FinGroup n} {X : Fin n → Mat R (128+e)}
  {N : Fin n → Prop} {V : Vec R (128+e) → Prop}

/-- The position of the ith vector of the first reserved block. -/
def pos (e : Nat) (i : Fin 64) : Fin (128+e) := (i.castAdd 64).castAdd e

theorem at_pos (i : Fin 64) : unit (R:=R) (pos e i) = flatten (Constituent.point i 1) := by
  unfold pos
  rw [LinearSeries.unit_front,LinearSeries.unit_front]
  rfl

theorem flat_zero : flatten (Rank.origin R 64 e) = zeros R (128+e) := by
  exact flatten_unpack (d:=64) (e:=e) (zeros R _)

def ElementaryIn (X : Fin n → Mat R (128+e)) (N : Fin n → Prop) :=
  ∀ i j : Fin 64, i ≠ j → ∀ t : R, Pairing.Prime t →
    ∃ g, N g ∧ ∀ u : Space R 64 e, mv (X g) (flatten u) = flatten (Pairing.block i j t u)

theorem project_axes (elts : ElementaryIn X N) (inv : Restriction.Module X N V)
    {v : Vec R (128+e)} (mem : V v) {j} (live : v (pos e j) ≠ 0) (i) :
    V (unit (pos e i)) := by
  let U : Space R 64 e → Prop := fun u => V (flatten u)
  have pl : Constituent.Plane U := by
    refine ⟨?_,fun h a => (LinearSeries.same_eq h) ▸ a,?_⟩
    · dsimp only [U]
      rw [flat_zero]
      exact inv.zero
    intro x y c a b
    dsimp only [U]
    rw [LinearSeries.flatten_mix]
    exact inv.add c a b
  have stable : Constituent.Stable U := by
    intro a b ne c prime u hu
    obtain ⟨g,hg,eq⟩ := elts a b ne c prime
    dsimp only [U]
    rw [← eq]
    exact inv.stable hg hu
  have vm : U (unpack v) := by
    dsimp only [U]
    rw [flatten_unpack]
    exact mem
  rw [at_pos]
  exact pl.axes stable (by decide) vm (j:=j) live i 1

/-- Conjugation by the full group J takes a K-submodule to another
K-submodule, since K is the kernel of the index map. -/
theorem translate (p : Rep G X) (norm : SimpleQuotients.Normal G N)
    (inv : Restriction.Module X N V) (g : Fin n) :
    Restriction.Module X N (fun v => V (mv (X g) v)) := by
  refine ⟨⟨?_,fun h a => (funext h) ▸ a,?_⟩,?_⟩
  · rw [(LinearSeries.Linear.mv _).zero]
    exact inv.zero
  · intro x y c a b
    rw [funext (Rank.mv_linear _ _ _ _)]
    exact inv.add c a b
  intro a ha v hv
  have h := inv.stable ((norm.2 g a).mpr ha) hv
  rw [← funext (p.product _ _ _),conjugate,G.mul_assoc,G.mul_assoc,G.inv_mul,G.mul_one,
    funext (p.product _ _ _)] at h
  exact h

theorem translated_axes (p : Rep G X) (norm : SimpleQuotients.Normal G N)
    (elts : ElementaryIn X N) (inv : Restriction.Module X N V)
    {v : Vec R (128+e)} (mem : V v) {g j} (live : mv (X (G.inv g)) v (pos e j) ≠ 0) (i) :
    V (mv (X g) (unit (pos e i))) := by
  have a := translate p norm inv g
  apply project_axes elts a (j:=j) _ live
  rw [← funext (p.product _ _ _),G.mul_inv,funext (p.act_one _)]
  exact mem

section

/-! ## Base-field columns and rows determine the extended representation -/

/-- Require one reserved basis vector to remain fixed. This lets us pass
between the translates using a single common nonzero vector. -/
def Anchored (X : Fin n → Mat R (128+e)) (g : Fin n) :=
  ∃ i, mv (X g) (unit (pos e i)) = unit (pos e i)

def Columns (X : Fin n → Mat R (128+e)) :=
  ∀ W, Subspace W → (∀ g, Anchored X g → ∀ i, W (mv (X g) (unit (pos e i)))) → ∀ v, W v

def Rows (G : FinGroup n) (X : Fin n → Mat R (128+e)) :=
  ∀ v, (∀ g, Anchored X g → ∀ i, mv (X (G.inv g)) v (pos e i) = 0) → ∀ k, v k = 0

theorem extension_rep (f : Embedding φ) (p : Rep G X) : Rep G (extend φ X) := by
  refine ⟨(ClassicalReader.cast_same φ p.one).trans (MatrixReader.cast_eye f _),?_,?_⟩
  · intro a b
    exact (ClassicalReader.cast_same φ (p.mul a b)).trans
      (f.product (M:=X a) (N:=X b) (fun _ _ => rfl) (fun _ _ => rfl))
  intro a b eq
  exact p.faith (fun i j => LinearSeries.embedded_injective f _ _ (eq i j))

theorem cast_action (f : Embedding φ) (g) (i) :
    castVec φ (mv (X g) (unit i)) = mv (extend φ X g) (unit i) := by
  rw [cast_mv f,show castVec φ (unit i) = unit i from funext (LinearSeries.embedded_unit f i)]
  rfl

theorem Anchored.cast (f : Embedding φ) {g} (a : Anchored X g) : Anchored (extend φ X) g := by
  obtain ⟨i,h⟩ := a
  exact ⟨i,by rw [← cast_action f,h]; exact funext (LinearSeries.embedded_unit f _)⟩

theorem spanned {W : Vec R r → Prop} (s : Subspace W) (p : ∀ i, W (unit i)) (v) : W v := by
  exact s.same (Rank.mv_eye v) (s.weighted (F:=Pairing.eye R r)
    (fun j => s.same (fun i => (Pairing.eye_at i j).symm) (p j)) v)

theorem Columns.cast (f : Embedding φ) (h : Columns X) : Columns (extend φ X) := by
  intro V s a v
  have base : Subspace (fun x => V (castVec φ x)) := by
    refine ⟨s.same (fun _ => f.zero.symm) s.zero,fun e p => (funext e) ▸ p,?_⟩
    intro u w t p q
    apply s.same _ (s.add (φ t) p q)
    intro i
    simp only [combine,castVec,f.add,f.mul]
  apply spanned s _ v
  intro i
  apply s.same (LinearSeries.embedded_unit f i)
  apply h _ base
  intro g b j
  rw [cast_action f]
  exact a _ (b.cast f) j

variable [Algebra R E]

theorem functional_sum (L : Module.Dual R E) (v : Vec E r) :
    L (Pairing.total v) = Pairing.total (fun i => L (v i)) := by
  induction r with
  | zero => exact map_zero L
  | succ r ih => rw [Pairing.total,Pairing.total,map_add,ih]

theorem functional_mv (L : Module.Dual R E) (A : Mat R r) (v : Vec E r) (i) :
    L (mv (MatrixReader.cast (algebraMap R E) A) v i) = mv A (fun j => L (v j)) i := by
  unfold mv Pairing.dot
  rw [functional_sum]
  apply Pairing.total_congr
  intro j
  change L (algebraMap R E _ * v j) = _
  rw [← Algebra.smul_def,map_smul]
  rfl

theorem Rows.cast (h : Rows G X) : Rows G (extend (algebraMap R E) X) := by
  intro v a i
  apply (Module.forall_dual_apply_eq_zero_iff R _).mp
  intro L
  have emb : Embedding (algebraMap R E) := ⟨map_zero _,map_one _,map_add _,map_mul _⟩
  apply h (fun j => L (v j)) _ i
  intro g b j
  rw [← functional_mv]
  exact (congrArg L (a g (b.cast emb) j)).trans (map_zero L)

end

section

/-! ## Absolute irreducibility from two spanning families over the finite field -/

theorem irreducible (p : Rep G X) (norm : SimpleQuotients.Normal G N) (elts : ElementaryIn X N)
    (cols : Columns X) (rows : Rows G X) : Restriction.Irreducible X N := by
  classical
  rintro V inv ⟨v,mem,nz⟩ x no
  have seed : ∃ g, Anchored X g ∧ ∃ i, mv (X (G.inv g)) v (pos e i) ≠ 0 := by
    by_contra! h
    exact nz (rows v h)
  obtain ⟨g,⟨i,fix⟩,j,val⟩ := seed
  have one := translated_axes p norm elts inv mem val i
  rw [fix] at one
  have all := project_axes elts inv one (j:=i)
    (by rw [Pairing.unit_eq]; exact one_ne_zero)
  apply no
  apply cols V inv.toSubspace _ x
  rintro a ⟨b,hb⟩ l
  have u := funext (p.inverse a (unit (pos e b)))
  rw [hb] at u
  exact translated_axes p norm elts inv (all b) (g:=a) (j:=b)
    (by rw [u,Pairing.unit_eq]; exact one_ne_zero) l

variable {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}

end

end SWP.ClassicalGeometry
