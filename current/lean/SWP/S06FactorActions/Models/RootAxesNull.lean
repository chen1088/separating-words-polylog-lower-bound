import SWP.S08OrbitComparisons.Classical.RootClassicalAxes

/-! # Spanning columns and separating rows in the general linear group -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b e h n t q p r u : Nat}
open SWP.Pairing (unit)
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
open SWP.BlockReader (Rep)
variable {G : FinGroup n} {X : Fin n → Mat R (128+e)}

theorem inverse_of_actions {A B : Mat R r}
    (ab : ∀ x, mv B (mv A x) = x) (ba : ∀ x, mv A (mv B x) = x) :
    MatrixReader.Inverse A B := by
  have h {M N : Mat R r} (eq : ∀ x, mv M (mv N x) = x) :
      MatrixReader.Same (Rank.mm M N) (Pairing.eye R r) := by
    intro i j
    rw [← Rank.mv_unit (Rank.mm M N) j i,Rank.mv_mm,eq,Pairing.eye_at]
  exact ⟨h ab,h ba⟩

theorem pos_inj (e : Nat) : Function.Injective (pos e) :=
  (Fin.castAdd_injective 128 e).comp (Fin.castAdd_injective 64 64)

theorem other_pos (k : Fin (128+e)) : ∃ i : Fin 64, pos e i ≠ pos e 0 ∧ pos e i ≠ k := by
  by_cases h : pos e 1 = k
  · exact ⟨2,(pos_inj e).ne (by decide),h ▸ (pos_inj e).ne (by decide : (2 : Fin 64) ≠ 1)⟩
  exact ⟨1,(pos_inj e).ne (by decide),h⟩

theorem switch (full : BlockReader.Full G X) (k : Fin (128+e)) :
    ∃ g, Anchored X g ∧ mv (X g) (unit (pos e 0)) = unit k ∧
      ∀ v, mv (X (G.inv g)) v (pos e 0) = v k := by
  let σ := Equiv.swap (pos e 0) k
  let f : Vec R (128+e) → Vec R (128+e) := fun x i => x (σ i)
  have lin : LinearSeries.Linear f := by intro s x y; rfl
  have inv (v) : mv (matrix f) (mv (matrix f) v) = v := by
    rw [lin.eval,lin.eval]
    exact funext fun i => congrArg v (Equiv.swap_apply_self _ _ i)
  obtain ⟨g,a,b⟩ := full _ _ (inverse_of_actions inv inv)
  have u (i) : mv (X g) (unit i) = unit (σ i) := by
    rw [funext (MatrixReader.same_mv a _),lin.eval]
    funext j
    by_cases eq : j = σ i
    · rw [eq,Pairing.unit_eq]
      change unit i (σ (σ i)) = _
      rw [Equiv.swap_apply_self,Pairing.unit_eq]
    have ne : σ j ≠ i := fun p => eq ((Equiv.swap_apply_self _ _ j).symm.trans (congrArg σ p))
    exact (Pairing.unit_ne ne).trans (Pairing.unit_ne eq).symm
  obtain ⟨j,ne,nk⟩ := other_pos k
  refine ⟨g,⟨j,?_⟩,?_,?_⟩
  · rw [u,Equiv.swap_apply_of_ne_of_ne ne nk]
  · rw [u,Equiv.swap_apply_left]
  intro v
  rw [funext (MatrixReader.same_mv b _),lin.eval]
  exact congrArg v (Equiv.swap_apply_left _ _)

theorem linear_spans (full : BlockReader.Full G X) : Columns X ∧ Rows G X := by
  constructor
  · intro W sub mem
    apply spanned sub
    intro k
    obtain ⟨g,a,b,_⟩ := switch full k
    rw [← b]
    exact mem g a _
  intro v zero k
  obtain ⟨g,a,_,b⟩ := switch full k
  exact (b v).symm.trans (zero g a 0)

section

/-! ## The polar pairing in a nonsingular classical space -/

/-- A nonsingular alternating, Hermitian or quadratic space. The
pairing is linear in its second argument. In the quadratic case it
is the polar form, including in characteristic two. -/
structure Polar (R : Type) [Field R] (r : Nat) where
  B : Vec R r → Vec R r → R
  Q : Vec R r → R
  σ : R ≃+* R
  eps : R
  quad : Bool
  nz : eps ≠ 0
  invol : ∀ x, σ (σ x) = x
  first : ∀ a x y z, B (a • x + y) z = σ a * B x z + B y z
  second : ∀ a x y z, B x (a • y + z) = a * B x y + B x z
  reverse : ∀ x y, B x y = eps * σ (B y x)
  kernel : ∀ y, (∀ x, B x y = 0) → ∀ i, y i = 0
  quadratic : quad = true → (∀ a, σ a = a) ∧ eps = 1 ∧
    ∀ a x y, Q (a • x + y) = Q y + (a*a*Q x + a*B x y)
  bilinear : quad = false → (∀ x, B x x = 0) ∨
    (eps = 1 ∧ ∃ a, σ a ≠ a)

namespace Polar

variable (P : Polar R r)

theorem zero (x) : P.B 0 x = 0 := by
  have h := P.first 1 (0 : Vec R r) 0 x
  rw [one_smul,zero_add,map_one,one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem zero_right (x) : P.B x 0 = 0 := by rw [P.reverse,P.zero,map_zero,mul_zero]

theorem qzero (q : P.quad = true) : P.Q 0 = 0 := by
  have h := (P.quadratic q).2.2 1 0 0
  rw [one_smul,zero_add,one_mul,one_mul,P.zero,mul_zero,add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem diag (q : P.quad = true) (x) : P.B x x = P.Q x + P.Q x := by
  have h := (P.quadratic q).2.2 (-1) x x
  rw [neg_one_smul,neg_add_cancel,P.qzero q,neg_mul_neg,one_mul,one_mul,neg_one_mul,
    ← add_assoc] at h
  exact (sub_eq_zero.mp (show P.Q x + P.Q x - P.B x x = 0 by rw [sub_eq_add_neg,← h])).symm

def Singular (x) := P.B x x = 0 ∧ (P.quad = true → P.Q x = 0)

theorem trace_onto (nontrivial : ∃ a, P.σ a ≠ a) (b : R) (fixed : P.σ b = b) :
    ∃ c, c + P.σ c = b := by
  have exists_sum : ∃ a, a + P.σ a ≠ 0 := by
    by_contra! h
    have one := h 1
    rw [map_one] at one
    obtain ⟨x,hx⟩ := nontrivial
    apply hx
    apply add_left_cancel (a:=x)
    rw [h]
    have e := congrArg (· * x) one
    simpa only [add_mul,one_mul,zero_mul] using e.symm
  obtain ⟨a,ne⟩ := exists_sum
  let t := a + P.σ a
  have ht : P.σ t = t := by unfold t; rw [map_add,P.invol,add_comm]
  refine ⟨(b/t)*a,?_⟩
  rw [map_mul,map_div₀,fixed,ht,← mul_add]
  exact div_mul_cancel₀ b ne

end Polar

end

section

/-! ## The two halves of a reserved hyperbolic frame -/

def negPos (e : Nat) (i : Fin 64) : Fin (128+e) := (i.natAdd 64).castAdd e

theorem opposite_ne (i j : Fin 64) : pos e i ≠ negPos e j := by
  intro eq
  have v := congrArg Fin.val eq
  change i.val = 64 + j.val at v
  omega

theorem outside_pair {k : Fin (128+e)} (h : 128 ≤ k.val) (i : Fin 64) :
    k ≠ pos e i ∧ k ≠ negPos e i := by
  have u : (pos e i).val = i.val := rfl
  have v : (negPos e i).val = 64 + i.val := rfl
  omega

theorem index_cases (k : Fin (128+e)) :
    (∃ i, k = pos e i) ∨ (∃ i, k = negPos e i) ∨ 128 ≤ k.val := by
  by_cases h : k.val < 64
  · exact .inl ⟨⟨k.val,h⟩,Fin.ext rfl⟩
  by_cases b : k.val < 128
  · refine .inr (.inl ⟨⟨k.val-64,by omega⟩,Fin.ext ?_⟩)
    change k.val = 64 + (k.val-64)
    omega
  exact .inr (.inr (by omega))

structure Frame (P : Polar R (128+e)) : Prop where
  left : ∀ i x, P.B (unit (pos e i)) x = x (negPos e i)
  right : ∀ i x, P.B (unit (negPos e i)) x = P.eps * x (pos e i)
  qleft : P.quad = true → ∀ i, P.Q (unit (pos e i)) = 0
  qright : P.quad = true → ∀ i, P.Q (unit (negPos e i)) = 0

variable {P : Polar R (128+e)} {i j : Fin 64} {x y z : Vec R (128+e)}

theorem Frame.xzero (D : Frame P) (i) : P.Singular (unit (pos e i)) := by
  refine ⟨?_,fun q => D.qleft q i⟩
  rw [D.left,Pairing.unit_ne (opposite_ne _ _).symm]

theorem Frame.yzero (D : Frame P) (i) : P.Singular (unit (negPos e i)) := by
  refine ⟨?_,fun q => D.qright q i⟩
  rw [D.right,Pairing.unit_ne (opposite_ne _ _),mul_zero]

/-- An ordered independent orthogonal pair of singular vectors in which
the first member is fixed. -/
structure NullPair (P : Polar R (128+e)) (j : Fin 64) (x : Vec R (128+e)) : Prop where
  singular : P.Singular x
  orth : P.B (unit (pos e j)) x = 0
  apart : ∃ k, k ≠ pos e j ∧ x k ≠ 0

theorem Frame.left_pair (D : Frame P) (ne : i ≠ j) :
    NullPair P j (unit (pos e i)) := by
  refine ⟨D.xzero i,?_,pos e i,(pos_inj e).ne ne,?_⟩
  · rw [D.left,Pairing.unit_ne (opposite_ne _ _).symm]
  rw [Pairing.unit_eq]
  exact one_ne_zero

theorem Frame.right_pair (D : Frame P) (ne : i ≠ j) :
    NullPair P j (unit (negPos e i)) := by
  refine ⟨D.yzero i,?_,negPos e i,(opposite_ne _ _).symm,?_⟩
  · have inj : Function.Injective (negPos e) :=
      (Fin.castAdd_injective 128 e).comp (Fin.natAdd_injective 64 64)
    rw [D.left,Pairing.unit_ne (inj.ne ne.symm)]
  rw [Pairing.unit_eq]
  exact one_ne_zero

end

section

/-! ## Adjoining an arbitrary orthogonal vector to a hyperbolic pair -/

namespace Polar

variable (P : Polar R r) {x y z : Vec R r}

theorem perp (xy : P.B x y = 0) : P.B y x = 0 := by
  rw [P.reverse,xy,map_zero,mul_zero]

theorem sum_left (x y z) : P.B (x+y) z = P.B x z + P.B y z := by
  simpa only [one_smul,map_one,one_mul] using P.first 1 x y z

theorem sum_right (x y z) : P.B x (y+z) = P.B x y + P.B x z := by
  simpa only [one_smul,one_mul] using P.second 1 x y z

/-- Make the new vector singular without changing its coefficient on x. -/
theorem adjust (ux : P.Singular x) (uy : P.Singular y)
    (xy : P.B x y = 1) (xz : P.B x z = 0) (yz : P.B y z = 0) :
    ∃ t : R, P.Singular (t • y + (x + z)) := by
  have step : P.B y (x+z) = P.eps := by
    rw [P.sum_right,yz,add_zero,P.reverse,xy,map_one,mul_one]
  cases q : P.quad with
  | true =>
    obtain ⟨_,eps,Q⟩ := P.quadratic q
    have u := Q 1 x z
    rw [one_smul,ux.2 q,xz,mul_zero,mul_zero,add_zero,add_zero] at u
    have v := Q (-P.Q z) y (x+z)
    rw [u,uy.2 q,mul_zero,zero_add,step,eps,mul_one,add_neg_cancel] at v
    exact ⟨-P.Q z,by rw [P.diag q,v,add_zero],fun _ => v⟩
  | false =>
    rcases P.bilinear q with alt|⟨eps,nontrivial⟩
    · exact ⟨0,alt _,fun h => by rw [q] at h; contradiction⟩
    have fixed : P.σ (-(P.B z z)) = -(P.B z z) := by
      have hz := P.reverse z z
      rw [eps,one_mul] at hz
      rw [map_neg,← hz]
    obtain ⟨t,ht⟩ := P.trace_onto nontrivial _ fixed
    refine ⟨t,?_,fun h => by rw [q] at h; contradiction⟩
    have a := P.perp xz
    have b := P.perp yz
    rw [P.first,P.second,uy.1,mul_zero,zero_add,step,eps,mul_one,P.second,
      P.sum_left,xy,b,add_zero,mul_one,P.sum_left,P.sum_right,P.sum_right,
      ux.1,xz,a,zero_add,zero_add,zero_add,← add_assoc,add_comm (P.σ t),ht,neg_add_cancel]

end Polar

variable {P : Polar R (128+e)}

theorem Frame.outside (D : Frame P) {k : Fin (128+e)} (bound : 128 ≤ k.val) :
    ∃ t : R, NullPair P 1
      (t • unit (negPos e 0) + (unit (pos e 0) + unit k)) := by
  obtain ⟨u,w⟩ := outside_pair bound 0
  have ortho : P.B (unit (pos e 0)) (unit k) = 0 := by
    rw [D.left,Pairing.unit_ne w.symm]
  obtain ⟨t,s⟩ := P.adjust (D.xzero 0) (D.yzero 0)
    (by rw [D.left,Pairing.unit_eq]) ortho
    (by rw [D.right,Pairing.unit_ne u.symm,mul_zero])
  refine ⟨t,s,?_,k,(outside_pair bound 1).1,?_⟩
  · have hz : P.B (unit (pos e 1)) (unit k) = 0 := by
      rw [D.left,Pairing.unit_ne (outside_pair bound 1).2.symm]
    have ne : (0 : Fin 64) ≠ 1 := by decide
    rw [P.second,(D.right_pair ne).orth,P.sum_right,(D.left_pair ne).orth,hz,
      mul_zero,add_zero,add_zero]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pairing.unit_ne w,
    Pairing.unit_ne u,Pairing.unit_eq,mul_zero,zero_add]
  exact one_ne_zero

end

section
variable {P : Polar R (128+e)} {i j : Fin 64} {x y z : Vec R (128+e)}

/-! ## Coordinates on a totally singular two-dimensional subspace -/

/-- Parametrize a two-dimensional subspace with its first vector fixed. -/
def plane (j : Fin 64) (x : Vec R (128+e)) : (R × R) →ₗ[R] Vec R (128+e) where
  toFun a := a.1 • x + a.2 • unit (pos e j)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul,add_add_add_comm]
  map_smul' s a := by simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,
    smul_eq_mul,RingHom.id_apply]

theorem plane_apply (j : Fin 64) (x : Vec R (128+e)) (a : R × R) :
    plane j x a = a.1 • x + a.2 • unit (pos e j) := rfl

theorem NullPair.independent (h : NullPair P j x) : Function.Injective (plane j x) := by
  obtain ⟨k,ne,live⟩ := h.apart
  intro a b eq
  have fst := congrFun eq k
  simp only [plane_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pairing.unit_ne ne,mul_zero,add_zero] at fst
  have f := mul_right_cancel₀ live fst
  have snd := congrFun eq (pos e j)
  simp only [plane_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pairing.unit_eq,mul_one,f,add_right_inj] at snd
  exact Prod.ext f snd

theorem Polar.smul_left (P : Polar R r) (s : R) (x y) :
    P.B (s • x) y = P.σ s * P.B x y := by
  simpa only [add_zero,P.zero] using P.first s x 0 y

theorem Polar.smul_right (P : Polar R r) (s : R) (x y) :
    P.B x (s • y) = s * P.B x y := by
  simpa only [add_zero,P.zero_right] using P.second s x y 0

theorem NullPair.pair (h : NullPair P j x) (D : Frame P) (a b) :
    P.B (plane j x a) (plane j x b) = 0 := by
  rw [plane_apply,plane_apply,P.first,P.smul_left,P.second,P.smul_right,P.second,
    P.smul_right,h.singular.1,h.orth,P.perp h.orth,(D.xzero j).1]
  simp only [mul_zero,add_zero]

theorem NullPair.value (h : NullPair P j x) (D : Frame P) (q : P.quad = true) (a) :
    P.Q (plane j x a) = 0 := by
  have val := (P.quadratic q).2.2
  rw [plane_apply,val,P.smul_right,P.perp h.orth,h.singular.2 q,mul_zero,mul_zero,
    mul_zero,add_zero,add_zero]
  have e := val a.2 (unit (pos _ j)) 0
  simpa only [add_zero,P.qzero q,D.qleft q,P.zero_right,mul_zero] using e

end

section

/-! ## Using Witt extension on the two singular planes -/

namespace Polar

variable (P : Polar R r)

def Preserves (g : Vec R r ≃ₗ[R] Vec R r) :=
  (∀ x y, P.B (g x) (g y) = P.B x y) ∧
  (P.quad = true → ∀ x, P.Q (g x) = P.Q x)

/-- The specialization of A.14 to two planes in a nonsingular space.
The two embeddings parametrize the source and target of the isometry
by the same domain. Both radical intersections are zero. -/
def PlaneExtension :=
  ∀ f g : (R × R) →ₗ[R] Vec R r, Function.Injective f → Function.Injective g →
    (∀ x y, P.B (f x) (f y) = P.B (g x) (g y)) →
    (P.quad = true → ∀ x, P.Q (f x) = P.Q (g x)) →
    ∃ a, P.Preserves a ∧ ∀ x, a (f x) = g x

/-- The action of the full isometry group in the chosen basis. -/
structure Full (X : Fin n → Mat R r) : Prop where
  pair : ∀ g x y, P.B (mv (X g) x) (mv (X g) y) = P.B x y
  value : P.quad = true → ∀ g x, P.Q (mv (X g) x) = P.Q x
  realize : ∀ a, P.Preserves a → ∃ g, ∀ x, mv (X g) x = a x

end Polar

variable {P : Polar R (128+e)} {j : Fin 64} {x y : Vec R (128+e)}

theorem Frame.move (D : Frame P) (full : P.Full X) (witt : P.PlaneExtension)
    (p : NullPair P j x) (q : NullPair P j y) :
    ∃ g, Anchored X g ∧ mv (X g) x = y := by
  obtain ⟨a,ok,h⟩ := witt _ _ p.independent q.independent
    (fun u v => (p.pair D u v).trans (q.pair D u v).symm)
    (fun flag u => (p.value D flag u).trans (q.value D flag u).symm)
  obtain ⟨g,act⟩ := full.realize a ok
  refine ⟨g,⟨j,?_⟩,?_⟩
  · rw [act]
    simpa only [plane_apply,zero_smul,one_smul,zero_add] using h (0,1)
  rw [act]
  simpa only [plane_apply,one_smul,zero_smul,add_zero] using h (1,0)

end

section
variable {P : Polar R (128+e)}

/-! ## The singular vectors span, with a common fixed axis for each move -/

theorem unmix {W : Vec R r → Prop} (h : Restriction.Subspace W) {x y} {s : R}
    (a : W x) (b : W (s • x + y)) : W y := by
  have e := h.add (-s) a b
  change W ((-s) • x + (s • x + y)) at e
  rw [neg_smul,neg_add_cancel_left] at e
  exact e

theorem Frame.spans (D : Frame P) (W : Vec R (128+e) → Prop)
    (sub : Restriction.Subspace W) (keep : ∀ j x, NullPair P j x → W x) (z) : W z := by
  have left (i) : W (unit (pos e i)) := by
    obtain ⟨j,ne⟩ := Constituent.another (by decide) i
    exact keep j _ (D.left_pair ne.symm)
  have right (i) : W (unit (negPos e i)) := by
    obtain ⟨j,ne⟩ := Constituent.another (by decide) i
    exact keep j _ (D.right_pair ne.symm)
  apply spanned sub _ z
  intro k
  rcases index_cases k with ⟨i,rfl⟩|⟨i,rfl⟩|bound
  · exact left i
  · exact right i
  obtain ⟨t,p⟩ := D.outside bound
  have add := unmix sub (right 0) (keep 1 _ p)
  exact unmix sub (s:=1) (left 0) (by rw [one_smul]; exact add)

theorem Frame.columns (D : Frame P) (full : P.Full X) (witt : P.PlaneExtension) :
    Columns X := by
  intro W sub have_axis
  apply D.spans W sub
  intro j x p
  obtain ⟨i,ne⟩ := Constituent.another (by decide) j
  obtain ⟨g,a,eq⟩ := D.move full witt (D.left_pair ne) p
  rw [← eq]
  exact have_axis _ a i

theorem Frame.rows (D : Frame P) (full : P.Full X) (witt : P.PlaneExtension)
    (rep : Rep G X) : Rows G X := by
  intro v vanish
  apply P.kernel
  have null : Restriction.Subspace (fun x => P.B x v = 0) := by
    refine ⟨P.zero v,fun h a => (funext h) ▸ a,?_⟩
    intro x y t a b
    change P.B (t • x + y) v = 0
    rw [P.first,a,b,mul_zero,add_zero]
  apply D.spans _ null
  intro j x p
  obtain ⟨i,ne⟩ := Constituent.another (by decide) j
  obtain ⟨g,a,eq⟩ := D.move full witt (D.right_pair ne) p
  have b := full.pair g (unit (negPos e i)) (mv (X (G.inv g)) v)
  rw [eq,funext (rep.cancel g _),D.right,vanish g a,mul_zero] at b
  exact b

/-- The linear or form case of the natural group. -/
inductive Action (G : FinGroup n) (X : Fin n → Mat R (128+e)) : Prop where
  | linear (full : BlockReader.Full G X) : Action G X
  | form {P : Polar R (128+e)} (D : Frame P) (full : P.Full X) (witt : P.PlaneExtension) :
      Action G X

theorem Action.spans (h : Action G X) (p : Rep G X) : Columns X ∧ Rows G X := by
  cases h with
  | linear full => exact linear_spans full
  | form D full witt => exact ⟨D.columns full witt,D.rows full witt p⟩

end

end SWP.ClassicalGeometry
