import SWP.S08OrbitComparisons.Assembly.NamesOne

/-! # The first changed segment induces the formal block letter -/

namespace SWP.Names
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.WordMerge (DegreeZero)
variable {a b c d e f h k l m n p r s t u v C Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {i j : Fin p} {w z : SignedWord b} {g : Fin m}
variable {D : Code m p b} {σ : Cycle p} {X : Model T p} {F : Model T p → Vec m p}
open SWP.EdgeRead (target target_one target_mul frame_mul)
open SWP.OrbitPull (Node)
variable {H₀ : Fin n → Prop} {A : FinGroup a} {P : FinGroup r} {ψ : Fin n → Fin a}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ}

section

def variant (G : FinGroup n) (h a : Fin n) (l : Nat) :=
  G.mul a (gp G h (l-1))

theorem factor (G : FinGroup n) (h a) (pos : 0 < l) :
    variant G h a l = G.mul (Erase.ratio G a h) (gp G h l) := by
  cases l with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ l =>
    rw [variant,Erase.ratio,Erase.front,G.mul_assoc,← G.mul_assoc (G.inv h),
      G.inv_mul,G.one_mul]
    rfl

def responseAt (T : FinGroup m) (σ : Cycle p) (f : Fin p → Fin m → Fin m)
    (Q : Vec m p) (i : Fin p) := T.mul (Q i) (f i (Q (σ.next i)))

def Outside (u : Fin p → Fin d) (j) := ∀ i, j ≠ u i

structure Response (o : Node G H₀ A ψ P θ) (σ : Cycle p) (u : Fin p → Fin o.b)
    (h : Fin n) (v : Vec o.d p → Fin n) (f : Fin p → Fin o.d → Fin o.d) : Prop where
  member : ∀ Q, H₀ (Erase.ratio G (v Q) h)
  inside : ∀ Q i, o.π (u i) (Erase.ratio G (v Q) h) = responseAt o.T σ f Q i
  outside : ∀ Q j, Outside u j → o.π j (Erase.ratio G (v Q) h) = o.T.one
  unit : ∀ i, f i o.T.one = o.T.one

structure Represents (o : Node G H₀ A ψ P θ) (σ : Cycle p) (u : Fin p → Fin o.b)
    (X : Model o.T p) (h : Fin n) (v : Vec o.d p → Fin n) (l : Nat) : Prop where
  on : ∀ Q i, target o.F (variant G h (v Q) l) (u i) = u i ∧
    ∀ z, action o (variant G h (v Q) l) (u i) z = conjugate o.T (block X σ i Q) z
  off : ∀ Q j, Outside u j →
    target o.F (variant G h (v Q) l) j = target o.F (gp G h l) j ∧
    ∀ z, action o (variant G h (v Q) l) j z = action o (gp G h l) j z

variable {u₀ : Fin p → Fin o.b} {v₀ : Vec o.d p → Fin n} {h₀ : Fin n}
  {f₀ : Fin p → Fin o.d → Fin o.d}

theorem represent (r : Response o σ u₀ h₀ v₀ f₀) (pos : 0 < l)
    {b : Vec o.d p} (d : Default o (gp G h₀ l) u₀ b) :
    Represents o σ u₀ ⟨b,f₀,r.unit⟩ h₀ v₀ l := by
  constructor
  · intro Q i
    rw [factor G _ _ pos,target_mul,fixes o (r.member Q)]
    refine ⟨(d i).1,?_⟩
    intro z
    have e : action o (G.mul (Erase.ratio G (v₀ Q) h₀) (gp G h₀ l)) (u₀ i) z =
        conjugate o.T (o.π (u₀ i) (Erase.ratio G (v₀ Q) h₀)) (action o (gp G h₀ l) (u₀ i) z) := by
      unfold action
      rw [frame_mul o.wreath,fixes o (r.member Q)]
      exact base_frame o (r.member Q) _ _
    rw [e,r.inside,(d i).2,← conjugate_mul]
    rfl
  intro Q j hj
  rw [factor G _ _ pos,target_mul,fixes o (r.member Q)]
  refine ⟨rfl,?_⟩
  intro z
  unfold action
  rw [frame_mul o.wreath,fixes o (r.member Q)]
  exact (base_frame o (r.member Q) _ _).trans (by rw [r.outside Q j hj,conjugate_one])

theorem block_action (r : Response o σ u₀ h₀ v₀ f₀)
    {z : Fin k → Fin o.d → Fin o.d} (cover : Outer.Covers o.T z)
    (pos : 0 < p) (turn : ∀ i, target o.F (gp G h₀ p) (u₀ i) = u₀ i) :
    ∃ s, 0 < p*s ∧ p*s ≤ p*k ∧ ∃ b, Default o (gp G h₀ (p*s)) u₀ b ∧
      Represents o σ u₀ ⟨b,f₀,r.unit⟩ h₀ v₀ (p*s) := by
  obtain ⟨s,ps,le,b,d,_⟩ := default_action turn cover
  exact ⟨s,Nat.mul_pos pos ps,Nat.mul_le_mul_left _ le,b,d,represent r (Nat.mul_pos pos ps) d⟩

end

section
variable {u₀ : Fin p → Fin o.b} {v₀ : Vec o.d p → Fin n} {h₀ : Fin n}
  {f₀ : Fin p → Fin o.d → Fin o.d} {X₀ : Model o.T p}

/-! ## Reading formal signed names on the actual axis -/

structure At (o : Node G H₀ A ψ P θ) (g : Fin n) (j : Fin o.b) (a : Fin o.d) : Prop where
  point : target o.F g j = j
  act : ∀ z, action o g j z = conjugate o.T a z

variable {g₀ g₁ : Fin n} {i₀ : Fin o.b} {x₀ x₁ : Fin o.d}

theorem At.one (o : Node G H₀ A ψ P θ) (i) : At o G.one i o.T.one :=
  ⟨target_one _ _,fun z => (o.wreath.one _ _).trans (conjugate_one _ z).symm⟩

theorem At.mul (a : At o g₀ i₀ x₀) (b : At o g₁ i₀ x₁) :
    At o (G.mul g₀ g₁) i₀ (o.T.mul x₀ x₁) := by
  refine ⟨by rw [target_mul,a.point,b.point],?_⟩
  intro z
  have e : action o (G.mul g₀ g₁) i₀ z = action o g₀ i₀ (action o g₁ i₀ z) := by
    unfold action
    rw [frame_mul o.wreath,a.point]
  rw [e,a.act,b.act,conjugate_mul]

theorem At.inv (a : At o g₀ i₀ x₀) : At o (G.inv g₀) i₀ (o.T.inv x₀) := by
  have e : target o.F (G.inv g₀) i₀ = i₀ := by
    have b := target_mul o.F g₀ (G.inv g₀) i₀
    rw [G.mul_inv,target_one,a.point] at b
    exact b.symm
  refine ⟨e,?_⟩
  intro z
  have h : action o g₀ i₀ (action o (G.inv g₀) i₀ z) = z := by
    have b := frame_mul o.wreath g₀ (G.inv g₀) i₀ z
    rw [G.mul_inv,a.point] at b
    exact b.symm.trans (o.wreath.one _ _)
  rw [a.act] at h
  have b := congrArg (conjugate o.T (o.T.inv x₀)) h
  rw [← conjugate_mul,o.T.inv_mul,conjugate_one] at b
  exact b

def blocks (G : FinGroup n) (h : Fin n) (v : Vec m p → Fin n)
    (l : Nat) (D : Code m p b) (z) := variant G h (v (D.row z)) l

theorem Represents.atom (r : Represents o σ u₀ X₀ h₀ v₀ l) (D : Code o.d p b) (i z) :
    At o (blocks G h₀ v₀ l D z) (u₀ i) (letters X₀ σ D i z) :=
  ⟨(r.on _ i).1,(r.on _ i).2⟩

theorem Represents.signed (r : Represents o σ u₀ X₀ h₀ v₀ l) (D : Code o.d p b) (i w) :
    At o (evalWord G (blocks G h₀ v₀ l D) w) (u₀ i) (evalWord o.T (letters X₀ σ D i) w) := by
  induction w with
  | nil => exact At.one _ _
  | cons t w ih =>
    obtain ⟨j,d⟩ := t
    cases d with
    | false => exact (r.atom D i j).inv.mul ih
    | true => exact (r.atom D i j).mul ih

theorem Represents.positive (r : Represents o σ u₀ X₀ h₀ v₀ l) (D : Code o.d p b) (i w) :
    At o (evalPositive G (blocks G h₀ v₀ l D) w) (u₀ i)
      (evalPositive o.T (letters X₀ σ D i) w) := by
  induction w with
  | nil => exact At.one _ _
  | cons t w ih => exact (r.atom D i t).mul ih

end

section
variable {u₀ : Fin p → Fin o.b} {v₀ : Vec o.d p → Fin n} {h₀ : Fin n}
  {f₀ : Fin p → Fin o.d → Fin o.d} {X₀ : Model o.T p}

/-! ## Off the chosen cycle a positive product follows the reference -/

structure SameAt (o : Node G H₀ A ψ P θ) (g h : Fin n) (j : Fin o.b) : Prop where
  point : target o.F g j = target o.F h j
  act : ∀ z, action o g j z = action o h j z

theorem SameAt.refl (o : Node G H₀ A ψ P θ) (g i) : SameAt o g g i := ⟨rfl,fun _ => rfl⟩

theorem SameAt.mul {i : Fin o.b} {g h k l : Fin n}
    (a : SameAt o g h i) (b : SameAt o k l (target o.F h i)) :
    SameAt o (G.mul g k) (G.mul h l) i := by
  refine ⟨by rw [target_mul,target_mul,a.point,b.point],?_⟩
  intro z
  unfold action
  rw [frame_mul o.wreath,frame_mul o.wreath,a.point]
  exact (a.act _).trans (congrArg (action o h i) (b.act z))

theorem SameAt.diff {i : Fin o.b} {g h : Fin n} (a : SameAt o g h i) :
    At o (Erase.ratio G g h) i o.T.one := by
  have e := a.mul (SameAt.refl o (G.inv h) (target o.F h i))
  rw [G.mul_inv] at e
  exact ⟨e.point.trans (target_one _ _),fun z => (e.act z).trans ((At.one o i).act z)⟩

theorem default_outside {g : Fin n} {v : Vec o.d p} (d : Default o g u₀ v)
    {j} (h : Outside u₀ j) : Outside u₀ (target o.F g j) := by
  intro i e
  exact h i (EdgeRead.target_perm o.F g _ _ (e.trans (d i).1.symm))

theorem Represents.outside (r : Represents o σ u₀ X₀ h₀ v₀ l)
    {v} (d : Default o (gp G h₀ l) u₀ v) (D : Code o.d p b)
    {j} (h : Outside u₀ j) (w : PositiveWord b) :
    SameAt o (evalPositive G (blocks G h₀ v₀ l D) w) (gp G (gp G h₀ l) w.length) j := by
  induction w generalizing j with
  | nil => exact SameAt.refl _ _ _
  | cons t w ih =>
    rw [evalPositive,List.length_cons,Erase.front]
    have e := r.off (D.row t) j h
    exact SameAt.mul ⟨e.1,e.2⟩ (ih (default_outside d h))

/-! ## One signed tuple name for all admissible block responses -/

theorem accepted {Y : Fin c → Fin o.d} (data : Mixed.Data o.T Y C)
    (σ : Cycle p) (D : Code o.d p b) (Q : Vec o.d p)
    {z : Fin k → Fin o.d → Fin o.d} (cover : Outer.Covers o.T z) (pos : 0 < p) :
    ∃ s, 0 < p*s ∧ p*s ≤ p*k ∧ ∃ w : SignedWord b, w.length ≤ cost C p ∧ DegreeZero w ∧
      ∀ u h v f, Response o σ u h v f →
      (∀ i, target o.F (gp G h p) (u i) = u i) →
        ∀ i, At o (evalWord G (blocks G h v (p*s) D) w) (u i) (Q i) := by
  obtain ⟨w,len,zero,univ⟩ := tuple data σ D Q
  obtain ⟨s,ps,le,ex⟩ := Erase.exponent cover
  refine ⟨s,Nat.mul_pos pos ps,Nat.mul_le_mul_left _ le,w,len,zero,?_⟩
  intro u h v f r turn i
  obtain ⟨b,d,_⟩ := default_at turn ex
  have rep := represent r (Nat.mul_pos pos ps) d
  have a := rep.signed D i w
  rw [univ] at a
  exact a

end

end SWP.Names
