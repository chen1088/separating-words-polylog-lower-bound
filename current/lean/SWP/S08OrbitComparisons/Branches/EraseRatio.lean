import SWP.S08OrbitComparisons.Branches.TailRead

/-! # The signed correction and its bounded remainder -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Affine (gp gp_one gp_add gp_mul)
variable {a b c d e h k l m n p q r s t u v H L M N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {Ω Θ : Type} {i : Int}
  {x y : Fin d} {P : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
open SWP.Prepare (combine blank Script)
open SWP.ControlGate (Board Place Values)
variable {Γ : Board O q N}
variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}
variable {F : Ω → Boundary.Table d a}
variable {place : Place O T}
variable {u₀ u₁ v₂ d₀ d₁ : Fin n} {W : Fin c → Fin n}

def ratio (G : FinGroup n) (x y : Fin n) := G.mul x (G.inv y)

def init (G : FinGroup n) (u k v : Fin n) := G.mul (G.mul u k) v

def first (G : FinGroup n) (u k v : Fin n) :=
  G.mul (G.inv (init G u k v)) (init G v k v)

def tail (G : FinGroup n) (d₀ d₁ : Fin n) (l : Nat) :=
  ratio G (gp G d₀ l) (gp G d₁ l)

def correction (G : FinGroup n) (u k v d₀ d₁ : Fin n) (l : Nat) :=
  G.mul (first G u k v) (tail G d₀ d₁ l)

theorem extend (G : FinGroup n) (u v w y : Fin n) :
    ratio G (G.mul u w) (G.mul v y) =
      G.mul (ratio G u v) (conjugate G v (ratio G w y)) := by
  unfold ratio conjugate
  rw [inv_mul_rev,G.mul_assoc,G.mul_assoc,← G.mul_assoc (G.inv v),← G.mul_assoc (G.inv v),G.inv_mul,
    G.one_mul,G.mul_assoc]

theorem equal (G : FinGroup n) (x) : ratio G x x = G.one := G.mul_inv _

theorem six (G : FinGroup n) (u k v) :
    first G u k v = G.mul (G.mul (G.inv v) (G.mul (G.inv k) (G.inv u)))
      (G.mul (G.mul v k) v) := by
  unfold first init
  rw [inv_mul_rev,inv_mul_rev]

theorem erase (G : FinGroup n) (u k v d₀ d₁ l) :
    G.mul (init G u k v) (G.mul (correction G u k v d₀ d₁ l) (gp G d₁ l)) =
      G.mul (init G v k v) (gp G d₀ l) := by
  unfold correction first tail ratio
  rw [G.mul_assoc,G.mul_assoc _ (G.inv _),G.inv_mul,G.mul_one,← G.mul_assoc,
    ← G.mul_assoc,G.mul_inv,G.one_mul]

theorem split (G : FinGroup n) (d₀ d₁ h m t) :
    tail G d₀ d₁ (h*m+t) =
      G.mul (G.mul (gp G (gp G d₀ h) m) (tail G d₀ d₁ t))
        (G.inv (gp G (gp G d₁ h) m)) := by
  unfold tail ratio
  rw [gp_add,gp_add,gp_mul,gp_mul,inv_mul_rev,G.mul_assoc,G.mul_assoc,
    G.mul_assoc]

section
variable {π : Fin n → Fin m} {H₀ : Fin n → Prop} {β : Fin m}

/-! ## Taking powers of an inner return at one projected coordinate -/

structure Point (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (π : Fin n → Fin m) : Prop where
  group : FiniteSubgroup G H
  normal : CoreNormal G H
  mul : ∀ x y, H x → H y → π (G.mul x y) = T.mul (π x) (π y)

def Inner (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin n → Fin m) (b : Fin n) (β : Fin m) :=
  ∀ z, H z → π (conjugate G b z) = conjugate T β (π z)

theorem Point.one (p : Point G H₀ T π) : π G.one = T.one := by
  have e := p.mul G.one G.one p.group.1 p.group.1
  rw [G.mul_one] at e
  apply cancel_left T (x:=π G.one)
  exact e.symm.trans (T.mul_one _).symm

theorem Point.inv (p : Point G H₀ T π) (hz : H₀ z) :
    π (G.inv z) = T.inv (π z) := by
  apply cancel_left T (x:=π z)
  rw [← p.mul z _ hz (p.group.2.2 _ hz),G.mul_inv,p.one,T.mul_inv]

theorem Point.conj (p : Point G H₀ T π) (hg : H₀ g) : Inner G H₀ T π g (π g) := by
  intro z hz
  unfold conjugate
  rw [p.mul _ _ (p.group.2.1 _ _ hg hz) (p.group.2.2 _ hg),p.inv hg,p.mul _ _ hg hz]

theorem front (G : FinGroup n) (g m) :
    gp G g (m+1) = G.mul g (gp G g m) := by
  rw [Nat.add_comm,gp_add,gp_one]

def sandwich (G : FinGroup n) (u v z : Fin n) (m) :=
  G.mul (G.mul (gp G u m) z) (G.inv (gp G v m))

theorem start (G : FinGroup n) (u v z) : sandwich G u v z 0 = z := by
  unfold sandwich
  rw [gp,gp,inv_one,G.one_mul,G.mul_one]

theorem plus (G : FinGroup n) (u v z m) :
    sandwich G u v z (m+1) =
      G.mul (ratio G u v) (conjugate G v (sandwich G u v z m)) := by
  unfold sandwich
  rw [front,front,G.mul_assoc (u)]
  exact extend _ _ _ _ _

theorem Point.sandwich (p : Point G H₀ T π) (hz : H₀ z) (hy : H₀ (ratio G u₀ u₁))
    (inner : Inner G H₀ T π u₁ β) (m) :
    H₀ (Erase.sandwich G u₀ u₁ z m) ∧
      π (Erase.sandwich G u₀ u₁ z m) =
        Erase.sandwich T (T.mul (π (ratio G u₀ u₁)) β) β (π z) m := by
  induction m with
  | zero => rw [start,start]; exact ⟨hz,rfl⟩
  | succ m ih =>
    rw [plus,plus]
    have h := (p.normal u₁ _).mpr ih.1
    refine ⟨p.group.2.1 _ _ hy h,?_⟩
    have e (z) : ratio T (T.mul z β) β = z := by
      unfold ratio
      rw [T.mul_assoc,T.mul_inv,T.mul_one]
    rw [p.mul _ _ hy h,inner _ ih.1,ih.2,e]

theorem Point.reduce (p : Point G H₀ T π) (a : H₀ (tail G d₀ d₁ h))
    (b : H₀ (tail G d₀ d₁ t)) (inner : Inner G H₀ T π (gp G d₁ h) β)
    (e : l = h*k+t) :
    H₀ (tail G d₀ d₁ l) ∧
      π (tail G d₀ d₁ l) =
      Erase.sandwich T (T.mul (π (tail G d₀ d₁ h)) β) β (π (tail G d₀ d₁ t)) k := by
  rw [e,split]
  exact p.sandwich b a inner k

/-! ## Each changed slot inserts a transported inverse of the left change -/

def undo (G : FinGroup n) (u v : Fin n) := ratio G v u

theorem undo_left (G : FinGroup n) (x v) : undo G (G.mul x v) v = G.inv x := by
  unfold undo ratio
  rw [inv_mul_rev,← G.mul_assoc,G.mul_inv,G.one_mul]

theorem factor (G : FinGroup n) (u k v) :
    first G u k v = conjugate G (G.inv (init G v k v)) (undo G u v) := by
  have e : G.mul (undo G u v) (init G u k v) = init G v k v := by
    unfold undo ratio init
    rw [G.mul_assoc,G.mul_assoc,G.mul_assoc,← G.mul_assoc (G.inv u),G.inv_mul,G.one_mul]
  have a : G.mul (G.inv (init G v k v)) (undo G u v) = G.inv (init G u k v) := by
    apply cancel_right G (x:=init G u k v)
    rw [G.mul_assoc,e,G.inv_mul,G.inv_mul]
  unfold conjugate first
  rw [a,inv_inv]

theorem Point.first_mem (p : Point G H₀ T π) (h : H₀ (undo G u₀ v₂)) (k) :
    H₀ (first G u₀ k v₂) := by
  rw [factor]
  exact (p.normal _ _).mpr h

def base (v : Fin n) (W : Fin 3 → Fin n) (i : Fin 3) :=
  if i = left then v else W i

def delta (G : FinGroup n) (W : Fin 3 → Fin n) (w : PositiveWord 3) :=
  ratio G (evalPositive G (base (W plain) W) w) (evalPositive G W w)

theorem slot_value (G : FinGroup n) (W : Fin 3 → Fin n) (i : Fin 3) :
    ratio G (base (W plain) W i) (W i) =
      if i = left then undo G (W left) (W plain) else G.one := by
  unfold base
  by_cases e : i = left
  · rw [e,ite_eq_left rfl,ite_eq_left rfl]
    rfl
  rw [ite_eq_right e,ite_eq_right e,equal]

theorem next (G : FinGroup n) (W : Fin 3 → Fin n) (g i w) :
    conjugate G g (delta G W (i::w)) =
      G.mul (conjugate G g (ratio G (base (W plain) W i) (W i)))
        (conjugate G (G.mul g (W i)) (delta G W w)) := by
  unfold delta
  rw [evalPositive,evalPositive,extend,conjugate_product,conjugate_mul]

theorem Point.delta_mem {W : Fin 3 → Fin n} (p : Point G H₀ T π)
    (h : H₀ (undo G (W left) (W plain))) (w) : H₀ (delta G W w) := by
  induction w with
  | nil => rw [delta,evalPositive,evalPositive,equal]; exact p.group.1
  | cons i w ih =>
    rw [delta,evalPositive,evalPositive,extend,slot_value]
    exact p.group.2.1 _ _ (by
      by_cases e : i = left
      · rw [ite_eq_left e]; exact h
      rw [ite_eq_right e]; exact p.group.1) ((p.normal _ _).mpr ih)

theorem advance (G : FinGroup n) (x y k) :
    tail G x y (k+1) = G.mul (tail G x y k) (conjugate G (gp G y k) (ratio G x y)) :=
  extend G _ _ _ _

theorem Point.tail_mem (p : Point G H₀ T π) (h : H₀ (ratio G d₀ d₁)) (n) :
    H₀ (tail G d₀ d₁ n) := by
  induction n with
  | zero => rw [tail,gp,gp,equal]; exact p.group.1
  | succ t ih => rw [advance]; exact p.group.2.1 _ _ ih ((p.normal _ _).mpr h)

end

section
variable {π : Fin n → Fin m} {H₀ : Fin n → Prop} {β : Fin m}
variable {P₀ P₁ : Θ × Fin r → Prop} {F₀ F₁ : Θ × Fin r → Fin m}
open SWP.ControlGate (inverted transport)
open ControlGate (rev cost reverse)

/-! ## Closure of uniform scripts under signed products -/

theorem valid_join {w₀ w₁ : Script (l*N)} (a : R₀.Valid w₀) (b : R₀.Valid w₁) : R₀.Valid (w₀++w₁) :=
  fun t h => (List.mem_append.mp h).elim (a t) (b t)

theorem valid_reverse {u : Script (l*N)} (a : R₀.Valid u) : R₀.Valid (rev u) := by
  induction u with
  | nil => exact a
  | cons t w ih =>
    apply valid_join (ih (fun _ h => a _ (.tail _ h)))
    intro z h
    cases h with
    | head => exact a t (.head _)
    | tail _ p => exact (nomatch p)

theorem rewrite_values (a : R₀.Written L v₀)
    (h : ∀ θ x, Γ.top x → v₀ θ x = v₁ θ x) : R₀.Written L v₁ := by
  obtain ⟨w,v,b,e⟩ := a
  exact ⟨_,v,b,fun θ x hx => (e θ x hx).trans (h θ x hx)⟩

theorem shorter (a : R₀.Written L v₀) (le : L ≤ M) : R₀.Written M v₀ := by
  obtain ⟨w,v,b,e⟩ := a
  exact ⟨_,v,Nat.le_trans b le,e⟩

theorem idle (R : Plan Γ S U Θ l) (L) : R.Written L (fun _ => blank O) :=
  ⟨[],(fun _ h => nomatch h),Nat.zero_le _,fun _ _ _ => rfl⟩

theorem join (a : R₀.Written L v₀) (b : R₀.Written M v₁) :
    R₀.Written (L+M) (fun θ => combine O (v₀ θ) (v₁ θ)) := by
  obtain ⟨w,v,l,e⟩ := a
  obtain ⟨u,o,k,h⟩ := b
  refine ⟨w++u,valid_join v o,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add l k
  intro θ x hx
  dsimp only
  rw [combine,← e θ x hx,← h θ x hx]
  exact ControlGate.append _ _ _ _ _

theorem invert (a : R₀.Written L v₀) :
    R₀.Written L (fun θ => inverted O (v₀ θ)) := by
  obtain ⟨w,v,l,e⟩ := a
  refine ⟨rev w,valid_reverse v,by rw [cost]; exact l,?_⟩
  intro θ x hx
  dsimp only
  rw [inverted,← e θ x hx]
  exact reverse _ _ _ _

theorem conj (a : R₀.Written L v₀) (b : R₀.Written M v₁) :
    R₀.Written (L+M+L) (fun θ => transport O (v₀ θ) (v₁ θ)) :=
  join (join a b) (invert a)

end

section
variable {π : Fin n → Fin m} {H₀ : Fin n → Prop} {β : Fin m}
variable {P₀ P₁ : Θ × Fin r → Prop} {F₀ F₁ : Θ × Fin r → Fin m}
open SWP.ControlGate (inverted transport)

/-! ## Scalar outputs selected on a predicate of the circumstance and point -/

def Gives (R : Plan Γ S U Θ l) (place : Place O T) (L : Nat)
    (P : Θ × Fin r → Prop) (F : Θ × Fin r → Fin m) :=
  ∃ v, R.Written L v ∧ ∀ θ x, Γ.top x →
    (P (θ,x) ∧ v θ x = place.put x (F (θ,x))) ∨
    (¬P (θ,x) ∧ v θ x = (O x).A.one)

def Masks (R : Plan Γ S U Θ l) (place : Place O T) (Y : Fin a → Fin m)
    (L : Nat) (P : Θ × Fin r → Prop) := ∀ i, Gives R place L P (fun _ => Y i)

def Always (_ : Θ × Fin r) : Prop := True

theorem Gives.mono (a : Gives R₀ place L P₀ F₀) (b : L ≤ M) :
    Gives R₀ place M P₀ F₀ := by
  obtain ⟨v,w,h⟩ := a
  exact ⟨v,shorter w b,h⟩

theorem Gives.cases (a : Gives R₀ place L P₀ F₀) (θ) {x} (h : Γ.top x) :
    P₀ (θ,x) ∨ ¬P₀ (θ,x) := by
  obtain ⟨_,_,e⟩ := a
  exact (e θ x h).imp And.left And.left

theorem Gives.change (a : Gives R₀ place L P₀ F₀)
    (iff : ∀ ω, P₀ ω ↔ P₁ ω) (eq : ∀ ω, P₀ ω → F₀ ω = F₁ ω) :
    Gives R₀ place L P₁ F₁ := by
  obtain ⟨v,w,h⟩ := a
  refine ⟨v,w,?_⟩
  intro θ x top
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩
  · exact .inl ⟨(iff _).mp p,e.trans (congrArg _ (eq _ p))⟩
  exact .inr ⟨fun a => p ((iff _).mpr a),e⟩

theorem Gives.same (a : Gives R₀ place L P₀ F₀)
    (eq : ∀ ω, P₀ ω → F₀ ω = F₁ ω) : Gives R₀ place L P₀ F₁ :=
  a.change (fun _ => Iff.rfl) eq

theorem Gives.mul (a : Gives R₀ place L P₀ F₀) (b : Gives R₀ place M P₀ F₁) :
    Gives R₀ place (L+M) P₀ (fun t => T.mul (F₀ t) (F₁ t)) := by
  obtain ⟨v,w,h⟩ := a
  obtain ⟨u,s,q⟩ := b
  refine ⟨_,join w s,?_⟩
  intro θ x top
  dsimp only
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩ <;> rcases q θ x top with ⟨t,d⟩|⟨t,d⟩
  · exact .inl ⟨p,by rw [combine,e,d,place.mul]⟩
  · exact (t p).elim
  · exact (p t).elim
  exact .inr ⟨p,by rw [combine,e,d,(O x).A.one_mul]⟩

theorem Gives.inv (a : Gives R₀ place L P₀ F₀) :
    Gives R₀ place L P₀ (fun t => T.inv (F₀ t)) := by
  obtain ⟨v,w,h⟩ := a
  refine ⟨_,invert w,?_⟩
  intro θ x top
  dsimp only
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩
  · exact .inl ⟨p,by rw [inverted,e,place.inv]⟩
  exact .inr ⟨p,by rw [inverted,e,inv_one]⟩

theorem Gives.zero (a : Gives R₀ place L P₀ F₀) (n) :
    Gives R₀ place n P₀ (fun _ => T.one) := by
  refine ⟨_,idle _ _,?_⟩
  intro θ x top
  rcases a.cases θ top with h|h
  · exact .inl ⟨h,(place.one _).symm⟩
  exact .inr ⟨h,rfl⟩

end

end SWP.Erase
