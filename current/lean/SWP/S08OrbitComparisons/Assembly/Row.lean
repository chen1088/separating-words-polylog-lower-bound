import SWP.S07OrbitRouting.Routing.RowAccept

/-! # Positive replacement at one retained occurrence -/

namespace SWP.Row
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.AltInvert (Dictionary expand)
open SWP.EdgeRead (target target_perm frame frame_auto)
open SWP.Trials (Accept)
open SWP.Boundary (Stops)
open SWP.OrbitPull (Node)
open SWP.ExtraCalls (diff)
variable {a b d e f h k l m n p r s t u v K L R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {g x y z : Fin n} {i j : Fin d} {V : PositiveWord b}
variable {H₀ : Fin n → Prop} {A : FinGroup a} {P : FinGroup r} {ψ : Fin n → Fin a}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ}
open SWP.Batch.Sum (left right parts)
variable {F : Dictionary b t} {W : PositiveWord (t+b)} {α : Type} {Z : Fin t → α → PositiveWord b}
variable {α₀ : Type} {D : α₀ → Fin o.d} {B₀ : α₀ → Fin n} {i₀ j₀ : Fin o.b} {γ : Fin o.d → Fin o.d}

set_option genInjectivity false in
structure Slots (W : PositiveWord (t+b)) extends Stops W where
  suffix : Fin W.length → PositiveWord (t+b)
  actual_at : ∀ i, W = left i ++ (label i :: suffix i)

theorem slots (W : PositiveWord (t+b)) : Nonempty (Slots W) := by
  obtain ⟨s⟩ := Boundary.stops W
  obtain ⟨v,e⟩ := CosetWords.finite_selection (fun i u =>
    W = s.left i ++ (s.label i::u)) s.actual
  exact ⟨s,v,e⟩

def ref (F : Dictionary b t) (W : PositiveWord (t+b)) := expand (alphabet F) W

def localWord (Z : Fin t → α → PositiveWord b) (i : Fin (t+b)) (z : α) :=
  alphabet (fun j => Z j z) i

def offer (F : Dictionary b t) (Z : Fin t → α → PositiveWord b) (s : Slots W)
    (i : Fin W.length) (z : α) :=
  before F s.toStops i ++ (localWord Z (s.label i) z ++ ref F (s.suffix i))

theorem ref_at (F : Dictionary b t) (s : Slots W) (i) :
    ref F W = before F s.toStops i ++ (alphabet F (s.label i) ++ ref F (s.suffix i)) := by
  have a := congrArg (expand (alphabet F)) (s.actual_at i)
  rw [Prepare.expand_add,expand] at a
  exact a

theorem balanced (h : ∀ i z, ExtraCalls.Balanced (Z i z) (F i)) (s : Slots W) (i z) :
    ExtraCalls.Balanced (offer F Z s i z) (ref F W) := by
  rw [offer,ref_at F s i]
  refine Prepare.join (fun _ => rfl) (Prepare.join ?_ (fun _ => rfl))
  unfold localWord alphabet
  rcases parts (s.label i) with ⟨j,e⟩|⟨j,e⟩
  · rw [e,first,first]; exact h j z
  rw [e,last,last]; exact fun _ => rfl

def trialValue (G : FinGroup n) (S : Fin b → Fin n)
    (F : Dictionary b t) (Z : Fin t → α → PositiveWord b) (i) (z) := diff G S (Z i z) (F i)

def signal (G : FinGroup n) (S : Fin b → Fin n)
    (F : Dictionary b t) (Z : Fin t → α → PositiveWord b) (s : Slots W) (i) (z) :=
  diff G S (offer F Z s i z) (ref F W)

theorem unchanged (G : FinGroup n) (S : Fin b → Fin n) (V) : diff G S V V = G.one :=
  G.mul_inv _

theorem single (G : FinGroup n) (S : Fin b → Fin n) (F : Dictionary b t)
    (Z : Fin t → α → PositiveWord b) (s : Slots W) (i z) :
    signal G S F Z s i z = conjugate G (evalPositive G S (before F s.toStops i))
      (diff G S (localWord Z (s.label i) z) (alphabet F (s.label i))) := by
  rw [signal,offer,ref_at F s i,Prepare.difference,Prepare.difference,
    unchanged,unchanged,conjugate_identity,G.mul_one,G.one_mul]

theorem active (G : FinGroup n) (S : Fin b → Fin n) (F : Dictionary b t)
    (Z : Fin t → α → PositiveWord b) (s : Slots W) {i j} (e : s.label i = left b j) (z) :
    signal G S F Z s i z = conjugate G (evalPositive G S (before F s.toStops i))
      (trialValue G S F Z j z) := by
  rw [single,e,localWord,alphabet,alphabet,first,first]
  rfl

theorem inactive (G : FinGroup n) (S : Fin b → Fin n) (F : Dictionary b t)
    (Z : Fin t → α → PositiveWord b) (s : Slots W) {i j} (e : s.label i = right t j) (z) :
    signal G S F Z s i z = G.one := by
  rw [single,e,localWord,alphabet,alphabet,last,last,unchanged,conjugate_identity]

/-! ## A whole family in one orientation at a unique output point -/

def Silent (_o : Node G H₀ A ψ P θ) (v : α → Fin n) := ∀ z, ψ (v z) = A.one

structure Focus (o : Node G H₀ A ψ P θ) (D : α → Fin o.d)
    (v : α → Fin n) (i : Fin o.b) (a : Fin o.d → Fin o.d) : Prop where
  auto : Outer.Auto o.T a
  member : ∀ z, H₀ (v z)
  on : ∀ z, o.π i (v z) = a (D z)
  off : ∀ j, j ≠ i → ∀ z, o.π j (v z) = o.T.one

def Supplies (o : Node G H₀ A ψ P θ) (D : α → Fin o.d) (v : α → Fin n) (i : Fin o.b) :=
  ∃ a, Focus o D v i a

theorem auto_one {f : Fin m → Fin m} (h : Outer.Auto T f) : f T.one = T.one :=
  (show KernelTests.Hom T T f from h.mul).one

theorem auto_id (T : FinGroup m) : Outer.Auto T id :=
  ⟨fun _ _ => rfl,fun _ _ e => e,fun i => ⟨i,rfl⟩⟩

theorem compose {f g : Fin m → Fin m} (a : Outer.Auto T f) (b : Outer.Auto T g) :
    Outer.Auto T (fun x => f (g x)) := by
  constructor
  · intro x y
    rw [b.mul,a.mul]
  · exact fun x y e => b.inj _ _ (a.inj _ _ e)
  intro z
  obtain ⟨x,rfl⟩ := a.onto z
  obtain ⟨y,rfl⟩ := b.onto x
  exact ⟨y,rfl⟩

theorem visible (o : Node G H₀ A ψ P θ) (mem : H₀ x) (silent : ψ x = A.one) (i) :
    o.π i x = o.T.one := by
  have e := ((OrbitTests.action_kernel o.coord o.wreath o.law x).mp
    ((o.kernel x).mp silent)).2
  exact Names.implies o.coord.simple
    (fun z => (o.inner mem i z).symm.trans ((e i z).trans (conjugate_one _ z).symm))

theorem Focus.detects (f : Focus o D B₀ i₀ γ) {z} (h : D z ≠ o.T.one) :
    o.π i₀ (B₀ z) ≠ o.T.one := by
  rw [f.on]
  exact fun e => h (f.auto.inj _ _ (e.trans (auto_one f.auto).symm))

theorem Focus.unique (f : Focus o D B₀ i₀ γ) {a} (g : Focus o D B₀ j₀ a)
    {z} (h : D z ≠ o.T.one) : i₀ = j₀ := by
  by_cases e : i₀ = j₀
  · exact e
  exact (f.detects h (g.off _ e _)).elim

theorem Focus.transport (f : Focus o D B₀ i₀ γ) (h : target o.F g j₀ = i₀)
    {v : α₀ → Fin n} (eq : ∀ z, v z = conjugate G g (B₀ z)) :
    Focus o D v j₀ (fun x => frame o.F o.σ g j₀ (γ x)) := by
  refine ⟨compose (frame_auto o.wreath _ _) f.auto,?_,?_,?_⟩
  · intro z
    rw [eq]
    exact o.coord.normal.stable _ trivial _ (f.member z)
  · intro z
    rw [eq,EdgeRead.frame_eq o.law _ _ _ (f.member z),h,f.on]
  intro i ne z
  have e : target o.F g i ≠ i₀ := fun a => ne (target_perm o.F g _ _ (a.trans h.symm))
  rw [eq,EdgeRead.frame_eq o.law _ _ _ (f.member z),f.off _ e,
    auto_one (frame_auto o.wreath g i)]

theorem Silent.transport (h : Silent o B₀) (g : Fin n)
    {v : α₀ → Fin n} (eq : ∀ z, v z = conjugate G g (B₀ z)) : Silent o v := by
  intro z
  rw [eq,o.action.conj,h,conjugate_identity]

/-! ## From the positive isolation plan to a full family of probes and gates -/

theorem family {u : Fin p → Fin o.b} (j : Fin p) (D : α → Fin o.d) (v : α → Fin n)
    (eq : ∀ z, Isolate.Isolated o u (ReadingShift.singleton o.T j (D z)) (v z)) :
    Focus o D v (u j) id := by
  refine ⟨auto_id _,fun z => (eq z).member,?_,?_⟩
  · intro z
    rw [(eq z).on,ReadingShift.singleton,ite_eq_left rfl]; rfl
  intro i ne z
  rcases casesOf (fun k => i = u k) with ⟨k,e⟩|off
  · have h : k ≠ j := fun a => ne (e.trans (congrArg u a))
    rw [e,(eq z).on,ReadingShift.singleton,ite_eq_right h]
  exact (eq z).off i off

section
variable {D₀ : α → Fin o.d} {st : Slots W}

/-! ## The same concrete row covers every active orbit and is quiet on the other child -/

def Sound (o : Node G H₀ A ψ P θ) (D : α → Fin o.d) (f : Fin t → α → Fin n) :=
  ∀ k, Silent o (f k) ∨ ∃ i, Supplies o D (f k) i

structure Covers (o : Node G H₀ A ψ P θ) (D : α → Fin o.d)
    (f : Fin t → α → Fin n) : Prop where
  sound : Sound o D f
  all : ∀ i, ∃ k, Supplies o D (f k) i

theorem quiet (off : ∀ j, Silent o (trialValue G S F Z j)) (s : Slots W) (k) :
    Silent o (signal G S F Z s k) := by
  rcases parts (s.label k) with ⟨j,h⟩|⟨j,h⟩
  · exact (off j).transport _ (active G S F Z s h)
  intro z
  rw [inactive G S F Z s h,o.action.one]

theorem sound (good : Sound o D₀ (trialValue G S F Z)) (s : Slots W) :
    Sound o D₀ (signal G S F Z s) := by
  intro k
  rcases parts (s.label k) with ⟨j,h⟩|⟨j,h⟩
  · have eq := active G S F Z s h
    rcases good j with e|⟨i,γ,f⟩
    · exact .inl (e.transport _ eq)
    let g := evalPositive G S (before F s.toStops k)
    have a : target o.F g (o.F.act g i) = i := by
      rw [target,← o.F.mul,G.inv_mul,o.F.one]
    exact .inr ⟨_,_,f.transport a eq⟩
  left
  intro z
  rw [inactive G S F Z s h,o.action.one]

theorem cover (cross : Crosses K W) (s : Slots W) (size : o.b ≤ K)
    (nav : Navigates o.F S) (good : Sound o D₀ (trialValue G S F Z))
    (one : ∃ j i, Supplies o D₀ (trialValue G S F Z j) i) :
    Covers o D₀ (signal G S F Z s) := by
  refine ⟨sound good s,?_⟩
  intro i
  obtain ⟨j,y,γ,f⟩ := one
  obtain ⟨k,h,d⟩ := visits cross s.toStops F size nav i y j
  exact ⟨k,_,f.transport d (active G S F Z s h)⟩

end

section
variable {D₀ : α → Fin o.d} {st : Slots W}

/-! ## A polynomial menu of all tested powers, return times and target indices -/

set_option genInjectivity false in
structure Trial (h : Nat) where
  kind : Fin h
  power : Nat
  wait : Nat
  point : Nat

structure Menu (K : Nat) (R : Fin t → Trial h) : Prop where
  valid : ∀ j, 0 < (R j).power ∧ (R j).power ≤ K^2 ∧
    0 < (R j).wait ∧ (R j).wait ≤ K^10 ∧ (R j).point < K^2
  complete : ∀ (kind : Fin h) s l i, 0 < s → s ≤ K^2 → 0 < l → l ≤ K^10 → i < K^2 →
    ∃ j, R j = ⟨kind,s,l,i⟩

variable {tags : Fin t → Trial h} {f₀ : Fin t → α → Fin n}

def Equipped (o : Node G H₀ A ψ P θ) (D : α → Fin o.d) (f : Fin t → α → Fin n)
    (tags : Fin t → Trial h) (kind : Fin h) (g z : Fin n) (p e : Nat) :=
  ∀ j s l (i : Fin o.b), tags j = ⟨kind,s,l,i.val⟩ → p^e ∣ s →
    Accept o.F (gp G z l) (gp G g s) i i p → Supplies o D (f j) i

theorem available {kind : Fin h} (menu : Menu K tags) (big : 2 ≤ K) (size : o.b ≤ K^2)
    (pr : Periods.Prime p) (ord : PointOrder o.F g L) (dv : p^(e+1) ∣ L)
    (ret : ReturnBound o.F z K p) (supply : Equipped o D₀ f₀ tags kind g z p e) :
    ∃ j i, Supplies o D₀ (f₀ j) i := by
  obtain ⟨i,s,ps,hs,defn,l,pl,hl,a⟩ := live big size pr ord dv ret
  obtain ⟨j,r⟩ := menu.complete kind s l i.val ps hs pl hl (Nat.lt_of_lt_of_le i.isLt size)
  exact ⟨j,i,supply j s l i r defn a⟩

end

section
variable {D₀ : α → Fin o.d} {st : Slots W}

/-! ## 8.17. A fixed covering row before the concrete trial references are known -/

def degree (s e : Nat) := tourDegree (s+(2+(10+2))) e

structure Schedule (K s e : Nat) (tags : Fin t → Trial h) (W : PositiveWord (t+b)) :
    Prop where
  menu : Menu K tags
  ends : Ends W
  crosses : Crosses (K^2) W
  length : W.length ≤ K^degree s e

variable {tags : Fin t → Trial h}

theorem Schedule.covers (sched : Schedule K s e tags W) (st : Slots W)
    (big : 2 ≤ K) (size : o.b ≤ K^2) (nav : Navigates o.F S)
    (sound : Sound o D₀ (trialValue G S F Z))
    {kind : Fin h} (pr : Periods.Prime p) (ord : PointOrder o.F g L) (dv : p^(u+1) ∣ L)
    (ret : ReturnBound o.F z K p)
    (supply : Equipped o D₀ (trialValue G S F Z) tags kind g z p u) :
    Covers o D₀ (signal G S F Z st) :=
  cover sched.crosses st size nav sound (available sched.menu big size pr ord dv ret supply)

end

end SWP.Row
