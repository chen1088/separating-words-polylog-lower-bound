import SWP.S08OrbitComparisons.Branches.Prepare

/-! # Products and inverses on the same virtual alphabet -/

namespace SWP.ControlGate
open SWP.PositiveWalk SWP.Counting
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Top)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Token Script instruction compute answer Valid Mobile virtual combine
  blank Presents)
open SWP.SimpleQuotients (comm)
variable {a b c d e f h k l m n p q r s t u v w C H L M N : Nat} {G : FinGroup n} {T : FinGroup m}
  {steps : List Step} {O : Fin r → Orbit G steps} {Z : Keys O q} {x y : Fin r} {A : Fin q → Prop}
  {g : Fin n} {i j : Int} {req : Fin N → ∀ x, Fin (O x).m} {Y : Fin a → Fin m}

section
variable {w₀ w₁ : Script N}

def flip (t : Token N) : Token N := (t.1,t.2.1,!t.2.2)

def rev : Script N → Script N
  | [] => []
  | t::w => rev w ++ [flip t]

theorem cost (w : Script N) : (rev w).length = w.length := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [rev,List.length_append,ih]; rfl

theorem append (G : FinGroup n) (g) (f : Fin N → Fin n) (w v : Script N) :
    compute G g f (w++v) = G.mul (compute G g f w) (compute G g f v) := by
  induction w with
  | nil => exact (G.one_mul _).symm
  | cons t w ih =>
    change G.mul (instruction G g f t) (compute G g f (w++v)) = _
    rw [ih,compute,G.mul_assoc]

theorem reverse (G : FinGroup n) (g) (f : Fin N → Fin n) (w : Script N) :
    compute G g f (rev w) = G.inv (compute G g f w) := by
  induction w with
  | nil => exact (inv_one G).symm
  | cons t w ih =>
    rw [rev,append,ih,compute,compute,G.mul_one,compute,inv_mul_rev]
    apply congrArg (G.mul _)
    obtain ⟨u,j,b⟩ := t
    cases b with
    | false => exact (inv_inv G _).symm
    | true => rfl

theorem concat_valid (a : Valid Z A req H w₀) (b : Valid Z A req H w₁) :
    Valid Z A req H (w₀++w₁) := by
  intro t h
  exact (List.mem_append.mp h).elim (a t) (b t)

theorem reverse_valid (a : Valid Z A req H w₀) : Valid Z A req H (rev w₀) := by
  induction w₀ with
  | nil => exact a
  | cons t w ih =>
    apply concat_valid (ih (fun _ h => a _ (.tail _ h)))
    intro z h
    cases h with
    | head => exact a t (.head _)
    | tail _ p => exact (nomatch p)

end

section

/-! ## Signed programs evaluated simultaneously at all maximal constituents -/

abbrev Values (O : Fin r → Orbit G steps) := ∀ x, Fin (O x).m

set_option genInjectivity false in
structure Board (O : Fin r → Orbit G steps) (q N : Nat) where
  Z : Keys O q
  A : Fin q → Prop
  req : Fin N → Values O
  ref : Fin n
  span : Nat

def Board.top (Γ : Board O q N) (x) := Top Γ.Z Γ.A (Γ.Z.key x)

def Spell (Γ : Board O q N) (L : Nat) (f : Values O) :=
  ∃ w, Valid Γ.Z Γ.A Γ.req Γ.span w ∧ w.length ≤ L ∧
    ∀ x, Γ.top x → answer O Γ.req Γ.ref w x = f x

variable {Γ : Board O q N} {f₀ f₁ : Values O} {P P₀ P₁ : Fin r → Prop}

def inverted (O : Fin r → Orbit G steps) (f : Values O) : Values O :=
  fun x => (O x).A.inv (f x)

def transport (O : Fin r → Orbit G steps) (f g : Values O) : Values O :=
  fun x => conjugate (O x).A (f x) (g x)

theorem Spell.congr (p : Spell Γ L f₀) (h : ∀ x, Γ.top x → f₀ x = f₁ x) : Spell Γ L f₁ := by
  obtain ⟨w,v,l,e⟩ := p
  exact ⟨w,v,l,fun x a => (e x a).trans (h x a)⟩

theorem Spell.mono (p : Spell Γ L f₀) (h : L ≤ M) : Spell Γ M f₀ := by
  obtain ⟨w,v,l,e⟩ := p
  exact ⟨w,v,Nat.le_trans l h,e⟩

theorem Spell.one (Γ : Board O q N) (L) : Spell Γ L (blank O) :=
  ⟨[],(fun _ h => nomatch h),Nat.zero_le _,fun _ _ => rfl⟩

theorem Spell.mul (p : Spell Γ L f₀) (s : Spell Γ M f₁) :
    Spell Γ (L+M) (combine O f₀ f₁) := by
  obtain ⟨w,v,l,e⟩ := p
  obtain ⟨u,a,b,c⟩ := s
  refine ⟨w++u,concat_valid v a,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add l b
  intro x h
  rw [combine,← e _ h,← c _ h]
  exact append _ _ _ _ _

theorem Spell.inv (p : Spell Γ L f₀) : Spell Γ L (inverted O f₀) := by
  obtain ⟨w,v,l,e⟩ := p
  refine ⟨rev w,reverse_valid v,by rw [cost]; exact l,?_⟩
  intro x h
  rw [inverted,← e _ h]
  exact reverse _ _ _ _

theorem Spell.conj (p : Spell Γ L f₀) (s : Spell Γ M f₁) :
    Spell Γ (L+M+L) (transport O f₀ f₁) :=
  (p.mul s).mul p.inv

theorem Spell.atom {i : Fin N} (p : Mobile Γ.Z Γ.A Γ.req Γ.span i) (j : Int) :
    Spell Γ 1 (virtual O Γ.ref j (Γ.req i)) := by
  refine ⟨[(i,j,true)],?_,Nat.le_refl _,fun x _ => (O x).A.mul_one _⟩
  intro t h
  cases h with
  | head => exact p
  | tail _ h => exact (nomatch h)

end

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P P₀ P₁ : Fin r → Prop}

/-! ## Gating words under a common record condition -/

def Gated (Γ : Board O q N) (L : Nat) (P : Fin r → Prop) (f : Values O) :=
  ∃ y, Spell Γ L y ∧ ∀ x, Γ.top x →
    (P x ∧ y x = f x) ∨ (¬P x ∧ y x = (O x).A.one)

theorem Gated.mono (p : Gated Γ L P f₀) (le : L ≤ M) : Gated Γ M P f₀ := by
  obtain ⟨y,w,h⟩ := p
  exact ⟨y,w.mono le,h⟩

theorem Gated.change (p : Gated Γ L P f₀)
    (eq : ∀ x, Γ.top x → (P x ↔ P₀ x))
    (value : ∀ x, Γ.top x → P₀ x → f₀ x = f₁ x) : Gated Γ L P₀ f₁ := by
  obtain ⟨y,w,h⟩ := p
  refine ⟨y,w,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩
  · have q := (eq x a).mp t
    exact .inl ⟨q,e.trans (value x a q)⟩
  exact .inr ⟨fun v => t ((eq x a).mpr v),e⟩

theorem Gated.inv (p : Gated Γ L P f₀) : Gated Γ L P (inverted O f₀) := by
  obtain ⟨y,w,h⟩ := p
  refine ⟨_,w.inv,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩
  · exact .inl ⟨t,congrArg (O x).A.inv e⟩
  exact .inr ⟨t,(congrArg (O x).A.inv e).trans (inv_one _)⟩

theorem Gated.mul (p : Gated Γ L P f₀) (q : Gated Γ M P f₁) :
    Gated Γ (L+M) P (combine O f₀ f₁) := by
  obtain ⟨y,w,h⟩ := p
  obtain ⟨z,s,b⟩ := q
  refine ⟨_,w.mul s,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩ <;> rcases b _ a with ⟨u,f⟩ | ⟨u,f⟩
  · exact .inl ⟨t,by unfold combine; rw [e,f]⟩
  · exact (u t).elim
  · exact (t u).elim
  exact .inr ⟨t,by unfold combine; rw [e,f,(O x).A.one_mul]⟩

theorem Gated.conj (p : Gated Γ L P f₀) (s : Spell Γ M f₁) :
    Gated Γ (M+L+M) P (transport O f₁ f₀) := by
  obtain ⟨y,w,h⟩ := p
  refine ⟨_,s.conj w,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩
  · exact .inl ⟨t,congrArg (conjugate (O x).A _) e⟩
  exact .inr ⟨t,(congrArg (conjugate (O x).A _) e).trans (conjugate_identity _ _)⟩

theorem Gated.neg (p : Gated Γ L P f₀) (s : Spell Γ M f₀) :
    Gated Γ (M+L) (fun x => ¬P x) f₀ := by
  obtain ⟨y,w,h⟩ := p
  refine ⟨_,s.mul w.inv,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩
  · exact .inr ⟨fun no => no t,by unfold combine inverted; rw [e,(O x).A.mul_inv]⟩
  exact .inl ⟨t,by unfold combine inverted; rw [e,inv_one,(O x).A.mul_one]⟩

end

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P P₀ P₁ : Fin r → Prop}
variable {o : Orbit G steps} {z : Fin o.m}

/-! ## Scripts of transported probes stay in the orbit base product -/

def Based (o : Orbit G steps) (z : Fin o.m) := ∃ v, Presents o v z

theorem Based.one (o : Orbit G steps) : Based o o.A.one :=
  ⟨fun i => o.node.π i G.one,G.one,o.node.coord.normal.group.1,o.node.action.one,fun _ => rfl⟩

theorem Based.transport (h : Based o z) (g : Fin o.m) : Based o (conjugate o.A g z) := by
  obtain ⟨_,a,p,rfl,_⟩ := h
  obtain ⟨x,rfl⟩ := o.node.action.onto g
  exact ⟨fun i => o.node.π i (conjugate G x a),conjugate G x a,
    o.node.coord.normal.stable _ trivial _ p,o.node.action.conj _ _,fun _ => rfl⟩

end

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P P₀ P₁ : Fin r → Prop}
open Prepare (Requested)

/-! ## Singleton embeddings and the restriction of conjugation to one point -/

set_option genInjectivity false in
structure Place (O : Fin r → Orbit G steps) (T : FinGroup m) where
  put : ∀ x, Fin m → Fin (O x).m
  point : ∀ x, Requested T CosetWords.Whole (O x) (put x)

namespace Place
variable (p : Place O T)

def constant (z : Fin m) : Values O := fun x => p.put x z

theorem one (x) : p.put x T.one = (O x).A.one := by
  obtain ⟨X,e⟩ := (p.point x).coordinates (Nat.succ_pos _) (Nat.le_succ _)
  exact (e _ trivial).trans X.unit

theorem mul (x a b) : p.put x (T.mul a b) = (O x).A.mul (p.put x a) (p.put x b) := by
  obtain ⟨X,e⟩ := (p.point x).coordinates (Nat.succ_pos _) (Nat.le_succ _)
  exact (e _ trivial).trans (by rw [X.times,e a trivial,e b trivial])

theorem inv (x a) : p.put x (T.inv a) = (O x).A.inv (p.put x a) := by
  obtain ⟨X,e⟩ := (p.point x).coordinates (Nat.succ_pos _) (Nat.le_succ _)
  exact (e _ trivial).trans (by rw [X.inverse,e a trivial])

theorem conj (x a b) :
    p.put x (conjugate T a b) = conjugate (O x).A (p.put x a) (p.put x b) := by
  unfold conjugate
  rw [p.mul,p.mul,p.inv]

theorem bracket (x a b) :
    p.put x (comm T a b) = comm (O x).A (p.put x a) (p.put x b) := by
  rw [SimpleQuotients.comm,p.mul,p.inv,p.conj]; rfl

end Place

end

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P P₀ P₁ : Fin r → Prop}
variable {p₀ : Place O T} {z₀ : Fin r → Fin m}

/-! ## Record-gated constant probes at an output point -/

def Masks (Γ : Board O q N) (p : Place O T) (Y : Fin a → Fin m) (L : Nat)
    (P : Fin r → Prop) := ∀ i, Gated Γ L P (p.constant (Y i))

def Constants (Γ : Board O q N) (p : Place O T) (Y : Fin a → Fin m) (L : Nat) :=
  ∀ i, Spell Γ L (p.constant (Y i))

def Confined (Γ : Board O q N) (p : Place O T) (f : Values O) (t : Fin r → Fin m) :=
  ∀ x, Γ.top x → ∀ y, conjugate (O x).A (f x) (p.put x y) = p.put x (conjugate T (t x) y)

def atPoint (p : Place O T) (t : Fin r → Fin m) : Values O := fun x => p.put x (t x)

theorem Masks.mono (p : Masks Γ p₀ Y L P) (le : L ≤ M) : Masks Γ p₀ Y M P :=
  fun i => (p i).mono le

theorem Masks.congr (p : Masks Γ p₀ Y L P) (e : ∀ x, Γ.top x → (P x ↔ P₀ x)) :
    Masks Γ p₀ Y L P₀ := fun i => (p i).change e (fun _ _ _ => rfl)

theorem Masks.one (p : Masks Γ p₀ Y L P) (data : Mixed.Data T Y C) :
    Gated Γ 0 P (blank O) := by
  obtain ⟨i,_⟩ := data.unit
  obtain ⟨_,_,cases⟩ := p i
  refine ⟨_,Spell.one _ _,?_⟩
  intro x h
  exact (cases x h).imp (fun e => ⟨e.1,rfl⟩) (fun e => ⟨e.1,rfl⟩)

theorem Constants.on (p : Constants Γ p₀ Y L) : Masks Γ p₀ Y L (fun _ => True) :=
  fun i => ⟨_,p i,fun _ _ => .inl ⟨trivial,rfl⟩⟩

theorem Gated.always (p : Gated Γ L (fun _ => True) f₀) : Spell Γ L f₀ := by
  obtain ⟨y,w,h⟩ := p
  exact w.congr (fun x a => (h x a).elim And.right (fun v => (v.1 trivial).elim))

theorem Masks.neg (p : Masks Γ p₀ Y L P) (c : Constants Γ p₀ Y M) :
    Masks Γ p₀ Y (M+L) (fun x => ¬P x) := fun i => (p i).neg (c i)

/-! ## A single mixed reader confines variable answers under a mask -/

def readCost (L M : Nat) := M+L+M

theorem Masks.operand (p : Masks Γ p₀ Y L P) (w : Spell Γ M f₀)
    (at_u : Confined Γ p₀ f₀ z₀) (i : Fin a) (b : Bool) :
    Gated Γ (readCost L M) P
      (atPoint p₀ (fun x => if b then conjugate T (z₀ x) (Y i) else Y i)) := by
  cases b with
  | false =>
    exact (p i).mono (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  | true =>
    exact ((p i).conj w).change (fun _ _ => Iff.rfl) (fun x h _ => at_u x h _)

theorem Masks.letter (p : Masks Γ p₀ Y L P) (w : Spell Γ M f₀)
    (at_u : Confined Γ p₀ f₀ z₀) (e : Mixed.Letter a) :
    Gated Γ (readCost L M) P
      (atPoint p₀ (fun x => Mixed.readLetter T Y (z₀ x) e)) := by
  obtain ⟨i,b,s⟩ := e
  have d := p.operand w at_u i b
  cases s with
  | true => exact d
  | false =>
    exact d.inv.change (fun _ _ => Iff.rfl) (fun x _ _ => (p₀.inv x _).symm)

theorem Masks.read (p : Masks Γ p₀ Y L P) (data : Mixed.Data T Y C)
    (w : Spell Γ M f₀) (at_u : Confined Γ p₀ f₀ z₀) (v : Mixed.Word a) :
    Gated Γ (v.length*readCost L M) P (atPoint p₀ (fun x => Mixed.eval T Y (z₀ x) v)) := by
  induction v with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact (p.one data).change (fun _ _ => Iff.rfl) (fun x _ _ => (p₀.one x).symm)
  | cons e v ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((p.letter w at_u e).mul ih).change (fun _ _ => Iff.rfl)
      (fun x _ _ => (p₀.mul x _ _).symm)

theorem confine (data : Mixed.Data T Y C) (p : Masks Γ p₀ Y L P)
    (w : Spell Γ M f₀) (at_u : Confined Γ p₀ f₀ z₀) :
    Gated Γ (C*readCost L M) P (atPoint p₀ z₀) := by
  obtain ⟨v,le,h⟩ := data.reads
  exact ((p.read data w at_u v).mono (Nat.mul_le_mul_right _ le)).change
    (fun _ _ => Iff.rfl) (fun x _ _ => congrArg (p₀.put x) (h _))

/-! ## Boolean gates on the full conditional singleton lists -/

def bracket (O : Fin r → Orbit G steps) (f g : Values O) : Values O :=
  fun x => comm (O x).A (f x) (g x)

theorem Gated.both (p : Gated Γ L P₀ f₀) (q : Gated Γ M P₁ f₁) :
    Gated Γ (L+M+L+M) (fun x => P₀ x ∧ P₁ x) (bracket O f₀ f₁) := by
  obtain ⟨y,w,h⟩ := p
  obtain ⟨z,s,b⟩ := q
  refine ⟨bracket O y z,(w.conj s).mul s.inv,?_⟩
  intro x a
  rcases h _ a with ⟨t,e⟩ | ⟨t,e⟩ <;> rcases b _ a with ⟨u,f⟩ | ⟨u,f⟩
  · exact .inl ⟨⟨t,u⟩,by unfold bracket; rw [e,f]⟩
  · exact .inr ⟨fun no => u no.2,by rw [bracket,f,Mixed.right_zero]⟩
  · exact .inr ⟨fun no => t no.1,by rw [bracket,e,Mixed.left_zero]⟩
  exact .inr ⟨fun no => t no.1,by rw [bracket,e,Mixed.left_zero]⟩

theorem Masks.cases (p : Masks Γ p₀ Y L P) (data : Mixed.Data T Y C) (h : Γ.top x) :
    P x ∨ ¬P x := by
  obtain ⟨i,_⟩ := data.unit
  obtain ⟨_,_,e⟩ := p i
  exact (e x h).imp And.left And.left

theorem Masks.both (p : Masks Γ p₀ Y L P₀) (q : Masks Γ p₀ Y L P₁)
    (data : Mixed.Data T Y C) : Masks Γ p₀ Y (4*L) (fun x => P₀ x ∧ P₁ x) := by
  intro i
  obtain ⟨j,k,e⟩ := data.comm i
  have mask := (p j).both (q k)
  rw [show 4*L = L+L+L+L by rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.one_mul]]
  exact mask.change (fun _ _ => Iff.rfl) (fun x _ _ => by
    rw [bracket,Place.constant,Place.constant,← p₀.bracket,e]; rfl)

theorem Masks.either (p : Masks Γ p₀ Y L P₀) (q : Masks Γ p₀ Y L P₁)
    (data : Mixed.Data T Y C) (c : Constants Γ p₀ Y L) :
    Masks Γ p₀ Y (9*L) (fun x => P₀ x ∨ P₁ x) := by
  have a := (((p.neg c).both (q.neg c) data).neg c)
  have b : L+4*(L+L) = 9*L := by
    rw [← Nat.two_mul,← Nat.mul_assoc,Nat.add_comm]
    exact (Nat.succ_mul 8 L).symm
  rw [← b]
  apply a.congr
  intro x h
  constructor
  · intro notBoth
    rcases p.cases data h with yes | no
    · exact .inl yes
    exact .inr ((q.cases data h).elim id (fun n => (notBoth ⟨no,n⟩).elim))
  exact fun u v => u.elim v.1 v.2

end

end SWP.ControlGate
