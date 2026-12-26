import SWP.S08OrbitComparisons.Assembly.Row

/-! # Concatenating positive realizations at actual copy numbers -/

namespace SWP.AtRows
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary)
open SWP.EdgeRead (target frame_auto)
open SWP.Boundary (Stops)
open SWP.ExtraCalls (diff)
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.Prepare (atTime sign changeAt Requested)
open SWP.ReadingInterval (Spells)
open SWP.Interval (move power)
open SWP.WordMerge (copies)
variable {a b d e f h k l m n p q r s t u v K H L N Q R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {A : Fin r → Prop} {x : Fin r} {D : Fin m → Prop} {w : PositiveWord a}
  {V P P₀ P₁ : PositiveWord b} {F : Dictionary b m} {W : PositiveWord (t+b)} {st : Row.Slots W}
  {i j : Int} {X : Fin a → PositiveWord b} {w₀ : SignedWord a}

section

def realize (F : Dictionary b m) : (l : Nat) → (Fin l → Fin m) → PositiveWord b
  | 0,_ => []
  | l+1,w => realize F l (fun j => w j.castSucc) ++ F (w (Fin.last l))

theorem balanced {w : Fin l → Fin m}
    (ok : ∀ j, ExtraCalls.Balanced (F (w j)) V) :
    ExtraCalls.Balanced (realize F l w) (copies V l) := by
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih =>
    rw [realize,copies]
    exact Prepare.join (ih (fun j => ok j.castSucc)) (ok _)

def projection (o : Orbit G steps) (S : Fin b → Fin n) (V P : PositiveWord b) :=
  o.ψ (diff G S P V)

theorem value (o : Orbit G steps) (S : Fin b → Fin n) (F : Dictionary b m) (V i l)
    (w : Fin l → Fin m) :
    o.ψ (changeAt G S V i (realize F l w) l) =
      Prepare.run o.A (o.ψ (evalPositive G S V)) (fun z => projection o S V (F z)) i l w := by
  induction l with
  | zero =>
    rw [changeAt,realize,copies,Row.unchanged,atTime,conjugate_identity,o.node.action.one]
    rfl
  | succ l ih =>
    have e (z) : o.ψ (changeAt G S V (move i l) (F z) 1) =
        atTime o.A (o.ψ (evalPositive G S V)) (move i l) (projection o S V (F z)) := by
      rw [changeAt,Prepare.image o.node.action]
      rfl
    rw [realize,Prepare.shifted,o.node.action.map_mul,ih,e]
    rfl

def Executes (O : Fin r → Orbit G steps) (A : Fin r → Prop) (S : Fin b → Fin n)
    (V : PositiveWord b) (i : Int) (l : Nat) (P : PositiveWord b)
    (f : ∀ x, Fin (O x).m) :=
  ExtraCalls.Balanced P (copies V l) ∧
    ∀ x, A x → (O x).ψ (changeAt G S V i P l) = f x

variable {f₀ f₁ : ∀ x, Fin (O x).m}

theorem Executes.join (a : Executes O A S V i l P₀ f₀)
    (b : Executes O A S V (move i l) k P₁ f₁) :
    Executes O A S V i (l+k) (P₀++P₁) (fun x => (O x).A.mul (f₀ x) (f₁ x)) := by
  refine ⟨by rw [Prepare.block]; exact Prepare.join a.1 b.1,?_⟩
  intro x h
  rw [Prepare.shifted,(O x).node.action.map_mul,a.2 x h,b.2 x h]

theorem idle (O : Fin r → Orbit G steps) (A : Fin r → Prop) (S : Fin b → Fin n) (V i l) :
    Executes O A S V i l (copies V l) (fun x => (O x).A.one) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x _
  rw [changeAt,Row.unchanged,atTime,conjugate_identity,(O x).node.action.one]

end

/-! ## Compiling either sign with the offered subgroup, including silent orbits -/

def Mobile (O : Fin r → Orbit G steps) (A : Fin r → Prop) (S : Fin b → Fin n)
    (V : PositiveWord b) (H : Nat) (P : PositiveWord b) :=
  ∃ m, ∃ T : FinGroup m, ∃ D : Fin m → Prop, ∃ z, ∃ F : Dictionary b m, ∃ K,
    0 < K ∧ FiniteSubgroup T D ∧ D z ∧ F z = P ∧ Spells T D K H ∧
    (∀ y, D y → ExtraCalls.Balanced (F y) V) ∧
    ∀ x, A x → (O x).node.b ≤ K ∧ Requested T D (O x)
      (fun y => projection (O x) S V (F y))

theorem Mobile.emit (h : Mobile O A S V H P) (i : Int) (s : Bool) :
    ∃ Q, Executes O A S V i H Q (fun x => sign (O x).A s (projection (O x) S V P)) := by
  obtain ⟨m,T,D,z,F,K,pos,group,dz,rfl,sp,bal,a⟩ := h
  obtain ⟨w,valid,eq⟩ := Prepare.common sp (Nat.le_refl _) i 0 _ (Prepare.sign_mem group dz s)
  refine ⟨realize F H w,balanced (fun j => bal _ (valid j)),?_⟩
  intro x hx
  obtain ⟨le,req⟩ := a x hx
  obtain ⟨X,hX⟩ := req.coordinates pos le
  rw [value,eq X _ hX,Prepare.signed_entry,atTime,
    show power (O x).A _ 0 = (O x).A.one from rfl,conjugate_one,← hX z dz]

def Legal (O : Fin r → Orbit G steps) (A : Fin r → Prop) (S : Fin b → Fin n)
    (V : PositiveWord b) (H : Nat) (X : Fin a → PositiveWord b) (w : SignedWord a) :=
  ∀ t ∈ w, Mobile O A S V H (X t.1)

def reads (o : Orbit G steps) (S : Fin b → Fin n) (V : PositiveWord b)
    (X : Fin a → PositiveWord b) (w : SignedWord a) :=
  evalWord o.A (fun j => projection o S V (X j)) w

theorem play (h : Legal O A S V H X w₀) (i) :
    ∃ P, Executes O A S V i (w₀.length*H) P (fun x => reads (O x) S V X w₀) := by
  induction w₀ generalizing i with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨_,idle O A S V i 0⟩
  | cons t w ih =>
    obtain ⟨x,y⟩ := t
    obtain ⟨P,a⟩ := (h (x,y) (.head _)).emit i y
    obtain ⟨Q,b⟩ := ih (fun t e => h t (.tail _ e)) (move i H)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨_,a.join b⟩

theorem signed (h : Legal O A S V H X w₀) (le : w₀.length*H ≤ N) :
    ∃ P, ExtraCalls.Balanced P (copies V N) ∧ ∀ x, A x →
      projection (O x) S (copies V N) P = reads (O x) S V X w₀ := by
  obtain ⟨u,e⟩ := SWP.gap le
  obtain ⟨P,a⟩ := play h 0
  have b := a.join (idle O A S V _ u)
  rw [← e]
  refine ⟨_,b.1,?_⟩
  intro x hx
  have t := b.2 x hx
  dsimp only at t
  rw [changeAt,atTime,show power G _ 0 = G.one from rfl,conjugate_one,(O x).A.mul_one] at t
  exact t

section
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.TwoEnds (first Prefix)
variable {f₀ f₁ : Fin m → Fin o.m} {g : Fin n} {π : Fin m → Fin o.node.d}

/-! ## Transporting every element of an offered subgroup in one orientation -/

theorem iso (h : Readout.Iso T o.node.T π) (g j) :
    Readout.Iso T o.node.T (fun z => o.node.σ g j (π z)) := by
  have a := o.node.wreath.auto g j
  refine ⟨⟨fun x y => ?_,?_⟩,fun _ _ e => h.2 _ _ (a.inj _ _ e)⟩
  · rw [h.1.map_mul,a.mul]
  intro y
  obtain ⟨x,rfl⟩ := a.onto y
  obtain ⟨z,rfl⟩ := h.1.onto x
  exact ⟨z,rfl⟩

theorem present {x : Fin o.node.d} {u : Fin o.node.b} {y : Fin o.m}
    (p : Presents o (singleton o.node.T u x) y) (g) :
    Presents o (singleton o.node.T (o.node.F.act g u) (o.node.σ g u x))
      (conjugate o.A (o.ψ g) y) := by
  obtain ⟨z,h,rfl,e⟩ := p
  refine ⟨_,o.node.coord.normal.stable g trivial _ h,o.node.action.conj _ _,?_⟩
  intro i
  by_cases eq : i = o.node.F.act g u
  · rw [eq,← o.node.law g u z h,e,ReadingShift.singleton,ReadingShift.singleton,ite_eq_left rfl,ite_eq_left rfl]
  have ne : target o.node.F g i ≠ u :=
    fun a => eq ((EdgeRead.target_cancel o.node.F g i).symm.trans (congrArg _ a))
  rw [EdgeRead.frame_eq o.node.law g i z h,e,ReadingShift.singleton,ReadingShift.singleton,
    ite_eq_right ne,ite_eq_right eq,Row.auto_one (frame_auto o.node.wreath _ _)]

theorem transported (r : Requested T D o f₀) (eq : ∀ z, D z →
    f₁ z = conjugate o.A (o.ψ g) (f₀ z)) : Requested T D o f₁ := by
  rcases r with off|⟨π,h,u,p⟩
  · left
    intro z hz
    rw [eq _ hz,off _ hz,conjugate_identity]
  right
  refine ⟨_,iso (o:=o) h g u,o.node.F.act g u,?_⟩
  intro z hz
  rw [eq _ hz]
  exact present (p z hz) g

/-! ## A row offer and its surrounding prefix and suffix -/

theorem window (G : FinGroup n) (S : Fin b → Fin n) (L R U V) :
    diff G S (L++(U++R)) (L++(V++R)) =
      conjugate G (evalPositive G S L) (diff G S U V) := by
  rw [Prepare.difference,Prepare.difference,Row.unchanged,Row.unchanged,
    conjugate_identity,G.mul_one,G.one_mul]

theorem Mobile.lift (h : Mobile O A S V H P) (L R : PositiveWord b) :
    Mobile O A S (L++(V++R)) H (L++(P++R)) := by
  obtain ⟨m,T,D,u,F,K,k,g,d,rfl,sp,bal,req⟩ := h
  refine ⟨m,T,D,u,(fun y => L++(F y++R)),K,k,g,d,rfl,sp,?_,?_⟩
  · intro y hy
    exact Prepare.join (fun _ => rfl) (Prepare.join (bal y hy) (fun _ => rfl))
  intro x hx
  obtain ⟨le,q⟩ := req x hx
  refine ⟨le,transported (g:=evalPositive G S L) q ?_⟩
  intro z _
  dsimp only
  rw [projection,window,(O x).node.action.conj]
  rfl

end

section
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.TwoEnds (first Prefix)
variable {f₀ f₁ : Fin m → Fin o.m} {g : Fin n} {π : Fin m → Fin o.node.d}
variable {U : Dictionary b a} {w₂ : PositiveWord a}

/-! ## A final row after the last edge, with all spacers unchanged -/

def tail (U : Dictionary b a) (V : PositiveWord b) (w : PositiveWord a) :=
  first U V w ++ V

theorem split (U : Dictionary b a) (V : PositiveWord b) (h : Prefix w₂ w) :
    ∃ R, tail U V w = first U V w₂ ++ (V++R) := by
  obtain ⟨z,rfl⟩ := h
  rw [tail,TwoEnds.first_add,Transport.assoc]
  cases z with
  | nil => exact ⟨[],(Transport.tail _).symm ▸ rfl⟩
  | cons i t =>
    rw [first,Transport.assoc V,Transport.assoc V]
    exact ⟨_,rfl⟩

def edges (G : FinGroup n) (S : Fin b → Fin n) (U : Dictionary b a) (V) :=
  TwoEnds.letters G (evalPositive G S V) (TwoEnds.values G S U) true

theorem travels {y : Fin a} (empty : U y = []) (gen : EdgeRead.Generated G S)
    (incl : ∀ i, ∃ j, U j = [i]) (V) (o : Orbit G steps) :
    Row.Navigates o.node.F (edges G S U V) := by
  have e : TwoEnds.values G S U y = G.one := by
    rw [TwoEnds.values,empty]; rfl
  refine TwoEnds.travels e gen ?_ (Row.transitive o.node) _ true
  intro i
  obtain ⟨j,h⟩ := incl i
  exact ⟨j,by rw [TwoEnds.values,h,evalPositive,evalPositive,G.mul_one]⟩

def mark (st : Stops w) (i : Fin (w.length+1)) := Coord.extend st.left w i

theorem start (st : Stops w) (i) : mark st i.castSucc = st.left i := Coord.extend_old _ _ _
theorem final (st : Stops w) : mark st (Fin.last _) = w := Coord.extend_last _ _

theorem site (st : Stops w) (i) : Prefix (mark st i) w := by
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [final]; exact ⟨[],(Transport.tail _).symm⟩
  rw [start]
  exact (TwoEnds.stops st j).1

theorem every (st : Stops w) (pref : Prefix w₂ w) : ∃ j, mark st j = w₂ := by
  obtain ⟨v,h⟩ := pref
  cases v with
  | nil =>
    rw [Transport.tail] at h
    exact ⟨Fin.last _,(final st).trans h⟩
  | cons i v =>
    obtain ⟨j,e,_⟩ := st.covers _ _ _ h
    exact ⟨j.castSucc,(start st j).trans e⟩

end

section
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.TwoEnds (first Prefix)
variable {f₀ f₁ : Fin m → Fin o.m} {g : Fin n} {π : Fin m → Fin o.node.d}
variable {U : Dictionary b a} {w₂ : PositiveWord a}
variable {s₀ : Stops w}

/-! ## The same spacer tour for all the row readings -/

set_option genInjectivity false in
structure Layout (U : Dictionary b a) (V : PositiveWord b) (s : Stops w) where
  rest : Fin (w.length+1) → PositiveWord b
  eq : ∀ i, tail U V w = first U V (mark s i) ++ (V ++ rest i)

theorem layout (U : Dictionary b a) (V) (s : Stops w) : Nonempty (Layout U V s) := by
  obtain ⟨R,h⟩ := CosetWords.finite_selection
    (fun i R => tail U V w = first U V (mark s i) ++ (V++R)) (fun i => split U V (site s i))
  exact ⟨R,h⟩

namespace Layout

variable (L : Layout U V s₀)

def put (i : Fin (w.length+1)) (P : PositiveWord b) :=
  first U V (mark s₀ i) ++ (P ++ L.rest i)

theorem offers (h : Mobile O A S V H P) (i) :
    Mobile O A S (tail U V w) H (L.put i P) := by
  rw [L.eq i]
  exact h.lift _ _

theorem signal (S : Fin b → Fin n) (G : FinGroup n) (i P) :
    diff G S (L.put i P) (tail U V w) =
      conjugate G (evalPositive G S (first U V (mark s₀ i))) (diff G S P V) := by
  rw [L.eq i,put,window]

theorem projected (o : Orbit G steps) (S : Fin b → Fin n) (i P) :
    projection o S (tail U V w) (L.put i P) =
      conjugate o.A (o.ψ (evalPositive G (edges G S U V) (mark s₀ i))) (projection o S V P) := by
  rw [projection,L.signal,TwoEnds.left_value,o.node.action.conj]
  rfl

end Layout

end

section
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.TwoEnds (first Prefix)
variable {f₀ f₁ : Fin m → Fin o.m} {g : Fin n} {π : Fin m → Fin o.node.d}
variable {U : Dictionary b a} {w₂ : PositiveWord a}
variable {s₀ : Stops w}
variable {idx : Fin q → Fin (w.length+1)} {E : Dictionary b q} {v₀ : SignedWord q}

/-! ## Reading in order at arbitrary boundaries, with the entire opposite child fixed -/

def answer (o : Orbit G steps) (S : Fin b → Fin n) (U : Dictionary b a)
    (V : PositiveWord b) (st : Stops w) (idx : Fin q → Fin (w.length+1))
    (E : Dictionary b q) (v : SignedWord q) :=
  evalWord o.A (fun j => conjugate o.A
    (o.ψ (evalPositive G (edges G S U V) (mark st (idx j)))) (projection o S V (E j))) v

theorem same (G : FinGroup n) {f g : Fin q → Fin n} (h : ∀ j, f j = g j) (v : SignedWord q) :
    evalWord G f v = evalWord G g v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨j,s⟩ := t
    cases s with
    | false =>
      change G.mul (G.inv (f j)) _ = G.mul (G.inv (g j)) _
      rw [h,ih]
    | true =>
      change G.mul (f j) _ = G.mul (g j) _
      rw [h,ih]

theorem one (G : FinGroup n) {f : Fin q → Fin n} {v : SignedWord q}
    (h : ∀ t ∈ v, f t.1 = G.one) : evalWord G f v = G.one := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨j,s⟩ := t
    have e : f j = G.one := h _ (.head _)
    rw [evalWord,ih (fun t u => h t (.tail _ u)),G.mul_one]
    cases s with
    | false => exact (congrArg G.inv e).trans (inv_one _)
    | true => exact e

theorem quiet (st : Stops w) (idx : Fin q → Fin (w.length+1)) (U : Dictionary b a)
    (off : ∀ t ∈ v₀, projection o S V (E t.1) = o.A.one) :
    answer o S U V st idx E v₀ = o.A.one := by
  apply one
  intro t h
  rw [off _ h,conjugate_identity]

theorem read (layout : Layout U V s₀) (idx : Fin q → Fin (w.length+1))
    (valid : ∀ t ∈ v₀, Mobile O A S V H (E t.1)) (le : v₀.length*H ≤ N) :
    ∃ P, ExtraCalls.Balanced P (copies (tail U V w) N) ∧ ∀ x, A x →
      projection (O x) S (copies (tail U V w) N) P = answer (O x) S U V s₀ idx E v₀ := by
  let X := fun j => layout.put (idx j) (E j)
  have ok : Legal O A S (tail U V w) H X v₀ :=
    fun t h => layout.offers (valid t h) _
  obtain ⟨P,b,h⟩ := signed ok le
  exact ⟨P,b,fun x hx => (h x hx).trans (same (O x).A (fun j =>
    layout.projected (O x) S (idx j) (E j)) v₀)⟩

end

end SWP.AtRows
