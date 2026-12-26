import SWP.S08OrbitComparisons.Branches.TwoEndsLift

/-! # Polynomial cost for the equality gates and complete table bits -/

namespace SWP.TwoEnds
open SWP.PositiveWalk SWP.Counting
open SWP.Boundary (Stops)
open SWP.Support (Action)
open SWP.Transport (Universal)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h k l m n p q r s t u v C K H L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {D : Fin c → Fin n} {A : Action G d}
  {σ : Fin n → Fin d → Fin m → Fin m} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω : Type}
  {I : Ω → ι → Bool} {i j : Fin d} {x y : Fin a} {W : Fin c → PositiveWord b}
  {P V Z : PositiveWord b} {w : PositiveWord c} {side : Bool}
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Variant diff)
open SWP.LastTree (Top Response)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Identity Mobile compareAt copiesFor)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {key : Keys O q}
  {sel : Fin q → Prop} {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}
open SWP.ControlGate (Board Place Values Spell readCost price)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {X : Fin r → Scene W d T Y} {f₀ : Values O}
open ControlGate (Supplied Stock)
open CosetReader (Wire)
variable {s₀ : Stops w} {o : Fin c} {input : Fin r → ι → Bool} {D₀ : Gain.Pair (w.length+1) N}
  {E F : Fin r → Prop}

section
open Gate (Bound)

def leafPower (e u : Nat) :=
  let z := u+e
  z+(z+(z+(e+z+1)+1+z+1))+1

def basePower (e u t : Nat) := (8*t+0+leafPower e u)+2

def gatePower (e u t : Nat) := 8*(8*(t+1))+basePower e u t

def amountPower (e u t : Nat) := e+(2+(8*t+0+gatePower e u t+1))

theorem leaf_bound (big : 2 ≤ K) (cost : C ≤ K^e) (scale : v ≤ K^u) :
    Bound K (leafPower e u) (leaf C (v*C)) := by
  have a : Bound K e C := ⟨cost⟩
  have b : Bound K u v := ⟨scale⟩
  have z := b.prod a
  exact z.plus (z.prod ((z.plus (a.plus z big) big).plus z big)) big

theorem base_bound (big : 2 ≤ K) (cost : C ≤ K^e) (scale : v ≤ K^u)
    (bits : k ≤ t*ceilLog K) : Bound K (basePower e u t) (base C v k) := by
  have w : Bound K (8*t+0) (4^k) := by
    have e := ControlGate.price_poly big bits (show 1 ≤ K^0 from Nat.le_refl _)
    rw [price,Nat.mul_one] at e
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _) e⟩
  have c : Bound K 2 (readCost 1 1) := Bound.num big (by decide)
  exact (w.prod (leaf_bound big cost scale)).prod c

theorem depth_bound (big : 2 ≤ K) (bits : k ≤ t*ceilLog K) :
    cost 0 k ≤ 8*(t+1)*ceilLog K := by
  rw [cost_eq,Nat.zero_add,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add bits (DyadicCalendar.ceilLog_positive big))

theorem price_bound (big : 2 ≤ K) (cost : C ≤ K^e) (scale : v ≤ K^u)
    (bits : k ≤ t*ceilLog K) (recBits : h ≤ t*ceilLog K) :
    amount C v k h ≤ K^(amountPower e u t) := by
  have a : Bound K e C := ⟨cost⟩
  have b : Bound K 2 4 := Bound.num big (Nat.le_refl _)
  have recs : Bound K (8*t+0) (price 1 h) :=
    ⟨ControlGate.price_poly big recBits (Nat.le_refl _)⟩
  have table : Bound K (gatePower e u t) (gateCost C v k) :=
    ⟨ControlGate.price_poly big (depth_bound big bits) (base_bound big cost scale bits).le⟩
  exact (a.prod (b.prod (recs.plus table big))).le

theorem constant (big : 2 ≤ K) (v : Nat) : v ≤ K^v :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left big v)

end

section
open ControlGate (stack)

/-! ## One time and size bound for all models, points and entries -/

def limit (e s v : Nat) := amountPower e v (Boundary.width s e)

def Entry (Γ : Board O q N) (S : Fin b → Fin n) (W : Fin c → PositiveWord b)
    (side : Bool) (K e s : Nat) (f : Values O) :=
  ∃ d a m C, ∃ T : FinGroup m, ∃ Y : Fin a → Fin m, ∃ X : Fin r → Scene W d T Y,
    ∃ place : Place O T, ∃ ι : Type, ∃ input : Fin r → ι → Bool, ∃ E F z,
    d ≤ K ∧ C ≤ K^e ∧ SimpleQuotients.NonabelianSimple T ∧ Mixed.Data T Y C ∧ Mixed.Ore T ∧
    Stock Γ place Y input ∧ Source Γ S place X side ∧
    Wire input (Boundary.width s e*ceilLog K) E ∧ Bit X F ∧ Matches Γ place z E F f

theorem Entry.spell (entry : Entry Γ S W side K e s f₀) (big : 2 ≤ K)
    (alph : c ≤ K^s) (width : ClassWidth v) (empty : W o = [])
    (tour : Universal K w) (short : w.length ≤ Transport.budget c K)
    (P V : PositiveWord b) (s₀ : Stops w) (D₀ : Gain.Pair (w.length+1) N) :
    Spell (board Γ S W P V s₀ side D₀) (K^(limit e s v)) f₀ := by
  obtain ⟨d,a,m,C,T,Y,X,p,ι,I,E,F,z,le,l,simple,data,ore,stock,src,test,bit,h⟩ := entry
  obtain ⟨size,few,fit⟩ := Boundary.fits big alph (Nat.le_trans data.count l) le
  exact (switch (P:=P) (V:=V) empty tour le size few (Nat.le_trans short fit)
    simple data ore width stock src test bit s₀ D₀ h).mono
    (price_bound big l (constant big v) (Nat.le_refl _) (Nat.le_refl _))

theorem sequence {xs : List (Values O)} (p : ∀ f ∈ xs, Spell Γ L f) :
    Spell Γ (xs.length*L) (stack O xs) := by
  induction xs with
  | nil => exact Spell.one _ _
  | cons f xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (p f (.head _)).mul (ih (fun g h => p g (.tail _ h)))

def Menu (Γ : Board O q N) (S : Fin b → Fin n) (W : Fin c → PositiveWord b)
    (side : Bool) (K e s u : Nat) (f : Values O) :=
  ∃ xs : List (Values O), xs.length ≤ K^u ∧ (∀ g ∈ xs, Entry Γ S W side K e s g) ∧
    ∀ x, Γ.top x → stack O xs x = f x

theorem Menu.spell (menu : Menu Γ S W side K e s u f₀) (big : 2 ≤ K)
    (alph : c ≤ K^s) (width : ClassWidth v) (empty : W o = [])
    (tour : Universal K w) (short : w.length ≤ Transport.budget c K)
    (P V : PositiveWord b) (s₀ : Stops w) (D₀ : Gain.Pair (w.length+1) N) :
    Spell (board Γ S W P V s₀ side D₀) (K^(u+limit e s v)) f₀ := by
  obtain ⟨xs,len,p,h⟩ := menu
  have a := sequence (xs:=xs) (fun f m =>
    (p f m).spell big alph width empty tour short P V s₀ D₀)
  rw [Nat.pow_add]
  exact (a.mono (Nat.mul_le_mul_right _ len)).congr h

theorem singleton (entry : Entry Γ S W side K e s f₀) (pos : 0 < K) :
    Menu Γ S W side K e s u f₀ := by
  refine ⟨[f₀],Nat.pow_pos pos,?_,fun x _ => (O x).A.mul_one _⟩
  intro g h
  cases h with
  | head => exact entry
  | tail _ h => exact (nomatch h)

end

/-! ## Realizing arbitrary entries with a single number of copies -/

def Changed (Γ : Board O q N) (S : Fin b → Fin n) (U : Dictionary 2 b)
    (side : Bool) (J : PositiveWord b) (f : Values O) :=
  ∃ D, Variant U D J ∧ Response Γ.Z Γ.A (Top Γ.Z Γ.A) f (compareAt G S D J (endOf side))

theorem output (origin : Served S U Γ.Z Γ.A Γ.req (refAt P V side) side)
    (unit : Identity Γ.Z Γ.A Γ.req) (s : Stops w) (D₀ : Gain.Pair (w.length+1) N)
    (sp : Spell (board Γ S W P V s side D₀) L f₀) :
    Changed Γ S U side (copies (block W (P++V) w) (copiesFor Γ.span L)) f₀ := by
  obtain ⟨sol,h⟩ := ready origin unit W s D₀
  obtain ⟨word,a,len,e⟩ := sp
  obtain ⟨D,v,resp⟩ := Prepare.realize (H:=Γ.span) sol h a len (endOf side)
  exact ⟨D,v,Prepare.again resp e⟩

theorem increase {i : Fin N} (p : Mobile key sel req H i) (h : H ≤ L) :
    Mobile key sel req L i := by
  obtain ⟨m,T,D,K,f,z,g,a,v,s,b⟩ := p
  exact ⟨m,T,D,K,f,z,g,a,v,fun b le => s b (Nat.le_trans h le),b⟩

def taller (Γ : Board O q N) (H : Nat) : Board O q N :=
  ⟨Γ.Z,Γ.A,Γ.req,Γ.ref,H⟩

theorem grow (p : Spell Γ L f₀) (h : Γ.span ≤ H) : Spell (taller Γ H) L f₀ := by
  obtain ⟨w,a,len,e⟩ := p
  exact ⟨w,fun t b => increase (a t b) h,len,e⟩

theorem deliver (menu : Menu Γ S W side K e s u f₀) (big : 2 ≤ K)
    (alph : c ≤ K^s) (width : ClassWidth v) (empty : W o = [])
    (tour : Universal K w) (short : w.length ≤ Transport.budget c K)
    (origin : Served S U Γ.Z Γ.A Γ.req (refAt P V side) side)
    (unit : Identity Γ.Z Γ.A Γ.req) (span : Γ.span ≤ H) :
    Changed Γ S U side
      (copies (block W (P++V) w) (copiesFor H (K^(u+limit e s v)))) f₀ := by
  obtain ⟨s₀⟩ := Boundary.stops w
  obtain ⟨D₀⟩ := Gain.pairs (w.length+1) N
  have sp := menu.spell big alph width empty tour short P V s₀ D₀
  exact output (Γ:=taller Γ H) origin unit s₀ D₀ (grow sp span)

section
variable {Δ : Board O Q M} {f₁ : Values O} {J₀ J₁ Z₀ Z₁ : PositiveWord b}

/-! ## The two changes compose around any middle word -/

def around (J₀ Z J₁ : PositiveWord b) := J₀ ++ (Z ++ J₁)

theorem both (a : Variant U Z₀ J₀) (b : Variant U Z₁ J₁) (Z) :
    Variant U (around Z₀ Z Z₁) (around J₀ Z J₁) :=
  Prepare.distinct a (Prepare.join (fun _ => rfl) b.1)

theorem left (G : FinGroup n) (S : Fin b → Fin n) (Z₀ J₀ Z J₁) :
    diff G S (around Z₀ Z J₁) (around J₀ Z J₁) = compareAt G S Z₀ J₀ .left :=
  tail _ _ _ _ _

theorem right (G : FinGroup n) (S : Fin b → Fin n) (J₀ Z Z₁ J₁) :
    compareAt G S (around J₀ Z Z₁) (around J₀ Z J₁) .right = compareAt G S Z₁ J₁ .right := by
  have cancel (x y z) : G.mul (G.inv (G.mul x y)) (G.mul x z) = G.mul (G.inv y) z := by
    rw [inv_mul_rev,G.mul_assoc,← G.mul_assoc (G.inv x),G.inv_mul,G.one_mul]
  unfold around
  rw [compareAt,compareAt,word_eval_append,word_eval_append,word_eval_append,
    word_eval_append,cancel,cancel]

theorem joint (G : FinGroup n) (S : Fin b → Fin n) (Z₀ J₀ Z Z₁ J₁) :
    evalPositive G S (around Z₀ Z Z₁) =
      G.mul (compareAt G S Z₀ J₀ .left)
        (G.mul (evalPositive G S (around J₀ Z J₁)) (compareAt G S Z₁ J₁ .right)) := by
  have strip (x y z) : G.mul (G.mul x (G.inv y)) (G.mul y z) = G.mul x z := by
    rw [G.mul_assoc,← G.mul_assoc (G.inv y),G.inv_mul,G.one_mul]
  unfold around
  rw [compareAt,compareAt,diff,word_eval_append,word_eval_append,word_eval_append,
    word_eval_append,G.mul_assoc _ (G.mul _ _),strip,G.mul_assoc,← G.mul_assoc _ (G.inv _),
    G.mul_inv,G.one_mul]

def Result (Γ : Board O q N) (Δ : Board O Q M) (S : Fin b → Fin n)
    (U : Dictionary 2 b) (J₀ J₁ : PositiveWord b) (f₀ f₁ : Values O) :=
  ∃ Z₀ Z₁ x y, Variant U Z₀ J₀ ∧ Variant U Z₁ J₁ ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) f₀ x ∧ Response Δ.Z Δ.A (Top Δ.Z Δ.A) f₁ y ∧
    ∀ Z, Variant U (around Z₀ Z Z₁) (around J₀ Z J₁) ∧
      diff G S (around Z₀ Z J₁) (around J₀ Z J₁) = x ∧
      compareAt G S (around J₀ Z Z₁) (around J₀ Z J₁) .right = y ∧
      evalPositive G S (around Z₀ Z Z₁) =
        G.mul x (G.mul (evalPositive G S (around J₀ Z J₁)) y)

theorem independent (a : Changed Γ S U true J₀ f₀) (b : Changed Δ S U false J₁ f₁) :
    Result Γ Δ S U J₀ J₁ f₀ f₁ := by
  obtain ⟨Z₀,v,p⟩ := a
  obtain ⟨Z₁,w,h⟩ := b
  exact ⟨Z₀,Z₁,_,_,v,w,p,h,fun Z =>
    ⟨both v w Z,left G S _ _ _ _,right G S _ _ _ _,joint G S _ _ _ _ _⟩⟩

/-! ## Tour length in symbols and after expanding the spacers -/

def symbols (w : PositiveWord c) := w.length*2+(1+w.length*2)

theorem sizes (a : V.length ≤ L) (u : ∀ i, (W i).length ≤ L) (w : PositiveWord c) :
    (first W V w).length ≤ (w.length*2)*L ∧
      (last W V w).length ≤ (w.length*2)*L := by
  induction w with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons i w ih =>
    rw [first,last,List.length_append,List.length_append,
      List.length_append,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_mul,Nat.succ_mul 1,Nat.one_mul]
    exact ⟨Nat.le_trans (Nat.add_le_add (Nat.add_le_add a (u i)) ih.1)
      (Nat.le_of_eq (Nat.add_comm _ _)),Nat.add_le_add ih.2 (Nat.add_le_add (u i) a)⟩

theorem length (a : V.length ≤ L) (u : ∀ i, (W i).length ≤ L) (w : PositiveWord c) :
    (block W V w).length ≤ symbols w*L := by
  obtain ⟨p,q⟩ := sizes a u w
  rw [block,List.length_append,List.length_append,symbols,
    Nat.add_mul,Nat.add_mul 1,Nat.one_mul]
  exact Nat.add_le_add p (Nat.add_le_add a q)

def tourPower (s : Nat) :=
  let f := Boundary.degree s+1
  f+(0+f+1)+1

theorem tour_bound (big : 2 ≤ K) (alph : c ≤ K^s)
    (short : w.length ≤ Transport.budget c K) : symbols w ≤ K^(tourPower s) := by
  have n : Gate.Bound K (Boundary.degree s) w.length :=
    ⟨Nat.le_trans short (Boundary.budget big alph)⟩
  have o : Gate.Bound K 0 1 := Gate.Bound.num big (Nat.le_refl _)
  have f := n.prod (Gate.Bound.num big (show 2 ≤ 2^1 from Nat.le_refl _))
  exact (f.plus (o.plus f big) big).le

end

section
variable {Δ : Board O Q M} {f₁ : Values O} {J₀ J₁ Z₀ Z₁ : PositiveWord b}
variable {x₀ : Fin r} {R₀ : Scene W d T Y}

/-! ## From concrete singleton lifts to all required transported readings -/

def Lifts (O : Fin r → Orbit G steps) (S : Fin b → Fin n) (x₀ : Fin r)
    (place : Place O T) (R₀ : Scene W d T Y) (i : Fin d) (j : Fin a)
    (f : Values O) :=
  (∀ y, place.put x₀ y = (O x₀).A.one) ∨
  ∃ φ : Fin R₀.n → Fin (O x₀).m, ∃ H : Fin R₀.n → Prop, ∃ π : Fin d → Fin R₀.n → Fin m,
    ∃ z, KernelTests.Hom R₀.G (O x₀).A φ ∧ (∀ i, φ (R₀.S i) = (O x₀).ψ (S i)) ∧
      CoreNormal R₀.G H ∧ OrbitAction.Realizes R₀.G H T π R₀.act R₀.σ ∧
      H z ∧ φ z = f x₀ ∧ (∀ l, π l z = ReadingShift.singleton T i (Y j) l) ∧
      ∀ a, H a → ∀ y, conjugate (O x₀).A (φ a) (place.put x₀ y) =
        place.put x₀ (conjugate T (π R₀.origin a) y)

theorem Lifts.read (p : Lifts O S x₀ place R₀ i x f₀) (side : Bool) (u y) :
    conjugate (O x₀).A (moved O (orient G side (evalPositive G S u)) f₀ x₀) (place.put x₀ y) =
      place.put x₀ (conjugate T ((R₀.view side u).read T Y i x) y) := by
  rcases p with off | ⟨φ,H,π,z,hom,lettr,normal,law,hz,hit,values,projection⟩
  · rw [off,off,conjugate_identity]
  have val (w) : φ (R₀.val w) = (O x₀).ψ (evalPositive G S w) := by
    induction w with
    | nil => exact hom.one.trans (O x₀).node.action.one.symm
    | cons i w ih =>
      change φ (R₀.G.mul (R₀.S i) (R₀.val w)) =
        (O x₀).ψ (G.mul (S i) (evalPositive G S w))
      rw [hom _ _,lettr,ih,(O x₀).node.action.map_mul]
  let g := orient R₀.G side (R₀.val u)
  have dir : φ g = (O x₀).ψ (orient G side (evalPositive G S u)) := by
    cases side
    · change φ (R₀.G.inv (R₀.val u)) = (O x₀).ψ (G.inv (evalPositive G S u))
      rw [hom.inv,val,(O x₀).node.action.inv]
    exact val u
  have r : π R₀.origin (conjugate R₀.G g z) = (R₀.view side u).read T Y i x :=
    R₀.book.read law hz values _ _
  rw [moved,← hit,← dir,← hom.conj,projection _ ((normal g z).mpr hz),r]

theorem source (h : ∀ i j, ∃ f, Supplied Γ f ∧ ∀ x, Γ.top x → Lifts O S x place (X x) i j f)
    (side : Bool) : Source Γ S place X side := by
  intro i j
  obtain ⟨f,g,a⟩ := h i j
  exact ⟨f,g,fun u x top y => (a x top).read side u y⟩

end

end SWP.TwoEnds
