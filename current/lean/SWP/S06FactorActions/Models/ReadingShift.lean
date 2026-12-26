import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S03GroupWords.SimpleGroups.Interval

/-! # Reading sequences and their representatives -/

namespace SWP.ReadingShift
open SWP.PositiveWalk SWP.Counting SWP.Interval
variable {n m b k d a t : Nat} {G : FinGroup n} {T : FinGroup m} {Y : Fin a → Fin m}
  {R : Fin b → Int → Fin a → Fin m} {E : Fin b → Fin n → Fin m} {B : Int → Fin a → Fin n}
  {x y z u v : Fin n} {i : Int}

abbrev Vector (m d : Nat) := Fin d → Fin m

def singleton (T : FinGroup m) (u : Fin d) (z : Fin m) : Vector m d :=
  fun i => if i = u then z else T.one

/-- Automorphisms of the product, expressed pointwise. -/
def Automorphism (T : FinGroup m) (f : Vector m d → Vector m d) :=
  (∀ x y i, f (fun j => T.mul (x j) (y j)) i = T.mul (f x i) (f y i)) ∧
  (∀ x y, (∀ i, x i = y i) → ∀ i, f x i = f y i) ∧
  ∃ g : Vector m d → Vector m d, (∀ x i, f (g x) i = x i) ∧ (∀ x i, g (f x) i = x i)

/-- B i is the automorphism C^i B of the given product. Specifying
the recurrence on all integer positions makes both shifts available.
Y lists the common inputs from the offered subgroup. -/
def Reading (T : FinGroup m) (Y : Fin a → Fin m) (k : Nat) (r : Int → Fin a → Fin m) :=
  ∃ d, d ≤ k ∧ ∃ u v : Fin d, ∃ C : Vector m d → Vector m d, Automorphism T C ∧
    ∃ B : Int → Vector m d → Vector m d, (∀ i, Automorphism T (B i)) ∧
      (∀ i x j, B (i+1) x j = C (B i x) j) ∧
      ∀ i z, r i z = B i (singleton T u (Y z)) v

def Live (T : FinGroup m) (r : Int → Fin a → Fin m) := ∃ i z, r i z ≠ T.one

def forward (i : Int) := i + 1

theorem add_prev (i : Int) : prev (i+1) = i := by
  cases i with
  | ofNat k => rfl
  | negSucc k => cases k <;> rfl

def ShiftTime (h : Int → Int) := (∀ i, h (i+1) = h i + 1) ∧ ∀ i, ∃ j, h j = i

theorem forwards : ShiftTime forward :=
  ⟨fun _ => rfl,fun i => ⟨prev i,prev_add _⟩⟩

theorem backwards : ShiftTime prev :=
  ⟨fun i => (add_prev i).trans (prev_add i).symm,fun i => ⟨_,add_prev i⟩⟩

structure Representatives (T : FinGroup m) (Y : Fin a → Fin m) (k : Nat)
    (R : Fin b → Int → Fin a → Fin m) : Prop where
  reads : ∀ j, Reading T Y k (R j)
  live : ∀ j, Live T (R j)
  cover : ∀ r, Reading T Y k r → Live T r →
    ∃ j f, Outer.Auto T f ∧ ∀ i z, r i z = f (R j i z)

theorem Representatives.move (p : Representatives T Y k R) {h : Int → Int}
    (step : ShiftTime h) (j) :
    ∃ u f, Outer.Auto T f ∧ ∀ i z, R j (h i) z = f (R u i z) := by
  apply p.cover (fun i => R j (h i))
  · obtain ⟨d,le,x,y,C,c,B,a,eq,e⟩ := p.reads j
    refine ⟨d,le,x,y,C,c,fun i => B (h i),fun _ => a _,?_,fun _ => e _⟩
    intro i x j
    change B (h (i+1)) x j = _
    rw [step.1,eq]
  obtain ⟨i,z,ne⟩ := p.live j
  obtain ⟨t,rfl⟩ := step.2 i
  exact ⟨t,z,ne⟩

section

/-! ## The graph of the shift on the numbered subgroup -/

def SectionAt (B : Int → Fin a → Fin n) (i : Int) (x) :=
  ∃ z, B i z = x

instance decSection (B : Int → Fin a → Fin n) (i : Int) : DecidablePred (SectionAt B i) :=
  fun x => existsDec (fun z => B i z = x)

structure System (G : FinGroup n) (T : FinGroup m) (R : Fin b → Int → Fin a → Fin m)
    (E : Fin b → Fin n → Fin m) (B : Int → Fin a → Fin n) : Prop where
  hom : ∀ j, KernelTests.Hom G T (E j)
  sep : ∀ x y, (∀ j, E j x = E j y) → x = y
  at_time : ∀ j i z, E j (B i z) = R j i z
  generated : Full G (SectionAt B)

/-- A relation on elements of the group, independent of a choice of
representatives or automorphisms witnessing a shift. -/
def Link (T : FinGroup m) (R : Fin b → Int → Fin a → Fin m)
    (E : Fin b → Fin n → Fin m) (h : Int → Int) (x y) :=
  ∀ j u f, Outer.Auto T f → (∀ i z, R j (h i) z = f (R u i z)) → E j y = f (E u x)

variable {h : Int → Int}

theorem Link.unique (p : Representatives T Y k R) (s : System G T R E B)
    (step : ShiftTime h) (a : Link T R E h x y) (c : Link T R E h x z) : y = z := by
  apply s.sep
  intro j
  obtain ⟨u,f,aut,e⟩ := p.move step j
  exact (a j u f aut e).trans (c j u f aut e).symm

theorem unit (s : System G T R E B) (h) : Link T R E h G.one G.one := by
  intro j u f aut _
  have a : KernelTests.Hom T T f := aut.mul
  rw [(s.hom _).one,(s.hom _).one,a.one]

theorem times (s : System G T R E B) (a : Link T R E h x y) (c : Link T R E h u v) :
    Link T R E h (G.mul x u) (G.mul y v) := by
  intro j l f aut e
  rw [s.hom j,s.hom l,aut.mul,a j l f aut e,c j l f aut e]

theorem invert (s : System G T R E B) (a : Link T R E h x y) :
    Link T R E h (G.inv x) (G.inv y) := by
  intro j l f aut e
  rw [(s.hom j).inv,(s.hom l).inv,(show KernelTests.Hom T T f from aut.mul).inv,a j l f aut e]

theorem basic (s : System G T R E B) (h : Int → Int) (i z) :
    Link T R E h (B i z) (B (h i) z) := by
  intro j l f _ e
  rw [s.at_time,s.at_time,e]

def Graph (T : FinGroup m) (R : Fin b → Int → Fin a → Fin m)
    (E : Fin b → Fin n → Fin m) (x y) :=
  Link T R E forward x y ∧ Link T R E prev y x

theorem shift_generators (s : System G T R E B) (i z) :
    Graph T R E (B i z) (B (i+1) z) :=
  ⟨basic s forward i z,by
    have a := basic s prev (i+1) z
    rwa [add_prev] at a⟩

end

/-! ## Both projections of the graph are bijective -/

theorem total (s : System G T R E B) (x) : ∃ y, Graph T R E x y := by
  apply s.generated (fun x => ∃ y, Graph T R E x y) _ _ x
  · refine ⟨⟨_,unit s _,unit s _⟩,?_,?_⟩
    · rintro _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
      exact ⟨_,times s a c,times s b d⟩
    rintro _ ⟨_,a,b⟩
    exact ⟨_,invert s a,invert s b⟩
  rintro i _ ⟨z,rfl⟩
  exact ⟨_,shift_generators s i z⟩

theorem onto (s : System G T R E B) (y) : ∃ x, Graph T R E x y := by
  apply s.generated (fun y => ∃ x, Graph T R E x y) _ _ y
  · refine ⟨⟨_,unit s _,unit s _⟩,?_,?_⟩
    · rintro _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
      exact ⟨_,times s a c,times s b d⟩
    rintro _ ⟨_,a,b⟩
    exact ⟨_,invert s a,invert s b⟩
  rintro i _ ⟨z,rfl⟩
  rw [← prev_add i]
  exact ⟨_,shift_generators s _ _⟩

theorem shift (p : Representatives T Y k R) (s : System G T R E B) :
    ∃ f : FinBij n, Shift G (SectionAt B) f ∧
      ∀ i z, f.toFun (B i z) = B (i+1) z := by
  obtain ⟨u,up⟩ := CosetWords.finite_selection _ (total s)
  obtain ⟨v,down⟩ := CosetWords.finite_selection _ (onto s)
  have uniq {x y} (h : Link T R E forward x y) : u x = y :=
    Link.unique p s forwards (up x).1 h
  have left (x) : v (u x) = x := Link.unique p s backwards (down (u x)).2 (up x).2
  let f : FinBij n := ⟨u,v,fun y => uniq (down y).1,left⟩
  have step (i z) : u (B i z) = B (i+1) z := uniq (shift_generators s i z).1
  refine ⟨f,⟨⟨uniq (unit s _),fun x y => uniq (times s (up x).1 (up y).1),
    fun x => uniq (invert s (up x).1)⟩,?_⟩,step⟩
  intro i x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(step i z).symm⟩
  rintro ⟨z,hz⟩
  exact ⟨z,cancel f ((step i z).trans hz)⟩

/-! ## Lemma 6.18, consecutive positions generate every reading -/

theorem generation (p : Representatives T Y k R) (s : System G T R E B)
    (i : Int) (x) : Span G (SectionAt B) i (1+DyadicCalendar.ceilLog n) x := by
  obtain ⟨_,h,_⟩ := shift p s
  exact Interval.generation h s.generated (DyadicCalendar.ceilLog_spec n).1 i x

theorem ordered (p : Representatives T Y k R) (s : System G T R E B)
    (one : ∀ j, SectionAt B j G.one) (pos : 0 < d) (bound : n ≤ 2^t)
    (w : Width G (Union (series (SectionAt B) 1) 0 (1+t)) d)
    (i : Int) (x) :
    Product G (series (SectionAt B) i) 0 (4*d*(1+t)^2) x := by
  obtain ⟨_,h,_⟩ := shift p s
  exact Interval.consecutive h one pos bound w i x

theorem all {P : Fin n → Prop} (p : Representatives T Y k R) (s : System G T R E B)
    (i : Int) (h : FiniteSubgroup G P)
    (contains : ∀ j, j < 1+DyadicCalendar.ceilLog n → ∀ z, P (B (move i j) z)) :
    ∀ x, P x := by
  intro x
  apply Interval.least h _ x (generation p s i x)
  rintro j hj _ ⟨z,rfl⟩
  exact contains j hj z

end SWP.ReadingShift
