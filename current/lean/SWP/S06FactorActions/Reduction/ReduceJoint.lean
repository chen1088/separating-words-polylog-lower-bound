import SWP.S06FactorActions.Reduction.ReduceRoot

/-! # Pointwise agreement for every represented permutation table -/

namespace SWP.Reduce
open SWP.PositiveWalk SWP.Counting

section
open SWP.Section (Hom)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Model)
variable {a b c d e f h k l m n p q r t u v B C L R : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {A₀ B₀ : Nat → List Model} {i j : Nat} {W : Fin a → Fin n}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
variable {F : Action G r}
variable {S : Fin 2 → Fin n}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}

def Tracks (F : Action G r) (S : Fin 2 → Fin n) (t : Table (Fin r)) :=
  ∀ i j, F.act (S i) j = t j (letter i)

theorem letters_append (p q) : letters (p++q) = letters p ++ letters q := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (List.cons (letter i)) ih

theorem Tracks.run (h : Tracks F S s₀) (P) (x) :
    SWP.run s₀ x (binary P) = F.act (evalPositive G S P) x := by
  induction P with
  | nil => exact (F.one _).symm
  | cons i p ih =>
    have e : binary (i::p) = binary p ++ [letter i] := by
      rw [binary,binary,Transport.rev,letters_append];rfl
    rw [e,SWP.run_append,ih,evalPositive,F.mul,h]
    rfl

def Represents (G : FinGroup n) (S : Fin 2 → Fin n)
    (C : ∀ d, Table (Fin d) → Prop) :=
  ∀ d t, C d t → ∃ F : Action G d, Tracks F S t

def Result (C : ∀ d, Table (Fin d) → Prop) (L : Nat) :=
  ∃ u v : Word, u ≠ v ∧ SWP.Balanced u v ∧ u.length = v.length ∧ u.length ≤ L ∧
    ∀ d t, C d t → ∀ x, run t x u = run t x v

theorem Joined.result (a : Joined G S L) (f : Represents G S cases₀) : Result cases₀ L := by
  obtain ⟨P,V,d,b,c,e⟩ := a
  refine ⟨binary P,binary V,different d,balance b,?_,?_,?_⟩
  · rw [binary_length,binary_length,b.length]
  · rw [binary_length];exact c
  intro r t h x
  obtain ⟨F,u⟩ := f r t h
  rw [u.run,u.run,e]

theorem Result.universal (a : Result cases₀ L)
    (all : ∀ t : Table (Fin k), PermTable t → cases₀ k t) :
    ∃ u v : Word, SIdentity k u v ∧ SWP.Balanced u v ∧ u.length = v.length ∧ u.length ≤ L := by
  obtain ⟨u,v,d,b,len,c,e⟩ := a
  exact ⟨u,v,⟨d,fun t p => e k t (all t p)⟩,b,len,c⟩

end

section
open SWP.Section (Hom)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Model)
variable {a b c d e f h k l m n p q r t u v B C L R : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {A₀ B₀ : Nat → List Model} {i j : Nat} {W : Fin a → Fin n}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
variable {F : Action G r}
variable {S : Fin 2 → Fin n}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.Powers (in_span span_subgroup)
open SWP.EdgeRead (Generated)

/-! ## Numbering a common generated subgroup and its projection maps -/

structure Product (G : FinGroup n) (T : FinGroup m) (E : Fin b → Fin n → Fin m) : Prop where
  hom : ∀ i, KernelTests.Hom G T (E i)
  separate : ∀ x y, (∀ i, E i x = E i y) → x = y

theorem product (T : FinGroup m) (b) :
    ∃ n, ∃ G : FinGroup n, ∃ E : Fin b → Fin n → Fin m, Product G T E ∧
      ∀ f : Fin b → Fin m, ∃ g, ∀ i, E i g = f i := by
  obtain ⟨n,F,inj,onto⟩ := Gain.vectors m b
  obtain ⟨e,u⟩ := onto (fun _ => T.one)
  obtain ⟨mul,h⟩ := CosetWords.finite_selection
    (fun x (v : Fin n → Fin n) => ∀ y i, F (v y) i = T.mul (F x i) (F y i)) (by
      intro x
      apply CosetWords.finite_selection (fun y z => ∀ i, F z i = T.mul (F x i) (F y i))
      exact fun y => onto (fun i => T.mul (F x i) (F y i)))
  obtain ⟨inv,g⟩ := CosetWords.finite_selection
    (fun x y => ∀ i, F y i = T.inv (F x i)) (fun x => onto (fun i => T.inv (F x i)))
  let G : FinGroup n := {
    one := e, mul := mul, inv := inv
    mul_assoc := fun x y z => inj _ _ (by intro i;rw [h,h,h,h,T.mul_assoc])
    mul_one := fun x => inj _ _ (by intro i;rw [h,u,T.mul_one])
    one_mul := fun x => inj _ _ (by intro i;rw [h,u,T.one_mul])
    mul_inv := fun x => inj _ _ (by intro i;rw [h,g,T.mul_inv,u])
    inv_mul := fun x => inj _ _ (by intro i;rw [h,g,T.inv_mul,u]) }
  exact ⟨n,G,fun i x => F x i,⟨fun i x y => h x y i,inj⟩,onto⟩

theorem generate (G : FinGroup n) (W : Fin a → Fin n) :
    ∃ m, ∃ T : FinGroup m, ∃ S : Fin a → Fin m, ∃ f : Fin m → Fin n,
      Generated T S ∧ KernelTests.Hom T G f ∧ (∀ x y, f x = f y → x = y) ∧ ∀ i, f (S i) = W i := by
  obtain ⟨T,f,d,num,hom⟩ := Section.subgroup (span_subgroup G W)
  refine ⟨_,T,fun i => d (W i),f,?_,hom,num.inj,fun i => num.decode _ (in_span _ _ _)⟩
  intro x
  obtain ⟨w,e⟩ := num.valid x
  refine ⟨w,?_⟩
  rw [← Stabilize.map_eval (span_subgroup G W) (p:=d) _ (in_span G W),e,num.encode]
  intro x y hx hy
  apply num.inj
  rw [num.decode _ ((span_subgroup G W).2.1 _ _ hx hy),hom,num.decode _ hx,num.decode _ hy]

end

section
open SWP.Section (Hom)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Model)
variable {a b c d e f h k l m n p q r t u v B C L R : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {A₀ B₀ : Nat → List Model} {i j : Nat} {W : Fin a → Fin n}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
variable {F : Action G r}
variable {S : Fin 2 → Fin n}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.Powers (in_span span_subgroup)
open SWP.EdgeRead (Generated)
variable {E : Fin b → Fin n → Fin m} {Y : Fin b → Fin 2 → Fin m}

/-! ## The two simultaneous generators and their actual transition images -/

structure Joint (G : FinGroup n) (S : Fin 2 → Fin n) (T : FinGroup m)
    (E : Fin b → Fin n → Fin m) (Y : Fin b → Fin 2 → Fin m) : Prop extends Product G T E where
  generates : Generated G S
  letters : ∀ i j, E i (S j) = Y i j

theorem joint (T : FinGroup m) (Y : Fin b → Fin 2 → Fin m) :
    ∃ n, ∃ G : FinGroup n, ∃ S E, Joint G S T E Y := by
  obtain ⟨n,V,X,h,e⟩ := product T b
  obtain ⟨W,hw⟩ := CosetWords.finite_selection
    (fun j g => ∀ i, X i g = Y i j) (fun j => e (fun i => Y i j))
  obtain ⟨n₀,G,S,f,gen,hom,inj,letters⟩ := generate V W
  refine ⟨n₀,G,S,fun i x => X i (f x),⟨⟨?_,?_⟩,gen,?_⟩⟩
  · intro i x y
    dsimp only
    rw [hom,h.hom i]
  · exact fun x y a => inj _ _ (h.separate _ _ a)
  intro i j
  rw [letters,hw]

def induced (F : Action T r) (p : KernelTests.Hom G T π) : Action G r where
  act x := F.act (π x)
  one := by intro i;rw [p.one,F.one]
  mul := by intro g h i;rw [p g h,F.mul]

theorem image_group (hom : KernelTests.Hom G T π) :
    ∃ u, ∃ R : FinGroup u, ∃ (p : Fin n → Fin u) (a : Fin u → Fin m),
      Epi G R p ∧ KernelTests.Hom R T a ∧ (∀ x y, a x = a y → x = y) ∧ ∀ x, a (p x) = π x := by
  have h : Hom G Whole T π := fun x y _ _ => hom x y
  let _ : DecidablePred (Image π Whole) := fun z => existsDec (fun x => Whole x ∧ π x = z)
  obtain ⟨R,a,d,num,inc⟩ := Section.subgroup (h.group (whole_subgroup G))
  have hits (x) : a (d (π x)) = π x := num.decode _ ⟨x,trivial,rfl⟩
  refine ⟨_,R,fun x => d (π x),a,⟨?_,?_⟩,inc,num.inj,hits⟩
  · intro x y
    apply num.inj
    rw [hits,inc,hits,hits,hom]
  intro z
  obtain ⟨x,_,e⟩ := num.valid z
  exact ⟨x,(congrArg d e).trans (num.encode _)⟩

/-! ## Representing exactly the transition groups of a family -/

structure Transition (G : FinGroup n) (S : Fin 2 → Fin n) (C : ∀ d, Table (Fin d) → Prop)
    (T : FinGroup m) (F : Action T r) (π : Fin n → Fin m) : Prop where
  onto : Epi G T π
  faithful : Faithful F Whole
  table : ∃ t, C r t ∧ Tracks F (fun i => π (S i)) t

structure Jointly (G : FinGroup n) (S : Fin 2 → Fin n) (C : ∀ d, Table (Fin d) → Prop) : Prop where
  generated : Generated G S
  represents : Represents G S C
  separates : ∀ x, (∀ {m r} {T : FinGroup m} (F : Action T r) (π : Fin n → Fin m),
    Transition G S C T F π → π x = T.one) → x = G.one

def Small (k : Nat) (C : ∀ d, Table (Fin d) → Prop) :=
  ∀ d t, C d t → d ≤ k

def Covered (G : FinGroup n) (S : Fin 2 → Fin n) (C : ∀ d, Table (Fin d) → Prop)
    (k : Nat) (A B : Nat → List Model) :=
  ∀ {m r} {T : FinGroup m} (F : Action T r) (π : Fin n → Fin m),
    Transition G S C T F π → Termination.Covers T k A B

theorem Jointly.assignments (j : Jointly G S cases₀) (le : Small k cases₀)
    (cov : Covered G S cases₀ k A₀ B₀) : Termination.Assignments G k A₀ B₀ := by
  intro x h
  apply j.separates x
  intro m r T F π w
  obtain ⟨t,h₀,_⟩ := w.table
  exact h π F w.onto w.faithful (le _ _ h₀) (cov F π w)

theorem Transition.generated {F : Action T r}
    (p : Transition G S cases₀ T F π) (j : Jointly G S cases₀) :
    Generated T (fun i => π (S i)) := by
  intro x
  obtain ⟨y,rfl⟩ := p.onto.onto x
  obtain ⟨w,rfl⟩ := j.generated y
  exact ⟨w,TempLabels.map_eval p.onto S w⟩

theorem restricted (p : KernelTests.Hom G T π) {A : Action T r}
    (inj : ∀ x y, π x = π y → x = y) (h : Faithful A Whole) :
    Faithful (induced A p) Whole :=
  fun x _ a => inj _ _ ((h (π x) trivial a).trans p.one.symm)

/-! ## The joint subgroup of an indexed family of actions of equal degree -/

structure Indexed (C : ∀ d, Table (Fin d) → Prop) (F : Action T k)
    (Y : Fin b → Fin 2 → Fin m) : Prop where
  degree : ∀ d t, C d t → d = k
  actual : ∀ i, ∃ t, C k t ∧ Tracks F (Y i) t
  all : ∀ t, C k t → ∃ i, Tracks F (Y i) t

theorem Joint.realize {F : Action T k} (j : Joint G S T E Y)
    (d : Indexed cases₀ F Y) (faith : Faithful F Whole) : Jointly G S cases₀ := by
  refine ⟨j.generates,?_,?_⟩
  · intro r t a
    obtain rfl := d.degree r t a
    obtain ⟨i,h⟩ := d.all _ a
    refine ⟨induced F (j.hom i),?_⟩
    intro l x
    change F.act (E i (S l)) x = _
    rw [j.letters,h]
  intro g test
  apply j.separate
  intro i
  obtain ⟨r,R,π,f,e,inc,inj,link⟩ := image_group (j.hom i)
  obtain ⟨t,b,h⟩ := d.actual i
  have x : Transition G S cases₀ R (induced F inc) π := by
    refine ⟨e,restricted inc inj faith,t,b,?_⟩
    intro l p
    change F.act (f (π (S l))) p = _
    rw [link,j.letters,h]
  rw [← link,test _ _ x,inc.one,(j.hom i).one]

def atDegree (k : Nat) (d) (t : Table (Fin d)) := d = k ∧ PermTable t

def table (F : Action G r) (S : Fin 2 → Fin n) : Table (Fin r) :=
  fun x a => F.act (S (ix a)) x

theorem table_perm (F : Action G r) (S : Fin 2 → Fin n) : PermTable (table F S) :=
  fun a => ⟨F.inj (S (ix a)),fun x => ⟨_,F.redo (S (ix a)) x⟩⟩

theorem table_action (F : Action G r) (S : Fin 2 → Fin n) : Tracks F S (table F S) := by
  intro i j
  rw [table,ix_letter]

theorem full_tracks (full : Transport.Full F) (p : PermTable s₀) :
    ∃ S, Tracks F S s₀ :=
  CosetWords.finite_selection (fun i g => ∀ j, F.act g j = s₀ j (letter i))
    (fun i => full _ (p (letter i)).1)

end

section
open SWP.Support (Action)
open SWP.Schedule (Model)
variable {n k : Nat} {G : FinGroup n} {S : Fin 2 → Fin n} {C : ∀ d, Table (Fin d) → Prop}
  {A B : Nat → List Model}

/-! ## Separation by projections of a given degree

The root construction uses only generation and separation. A simultaneous
group for any family padded to degree k satisfies both conditions, even if
the family omits some degree-k permutation tables. -/

structure Separating (G : FinGroup n) (S : Fin 2 → Fin n) (k : Nat) : Prop where
  generated : EdgeRead.Generated G S
  separates : ∀ x, (∀ {m r} {T : FinGroup m} (F : Action T r) (π : Fin n → Fin m),
    Transition G S (atDegree k) T F π → π x = T.one) → x = G.one

theorem Jointly.of_degree (j : Jointly G S C) (size : ∀ d t, C d t → d = k) :
    Separating G S k := by
  refine ⟨j.generated,?_⟩
  intro x h
  apply j.separates
  intro m r T F π a
  obtain ⟨t,p,_⟩ := a.table
  let Y := fun i => π (S i)
  exact h F π ⟨a.onto,a.faithful,table F Y,⟨size _ _ p,table_perm _ _⟩,table_action _ _⟩

theorem Jointly.separating (j : Jointly G S (atDegree k)) : Separating G S k :=
  ⟨j.generated,j.separates⟩

theorem Separating.assignments (j : Separating G S k) (small : Small k (atDegree k))
    (cov : Covered G S (atDegree k) k A B) : Termination.Assignments G k A B := by
  intro x h
  apply j.separates
  intro m r T F π w
  obtain ⟨t,h₀,_⟩ := w.table
  exact h π F w.onto w.faithful (small _ _ h₀) (cov F π w)

end

section
open SWP.Section (Hom)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Model)
variable {a b c d e f h k l m n p q r t u v B C L R : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {A₀ B₀ : Nat → List Model} {i j : Nat} {W : Fin a → Fin n}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
variable {F : Action G r}
variable {S : Fin 2 → Fin n}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.Powers (in_span span_subgroup)
open SWP.EdgeRead (Generated)
variable {E : Fin b → Fin n → Fin m} {Y : Fin b → Fin 2 → Fin m}

/-! ## All binary permutation tables in one finite group -/

theorem symmetric (k) : ∃ n, ∃ T : FinGroup n, ∃ F : Action T k,
    Faithful F Whole ∧ Transport.Full F := by
  obtain ⟨m,T,F,inj,full⟩ := Gain.symmetric k
  exact ⟨m,T,F,fun x _ a => inj _ _ (fun i => (a i).trans (F.one i).symm),full⟩

theorem universal (k) :
    ∃ n, ∃ G : FinGroup n, ∃ S, Jointly G S (atDegree k) := by
  obtain ⟨m,T,F,faith,full⟩ := symmetric k
  obtain ⟨b,Y,_,onto⟩ := Gain.vectors m 2
  obtain ⟨n,G,S,E,j⟩ := joint T Y
  refine ⟨n,G,S,j.realize (F:=F) ⟨fun _ _ h => h.1,?_,?_⟩ faith⟩
  · intro i
    exact ⟨table F (Y i),⟨rfl,table_perm _ _⟩,table_action _ _⟩
  intro t p
  obtain ⟨L,u⟩ := full_tracks full p.2
  obtain ⟨i,v⟩ := onto L
  refine ⟨i,?_⟩
  intro l x
  rw [v,u]

theorem finite (same : ∀ d t, cases₀ d t → d = k)
    (list : Fin b → Table (Fin k)) (actual : ∀ i, cases₀ k (list i))
    (perms : ∀ i, PermTable (list i))
    (all : ∀ t, cases₀ k t → ∃ i, ∀ x l, list i x l = t x l) :
    ∃ n, ∃ G : FinGroup n, ∃ S, Jointly G S cases₀ := by
  obtain ⟨m,T,F,faith,full⟩ := symmetric k
  obtain ⟨Y,h⟩ := CosetWords.finite_selection (fun i S => Tracks F S (list i))
    (fun i => full_tracks full (perms i))
  obtain ⟨n,G,S,E,j⟩ := joint T Y
  refine ⟨n,G,S,j.realize (F:=F) ⟨same,fun i => ⟨_,actual i,h i⟩,?_⟩ faith⟩
  intro t p
  obtain ⟨i,e⟩ := all t p
  exact ⟨i,fun l x => (h i _ _).trans (e _ _)⟩

end

end SWP.Reduce
