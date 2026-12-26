import SWP.S07OrbitRouting.Routing.LastTreeSolution

/-! # One final update with explicit length and exponent bounds -/

namespace SWP.LastTree
open SWP.PositiveWalk SWP.Counting
open SWP.Earlier (Orbit Prior Tags)
open SWP.ExtraCalls (Keys Parent Weights)
open SWP.Periods (Test Tree PeriodTree Admissible)
open SWP.Schedule (Step)
open SWP.TwoLeaves (Closed Visit Indexed Ordinary OddPart)
open SWP.AltInvert (Dictionary)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h i j l m n q r s t u v w B C K L M N Q R : Nat} {G : FinGroup n}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {F : Fin r → Nat}
  {Z : Keys O q} {Y : Keys O Q} {tag : Fin q → Nat} {x y z : Fin r} {A A₀ A₁ A₂ : Fin q → Prop}
  {side : Bool} {I J : Dictionary b b} {test : Test} {tr tr₀ tr₁ : Tree}

section
variable {W : Dictionary b a} {Φ : Bands.Fields} {ord : Fin c → Nat} {V : ∀ i, FinGroup (ord i)}
  {pt : ∀ x, RecordRead.Point (O x) K} {gen : EdgeRead.Generated G S}
open Successive (Short Alphabet)
open FinalUpdate (Models coefficient Costs Point)
open AltLoops (Preserves)

theorem overhead (big : 2 ≤ K) (price : Costs K C I J)
    (short : Short I (L*(ceilLog K*ceilLog K))) :
    Short J ((C+(L+1))*(ceilLog K*ceilLog K)) := by
  obtain ⟨v,hv,le⟩ := price _ short.small
  have sq := Nat.mul_pos (DyadicCalendar.ceilLog_positive big) (DyadicCalendar.ceilLog_positive big)
  intro i
  apply Nat.le_trans (Nat.succ_le_succ (hv i))
  apply Nat.le_trans le
  rw [Nat.add_mul,Nat.pow_add,Nat.add_mul,Nat.one_mul]
  apply Nat.mul_le_mul_left
  have grow := Nat.pow_le_pow_right (n:=2) (by decide)
    (Nat.add_le_add_left sq (L*(ceilLog K*ceilLog K)))
  apply Nat.le_trans _ grow
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_le_add_left (Nat.pow_pos (by decide)) _

theorem enlarge (models : Models Φ K h V) (big : 2 ≤ K) : Models Φ K (h+82) V := by
  have le := Nat.pow_le_pow_right (n:=K) (Nat.lt_of_lt_of_le (by decide : 0 < 2) big)
    (Nat.le_add_right h 82)
  refine ⟨Nat.le_trans models.few le,models.simple,models.two,models.ore,?_⟩
  intro i
  rcases models.each i with p | ⟨q,d,f,g,fit,h⟩
  · exact .inl (Nat.le_trans p le)
  exact .inr ⟨q,d,f,g,Nat.le_trans fit le,h⟩

theorem Floor.bound (a : Floor K s) (le : M ≤ (K^10)^8) : 2^s*M ≤ K^82 := by
  have p := Nat.mul_le_mul a.fits le
  rw [← Nat.pow_mul,← Nat.pow_add] at p
  exact p

theorem extend (alpha : Alphabet K h W) (models : Models Φ K h V)
    (a : Floor K s) (ok : Admissible ((K^10)^8) M)
    (short : Short I (L*(ceilLog K*ceilLog K))) :
    ∃ J, Preserves I J ∧ FinalUpdate.ExtendsAll K (2^s*M) W V I J ∧
      Short J ((coefficient (h+82)+(L+1))*(ceilLog K*ceilLog K)) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.big
  have le := Nat.pow_le_pow_right pos (Nat.le_add_right h 82)
  have alpha' : Alphabet K (h+82) W :=
    ⟨alpha.big,Nat.le_trans alpha.letters le,Nat.le_trans alpha.words le,alpha.embedded⟩
  obtain ⟨J,p,all,cost⟩ := FinalUpdate.update alpha' (enlarge models alpha.big)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ok.1)
    (Nat.le_trans (a.bound ok.2.1) (Nat.pow_le_pow_right pos (Nat.le_add_left _ _))) I
  exact ⟨J,p,all,overhead alpha.big cost short⟩

/-! ## Simultaneous positive inverses on all surviving simple and auxiliary keys -/

def Available (K : Nat) (W : Dictionary b a) {ord : Fin c → Nat} (V : ∀ i, FinGroup (ord i))
    (S : Fin b → Fin n) (o : Orbit G steps) :=
  Successive.Raw W S o.node o.degree ∨ (FinalUpdate.Detected K G o.ψ ∧ Gate.Modelled V o.node.T)

theorem finish (gen : EdgeRead.Generated G S) (ready : Earlier.Setup K (O x))
    (input : Available K W V S (O x)) (a : Point M S I (O x).node)
    (all : FinalUpdate.ExtendsAll K M W V I J) : (O x).good S J := by
  apply all _ _ _ (O x).degree G _ _ _ _ _ _ (O x).node
  refine ⟨ready.fit,ready.degree,ready.bound,ready.outer,a,?_⟩
  rcases input with p | p
  · exact .inl p
  exact .inr ⟨gen,p⟩

def rate (h L : Nat) := coefficient (h+82)+(L+1)

structure Result (K h L d : Nat) (S : Fin b → Fin n) (Y : Keys O Q) (B : Fin Q → Prop)
    (F : Fin r → Nat) (I J : Dictionary b b) (s M : Nat) : Prop where
  odd : OddPart d M
  valid : Admissible ((K^10)^8) M
  floor : Floor K s
  cap : 2^s*M ≤ K^2*(K^10)^8
  keep : Preserves I J
  length : Short J (rate h L*(ceilLog K*ceilLog K))
  all : ∀ v, B v → ∀ x, Parent Y v x →
    F x ∣ M ∧ Point (2^s*M) S I (O x).node ∧ (O x).good S J

theorem inverses {B : Fin Q → Prop}
    (alpha : Alphabet K h W) (models : Models Φ K h V)
    (ready : ∀ x, Earlier.Setup K (O x)) (input : ∀ x, Available K W V S (O x))
    (sch : Projective.Schreier) (final : Final gen pt I F)
    (short : Short I (L*(ceilLog K*ceilLog K))) (closed : Closed Z A)
    (cap : ∀ u, A u → ∀ x, Parent Z u x → F x ≤ K^10)
    (X : Refinement Z Y F (K^10)) (tree : PeriodTree (K^10) steps.length tr)
    (p : Visit Y X.color tr (X.Back A) B d) :
    ∃ J s M, Result K h L d S Y B F I J s M := by
  have read := X.recorded (fun x => (final x).pos) cap
  have c : Closed Y (X.Back A) := X.closed closed
  have w := down c read sch final
  obtain ⟨M,odd,all⟩ := leaf c w (X.indexed _) (X.admissible read final.odd) tree p
  obtain ⟨s,a⟩ := floor (Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.big)
  obtain ⟨J,keep,pass,cost⟩ := extend alpha models a all.ok short
  refine ⟨J,s,M,odd,all.ok,a,Nat.mul_le_mul a.fits all.ok.2.1,keep,cost,?_⟩
  intro v h x e
  have dv := all.all _ h
  rw [read _ (inside c (fun _ h => h) p _ h) _ e] at dv
  have z := final.point a dv
  exact ⟨dv,z,finish gen (ready x) (input x) z pass⟩

end

/-! ## One extra slot per occupied level and strict depth decrease -/

theorem branching (big : 2 ≤ K) (le : e ≤ s*ceilLog K) : 2+e ≤ (2+s)*K := by
  have log := (DyadicCalendar.ceilLog_spec K).2 _ (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) big))
    (Nat.le_trans le (Nat.mul_le_mul_left _ log))

section
open Periods (period_tree)

/-! ## Total logarithmic depth and linear branching for the three period searches -/

def scale (s t : Nat) := 21*t + 58*s + 1

theorem single (big : 2 ≤ K) (le : e ≤ s*ceilLog K) (pos : 0 < R) (fit : R ≤ K^t) :
    ∃ T : Tree, PeriodTree R e T ∧ T.depth ≤ scale s t * ceilLog K := by
  have bits := Nat.le_trans fit (Successive.scale_le (DyadicCalendar.ceilLog_spec _).1 _)
  obtain ⟨T,h,cost⟩ := period_tree pos bits e
  refine ⟨T,h,Nat.le_trans cost ?_⟩
  rw [scale,Nat.add_mul,Nat.add_mul,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ le))
    (DyadicCalendar.ceilLog_positive big)

def depth (s t : Nat) := scale s t + scale s 10 + scale s 10

structure Three (K R e s t : Nat) (T U V : Tree) : Prop where
  first : PeriodTree R e T
  second : PeriodTree (K^10) e U
  third : PeriodTree (K^10) e V
  total : T.depth + U.depth + V.depth ≤ depth s t * ceilLog K
  width : 2+e ≤ (2+s)*K

theorem trees (big : 2 ≤ K) (le : e ≤ s*ceilLog K) (pos : 0 < R) (fit : R ≤ K^t) :
    ∃ T U V, Three K R e s t T U V := by
  obtain ⟨T,a,i⟩ := single big le pos fit
  have pp := Nat.pow_pos (n:=10) (Nat.lt_of_lt_of_le (by decide : 0 < 2) big)
  obtain ⟨U,b,j⟩ := single big le pp (Nat.le_refl _)
  refine ⟨T,U,U,a,b,b,?_,branching big le⟩
  rw [depth,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add i j) j

end

section
open TwoLeaves (Rest frontier below aux either_of)
open ExtraCalls (either both)

/-! ## Finite decisions and ordinary descendants at every third-tree leaf -/

structure Family (Z : Keys O q) (A : Fin q → Prop) : Prop where
  closed : Closed Z A
  idx : Indexed Z A
  cases : ∀ u, A u ∨ ¬A u

theorem Family.back (p : Family Z A) (X : Refinement Z Y F R) : Family Y (X.Back A) := by
  refine ⟨X.closed p.closed,X.indexed _,?_⟩
  intro u
  apply both (p.cases _)
  exact either (fun x => either_of (Decidable.em _) (aux _ _ _))

theorem Family.rest (p : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Family Z (Rest Z A) := by
  refine ⟨fun h e => ⟨p.closed h.1 e,below h.1 e⟩,fun _ h => p.idx _ h.1,?_⟩
  intro u
  rcases p.cases u with a | no
  · rcases (frontier p.closed p.idx p.cases pr).compare _ a with m | ⟨v,h,e⟩
    · rcases either (aux Z u) with y | no
      · exact .inr (fun b => b.2 ⟨m,y⟩)
      exact .inl ⟨a,fun b => no b.2⟩
    exact .inl ⟨a,below h e⟩
  exact .inr (fun b => no b.1)

theorem Family.child (p : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Family Z (Ordinary Z tag A test side) := by
  have r := p.rest pr
  have t := top r.closed r.idx r.cases pr
  refine ⟨TwoLeaves.ordinary_closed p.closed,fun _ h => p.idx _ h.1.1,?_⟩
  intro u
  rcases r.cases u with a | no
  · rcases t.cases u with act | no
    · rcases Decidable.em (test.answer (tag u) = side) with h | bad
      · exact .inl ⟨a,fun _ => h⟩
      exact .inr (fun b => bad (b.2 act))
    exact .inl ⟨a,fun h => (no h).elim⟩
  exact .inr (fun b => no b.1)

inductive At : Tree → Nat → Prop where
  | leaf {d : Nat} : At (.leaf d) d
  | left {test : Test} {T U : Tree} {d : Nat} : At T d → At (.fork test T U) d
  | right {test : Test} {T U : Tree} {d : Nat} : At U d → At (.fork test T U) d

/-- These are the actual two ordinary children. There are no extra calls here. -/
inductive Reach (Z : Keys O q) (tag : Fin q → Nat) :
    Tree → (Fin q → Prop) → (Fin q → Prop) → Nat → Prop where
  | leaf {d : Nat} {A : Fin q → Prop} : Reach Z tag (.leaf d) A A d
  | left {test : Test} {T U : Tree} {A B : Fin q → Prop} {d : Nat} : Reach Z tag T (Ordinary Z tag A test false) B d →
      Reach Z tag (.fork test T U) A B d
  | right {test : Test} {T U : Tree} {A B : Fin q → Prop} {d : Nat} : Reach Z tag U (Ordinary Z tag A test true) B d →
      Reach Z tag (.fork test T U) A B d

theorem At.reach (a : At tr d) (Z : Keys O q) (tag : Fin q → Nat) (A) :
    ∃ B, Reach Z tag tr A B d := by
  induction a generalizing A with
  | leaf => exact ⟨_,.leaf⟩
  | @left t T U d _ ih =>
    obtain ⟨_,p⟩ := ih (Ordinary Z tag A t false)
    exact ⟨_,.left p⟩
  | @right t T U d _ ih =>
    obtain ⟨_,p⟩ := ih (Ordinary Z tag A t true)
    exact ⟨_,.right p⟩

theorem Reach.visit (p : Reach Z tag tr A A₁ d) (fam : Family Z A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) : Visit Z tag tr A A₁ d ∧ Family Z A₁ := by
  induction p with
  | leaf => exact ⟨.leaf,fam⟩
  | left _ ih =>
    obtain ⟨v,h⟩ := ih (fam.child pr)
    exact ⟨.left (TwoLeaves.ordinary (frontier fam.closed fam.idx fam.cases pr)) v,h⟩
  | right _ ih =>
    obtain ⟨v,h⟩ := ih (fam.child pr)
    exact ⟨.right (TwoLeaves.ordinary (frontier fam.closed fam.idx fam.cases pr)) v,h⟩

end

section
open Earlier (Tags Prior Catalogue)
open Schedule (Step)
open ExtraCalls (Keys Weights Parent)
open AltInvert (Dictionary)
variable {steps : List Step} {O : Fin r → Earlier.Orbit G steps} {D₀ E₀ F₀ : Fin r → Nat}
  {xs : List (PositiveWord b)} {o : Fin r} {Z : Keys O q} {f₁ f₂ d₁ d₂ : Fin q → Nat}
  {I : Dictionary b b}
open TwoLeaves (Runs Visit Indexed)
open SWP.Periods (PeriodTree)
open Earlier (Slot Setup Plan)
open Successive (Row)
variable {P₁ P₂ : Fin N → Nat} {W : Dictionary b a} {ss : List Slot} {rs : Fin N → List (Row b)}
  {bs : Fin N → Dictionary b b} {A₀ A₁ A₂ : Fin q → Prop} {tr₀ tr₁ : Periods.Tree}
  {Φ : Bands.Fields} {ord : Fin c → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## The fixed run, its refinement and bounded positive inverses at every last leaf -/

theorem complete (input : Series.ProductInput) (sch : Projective.Schreier)
    (cat : Catalogue O) (gen : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) K)
    (tags : Tags (ceilLog K) S O xs D₀ E₀ F₀)
    (first : Weights Z (fun x => (O x).label (ceilLog K)) D₀ f₁ d₁)
    (second : Weights Z F₀ E₀ f₂ d₂)
    (labels : ∀ x, ¬2 ∣ (O x).ell) (types : ∀ x, D₀ x ≤ L)
    (runs : Runs L (K^10) P₁ P₂) (idx : Indexed Z A₀)
    (t₁ : PeriodTree L steps.length tr₀) (t₂ : PeriodTree (K^10) steps.length tr₁)
    (p : Visit Z d₁ tr₀ A₀ A₁ d) (r : Visit Z d₂ tr₁ A₁ A₂ e)
    (fam : Earlier.Family K h C s t W ss P₁ P₂ rs bs xs)
    (ready : ∀ x, Setup K (O x)) (plan : Plan (ceilLog K) W S O 0 ss)
    (alpha : Successive.Alphabet K h W) (models : FinalUpdate.Models Φ K h V)
    (available : ∀ x, Available K W V S (O x))
    (a : Family Z A₂) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (t₃ : PeriodTree (K^10) steps.length tr) :
    ∃ i F, Final gen pt (bs i) F ∧ ∃ Y : Keys O (q*K^10), ∃ X : Refinement Z Y F (K^10),
      (∀ u, A₂ u → ∀ y, Parent Z u y → D₀ y ∣ P₁ i ∧ E₀ y ∣ P₂ i ∧
        F y ≤ K^10 ∧ ∀ x, Prior O x y → (O x).good S (bs i)) ∧
      (∀ l, At tr l → ∃ B, Reach Y X.color tr (X.Back A₂) B l) ∧
      ∀ l B, Reach Y X.color tr (X.Back A₂) B l →
        Family Y B ∧ ∃ J s₀ M,
          Result K h (Successive.coeff h C s (t+t)) l S Y B F (bs i) J s₀ M := by
  obtain ⟨tags₃,read⟩ := ThirdBound.tags_exist gen pt bs
  obtain ⟨i,pass⟩ := ThirdBound.current input sch cat gen pt tags first second labels types
    runs idx t₁ t₂ p r fam ready plan read
  have pow : 0 < K^10 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.big)
  obtain ⟨Y,⟨X⟩⟩ := refine_keys Z (tags₃ i) pow
  have cap : ∀ u, A₂ u → ∀ x, Parent Z u x → tags₃ i x ≤ K^10 := by
    intro u h x key
    obtain ⟨j,e,_⟩ := (pass u h x key).2.2.2.2
    rw [e]
    exact j.isLt
  refine ⟨i,tags₃ i,read i,Y,X,?_,fun _ atLeaf => atLeaf.reach _ _ _,?_⟩
  · intro u h y key
    obtain ⟨m,n,g,_⟩ := pass u h y key
    exact ⟨m,n,cap _ h _ key,g⟩
  intro l B path
  obtain ⟨v,f⟩ := path.visit (a.back X) pr
  exact ⟨f,inverses alpha models ready available sch (pt:=pt) (gen:=gen) (read i)
    (fam.run i).cost a.closed cap X t₃ v⟩

end

end SWP.LastTree
