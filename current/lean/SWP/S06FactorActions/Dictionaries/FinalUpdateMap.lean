import SWP.S06FactorActions.Dictionaries.Bands
import SWP.S06FactorActions.Dictionaries.Successive

/-! # Simultaneous transport of trials over homomorphisms -/

namespace SWP.FinalUpdate
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small)
open SWP.AltLoops (product)
open SWP.Compression (Evaluation Trial subproduct)
open SWP.OrbitPull (Node)
open SWP.Powers (Span span_subgroup in_span word_in)
open SWP.Gate (Bound)
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog)
variable {n m a b c d f l r K u v h j k t s e w N B : Nat} {G : FinGroup n} {T : FinGroup m}
  {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G K} {A : Action T d}
  {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {W : Dictionary a r} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

section
variable {Y : Fin a → Fin m} {Z : Fin r → Fin n} {Z' : Fin r → Fin m}

theorem positive (hom : KernelTests.Hom G T ψ) (eq : ∀ i, ψ (S i) = Y i)
    (w : PositiveWord a) : ψ (evalPositive G S w) = evalPositive T Y w := by
  rw [← evalPositive_asSigned,← evalPositive_asSigned]
  exact CosetWords.map_eval G T ψ hom S Y eq _

theorem sub (hom : KernelTests.Hom G T ψ) (eq : ∀ i, ψ (Z i) = Z' i)
    (v : Signature.Vec r) : ψ (subproduct G r Z v) = subproduct T r Z' v := by
  induction r with
  | zero => exact hom.one
  | succ r ih =>
    rw [subproduct,subproduct]
    dsimp only
    split
    · rw [hom,eq,ih (Z':=fun i => Z' i.castSucc) (fun i => eq i.castSucc)]
    exact ih (fun i => eq i.castSucc) _

def letters (G : FinGroup n) (S : Fin a → Fin n) (W : Dictionary a r)
    (xs : List (Trial a r)) (j : Fin xs.length) :=
  Compression.value G S (val G S W) (xs.get j)

theorem transfer (hom : KernelTests.Hom G T ψ) (eq : ∀ i, ψ (S i) = Y i)
    (W : Dictionary a r) (xs : List (Trial a r)) (j) :
    ψ (letters G S W xs j) = letters T Y W xs j := by
  rw [letters,letters,Compression.value,Compression.value,hom.conj,positive hom eq]
  exact congrArg _ (sub hom (Z':=val T Y W) (fun i => positive hom eq (W i)) _)

def Captures (G : FinGroup n) (S : Fin a → Fin n) (W : Dictionary a r)
    (xs : List (Trial a r)) :=
  ∀ i g, Span G S g → Span G (letters G S W xs) (conjugate G g (val G S W i))

theorem Captures.image {xs : List (Trial a r)} (cap : Captures G S W xs)
    (hom : KernelTests.Hom G T ψ) (eq : ∀ i, ψ (S i) = Y i) : Captures T Y W xs := by
  rintro i _ ⟨u,rfl⟩
  obtain ⟨w,h⟩ := cap i (evalWord G S u) ⟨u,rfl⟩
  refine ⟨w,?_⟩
  have z := congrArg ψ h
  rw [CosetWords.map_eval G T ψ hom _ _ (transfer hom eq W xs),hom.conj,
    CosetWords.map_eval G T ψ hom _ _ eq] at z
  exact z.trans (congrArg _ (positive hom eq (W i)))

end

/-! ## One trial list for every tuple in the ambient permutation group -/

def Sound (G : FinGroup n) (S : Fin a → Fin n) (W : Dictionary a r)
    (E : Evaluation a r B) :=
  ∀ xs, (∀ g, E.span xs g ↔ Compression.Closure E.G E.R g) → Captures G S W xs

theorem evaluation (fit : n ≤ 2^B) (G : FinGroup n) (S : Fin a → Fin n)
    (W : Dictionary a r) : ∃ E : Evaluation a r B, Sound G S W E := by
  let _ := Minimal.spanDec G S
  obtain ⟨T,π,δ,table,hom⟩ := Section.subgroup (span_subgroup G S)
  let Y := fun i => δ (S i)
  have eq (i) : π (Y i) = S i := table.decode _ (in_span _ _ i)
  have gen : CosetWords.SignedGenerates T Y := by
    intro g
    obtain ⟨w,e⟩ := table.valid g
    exact ⟨w,table.inj _ _ ((CosetWords.map_eval T G π hom Y S eq w).trans e)⟩
  let E : Evaluation a r B := ⟨_,T,Y,val T Y W,gen,
    Nat.le_trans (SimultaneousLinear.count π table.inj) fit⟩
  refine ⟨E,?_⟩
  intro xs all
  apply Captures.image (G:=T) (S:=Y) _ hom eq
  intro i g _
  exact (all _).mpr (Compression.conjugates T (val T Y W) i g)

def count (K a : Nat) := 8*K^2*(2*K^2+1)*(1+K^2*a)

theorem for_table (G : FinGroup n) (size : n ≤ 2^(K^2)) (big : 2 ≤ K)
    (alpha : a ≤ K^h) (W : Dictionary a r) :
    ∃ xs : List (Trial a r), xs.length = count K a ∧
      (∀ z ∈ xs, z.1.1.length < K^(h+26)) ∧ ∀ S, Captures G S W xs := by
  obtain ⟨N,V,inj,onto⟩ := Gain.vectors n a
  have bound : N ≤ 2^(K^2*a) := by
    rw [Nat.pow_mul]
    apply Nat.le_trans _ (Nat.pow_le_pow_left size a)
    exact SimultaneousLinear.count (fun j => SimultaneousLinear.code _ _ (V j))
      (fun i j e => inj _ _ (SimultaneousLinear.read e))
  have room : n ≤ 2^(2*K^2) := Nat.le_trans size (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  obtain ⟨E,p⟩ := CosetWords.finite_selection _ (fun i => evaluation room G (V i) W)
  obtain ⟨xs,len,sub,all⟩ := Compression.uniform E bound
  refine ⟨xs,len.trans (Compression.bound_batches _ _),?_,?_⟩
  · exact fun z hz => Nat.lt_of_lt_of_le (Compression.length_bound (sub z hz)).1
      (Compression.polynomial big alpha)
  intro S
  obtain ⟨i,e⟩ := onto S
  exact (p i xs (all i)).image (ψ:=id) (fun _ _ => rfl) e

/-! ## Universal conjugators for action quotients detected on K points -/

def Detected (K : Nat) (G : FinGroup n) (ψ : Fin n → Fin m) :=
  ∃ F : Action G K, ∀ x y, (∀ i, F.act x i = F.act y i) → ψ x = ψ y

def Realizes (G : FinGroup n) (S : Fin a → Fin n) (W : Dictionary a r)
    (ψ : Fin n → Fin m) (xs : List (Trial a r)) :=
  ∀ i g, ∃ p : SignedWord xs.length,
    ψ (evalWord G (letters G S W xs) p) = ψ (conjugate G g (val G S W i))

theorem realize {A : Action T K} {xs : List (Trial a r)}
    (full : Transport.Full A) (faith : ∀ x y, (∀ i, A.act x i = A.act y i) → x = y)
    (all : ∀ Y, Captures T Y W xs) (gen : CosetWords.SignedGenerates G S)
    {ρ : Fin n → Fin l} (det : Detected K G ρ) : Realizes G S W ρ xs := by
  obtain ⟨F,detect⟩ := det
  obtain ⟨f,eq⟩ := CosetWords.finite_selection (fun g x => ∀ i, A.act x i = F.act g i)
    (fun g => full _ (F.inj g))
  have hom : KernelTests.Hom G T f := by
    intro x y
    apply faith
    intro i
    rw [eq,A.mul,eq,eq,F.mul]
  let Y := fun z => f (S z)
  have map (z) : f (S z) = Y z := rfl
  intro i g
  obtain ⟨u,rfl⟩ := gen g
  obtain ⟨p,h⟩ := all Y i _ ⟨u,rfl⟩
  have e : f (evalWord G (letters G S W xs) p) =
      f (conjugate G (evalWord G S u) (val G S W i)) := by
    rw [CosetWords.map_eval G T f hom _ _ (transfer hom map W xs),hom.conj,
      CosetWords.map_eval G T f hom _ _ map,h,val,val,positive hom map]
  refine ⟨p,detect _ _ ?_⟩
  intro j
  rw [← eq,← eq,e]

def Universal (K : Nat) (W : Dictionary a r) (xs : List (Trial a r)) :=
  ∀ n m (G : FinGroup n) (S : Fin a → Fin n) (ψ : Fin n → Fin m),
    CosetWords.SignedGenerates G S → Detected K G ψ → Realizes G S W ψ xs

theorem conjugators (big : 2 ≤ K) (alpha : a ≤ K^h) (W : Dictionary a r) :
    ∃ xs : List (Trial a r), xs.length = count K a ∧
      (∀ z ∈ xs, z.1.1.length < K^(h+26)) ∧ Universal K W xs := by
  obtain ⟨n,G,A,faith,full⟩ := Gain.symmetric K
  have f : Faithful A CosetWords.Whole := fun x _ h => faith _ _ (fun i => (h i).trans (A.one _).symm)
  have le := Nat.le_trans (Primitive.faith_order f) (OrbitAction.factorial K)
  obtain ⟨xs,len,short,good⟩ := for_table G le big alpha W
  exact ⟨xs,len,short,fun _ _ _ _ _ gen det => realize full faith good gen det⟩

section
variable {size : Fin s → Nat} {Q : ∀ a, FinGroup (size a)} {π : ∀ a, Fin n → Fin (size a)}

/-! ## The given orbit action is detected by one polynomial degree action -/

theorem detected [DecidablePred H] (z : Node G H T ψ P θ)
    (fam : OrbitAction.Family G Q π) (pos : 0 < z.b)
    (U : ∀ a, Action (Q a) K) (faith : ∀ a, Faithful (U a) CosetWords.Whole) :
    Detected K G ψ := by
  obtain ⟨i,⟨A,σ,w,_,law⟩,_⟩ := OrbitAction.assignment z.coord fam pos
  have ep := fam.ep i
  let F : Action G K := ⟨fun x => (U i).act (π i x),
    fun x => by rw [ep.one,(U i).one],
    fun x y j => by rw [ep.map_mul,(U i).mul]⟩
  refine ⟨F,fun x y e => ?_⟩
  let r := G.mul (G.inv y) x
  have eq : π i r = (Q i).one := by
    apply faith _ _ trivial
    intro j
    have e : (U i).act (π i x) j = (U i).act (π i y) j := e j
    unfold r
    rw [ep.map_mul,(U i).mul,e,← (U i).mul,← ep.map_mul,G.inv_mul,ep.one,(U i).one]
  have kernel : ψ r = T.one := by
    apply (z.kernel r).mpr
    intro j v hv
    have e := law r j v hv
    rw [eq,A.one,w.one] at e
    exact e.symm
  have h : G.mul y r = x := by
    unfold r
    rw [← G.mul_assoc,G.mul_inv,G.one_mul]
  rw [← h,z.action.map_mul,kernel,T.mul_one]

end

section

/-! ## Rebuild the loop alphabet from one list of positive conjugators -/

def words (xs : List (Trial a r)) : List (PositiveWord a) :=
  [] :: xs.map (fun z => z.1.1)

set_option genInjectivity false in
structure Plan (K h : Nat) (J : Dictionary a a) (U : Dictionary a c) where
  xs : List (Trial a a)
  idx : Loops.Indexes (Loops.alphabet J (words xs)) U
  sub : ∀ i, U i ∈ Loops.alphabet J (words xs)
  covers : Universal K (Loops.err J) xs
  size : c ≤ (count K a + 1)*(a+1)
  short : ∀ v, Small J v → Small U ((K^(h+26)+1)*(v+1))

theorem plan (big : 2 ≤ K) (alpha : a ≤ K^h) (J : Dictionary a a) :
    ∃ c, ∃ U : Dictionary a c, Nonempty (Plan K h J U) := by
  obtain ⟨xs,len,short,all⟩ := conjugators big alpha (Loops.err J)
  have fit (w) (hw : w ∈ words xs) : w.length ≤ K^(h+26) := by
    cases hw with
    | head => exact Nat.zero_le _
    | tail _ mem =>
      obtain ⟨z,hz,rfl⟩ := Sweep.mem_map_cases mem
      exact Nat.le_of_lt (short z hz)
  obtain ⟨U,sub,idx⟩ := AltInvert.index (Loops.alphabet J (words xs)) rfl
  refine ⟨_,U,⟨⟨xs,idx,sub,all,?_,fun _ sv i => Loops.bound sv fit (sub i)⟩⟩⟩
  have eq : (words xs).length = count K a + 1 := by
    change (xs.map (fun z => z.1.1)).length+1 = _
    rw [List.length_map,len]
  exact Nat.le_trans (Loops.count J (words xs)) (Nat.mul_le_mul_right _ (Nat.le_of_eq eq))

variable {U : Dictionary a c}

theorem Plan.inside (p : Plan K h J U) (h : SimpleQuotients.Normal G H)
    (err : Loops.Errors G S H J) (i) : H (val G S U i) :=
  Loops.all h err (p.sub i)

theorem Plan.trial (p : Plan K h J U) (G : FinGroup n) (S : Fin a → Fin n) (j) :
    Span G (val G S U) (letters G S (Loops.err J) p.xs j) := by
  let z := p.xs.get j
  let g := evalPositive G S z.1.1
  let N := fun y => Span G (val G S U) (conjugate G g y)
  have sub := span_subgroup G (val G S U)
  have stable : FiniteSubgroup G N := by
    unfold N
    refine ⟨?_,?_,?_⟩
    · dsimp only
      rw [conjugate_identity]
      exact sub.1
    · intro x y hx hy
      rw [conjugate_product]
      exact sub.2.1 _ _ hx hy
    intro x hx
    rw [conjugate_inverse]
    exact sub.2.2 _ hx
  have mem : z.1.1 ∈ words p.xs :=
    .tail _ (Sweep.mem_map_of (List.get_mem p.xs j) (fun z => z.1.1))
  apply Compression.subproduct_in stable (R:=val G S (Loops.err J)) _ z.2
  intro i
  obtain ⟨w,_,eq⟩ := Loops.signed p.idx mem i
  exact ⟨w,eq n G S⟩

theorem Plan.cover (p : Plan K h J U) (gen : CosetWords.SignedGenerates G S)
    (det : Detected K G ψ) (i g) :
    ∃ w : SignedWord c, ψ (evalWord G (val G S U) w) =
      ψ (conjugate G g (val G S (Loops.err J) i)) := by
  obtain ⟨t,eq⟩ := p.covers n m G S ψ gen det i g
  obtain ⟨w,e⟩ := word_in (span_subgroup G (val G S U)) (p.trial G S) t
  exact ⟨w,(congrArg ψ e).trans eq⟩

end

section
open SWP.AltLoops (faults projected Extends)
variable {U : Dictionary a c} {z : Node G H T ψ P θ} {ρ : Fin z.b → Fin n → Fin z.d}
  {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## Each live orbit gives generators in every simple projection -/

theorem same (e : Extends z ρ) (i) (hx : product ψ H x) (h : ψ x = ψ y) :
    ρ i x = ρ i y := by
  obtain ⟨v,hv,eq⟩ := hx
  exact (e i _ _ hv eq.symm).trans (e i _ _ hv (eq.trans h).symm).symm

theorem Plan.project (p : Plan K h J U) (e : Extends z ρ)
    (gen : CosetWords.SignedGenerates G S) (det : Detected K G ψ)
    (err : Loops.Errors G S (product ψ H) J) (i j g) :
    Span z.T (projected G S U ρ i) (ρ i (conjugate G g (faults G S J j))) := by
  have inside := p.inside e.frame.normal err
  obtain ⟨w,eq⟩ := p.cover gen det j g
  have mem := word_in e.frame.normal.1 inside w
  have pr := same e i mem eq
  rw [Triples.project e.frame.normal.1 (e.frame.hom i) inside] at pr
  exact ⟨w,pr⟩

theorem Plan.live (p : Plan K h J U) (e : Extends z ρ)
    (gen : CosetWords.SignedGenerates G S) (det : Detected K G ψ)
    (err : Loops.Errors G S (product ψ H) J)
    {k : Fin z.b} {j : Fin a} (ne : ρ k (faults G S J j) ≠ z.T.one) (i) :
    CosetWords.SignedGenerates z.T (projected G S U ρ i) := by
  obtain ⟨g,eq⟩ := e.frame.trans k i
  let y := conjugate G g (faults G S J j)
  have mem : product ψ H y := (e.frame.normal.2 g _).mpr (err j)
  have nz : ρ i y ≠ z.T.one := e.frame.shift (err j) ne eq
  have conj (t) : Span z.T (projected G S U ρ i) (conjugate z.T t (ρ i y)) := by
    obtain ⟨u,hu,et⟩ := (z.coord.onto i).surj t
    have eu := (e i u u hu rfl).trans et
    have pu : product ψ H u := ⟨u,hu,rfl⟩
    rw [← eu,← (e.frame.hom i).conj e.frame.normal.1 pu mem]
    unfold y
    rw [← conjugate_mul]
    exact p.project e gen det err i j _
  intro x
  obtain ⟨w,rfl⟩ := Powers.conjugates_generate z.coord.simple.2 nz x
  exact word_in (span_subgroup z.T _) conj w

theorem Plan.allowed (p : Plan K h J U) (e : Extends z ρ)
    (gen : CosetWords.SignedGenerates G S) (det : Detected K G ψ)
    (err : Loops.Errors G S (product ψ H) J) (model : Gate.Modelled V z.T) (i) :
    Bands.Allowed c V z.d z.T (projected G S U ρ i) := by
  rcases AltLoops.dichotomy z.T ρ err with ⟨k,j,ne⟩|silent
  · exact Or.inr ⟨model,z.coord.simple,p.live e gen det err ne i⟩
  exact Or.inl (fun j => (p.inside e.frame.kernel silent j).2 i)

end

section
open SWP.AltLoops (faults projected Extends)
variable {U : Dictionary a c} {z : Node G H T ψ P θ} {ρ : Fin z.b → Fin n → Fin z.d}
  {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## Choose one inverse dictionary over the model list and all trivial readings -/

structure Models (Φ : Bands.Fields) (K h : Nat) {b : Nat} {ord : Fin b → Nat}
    (V : ∀ i, FinGroup (ord i)) : Prop where
  few : b ≤ K^h
  simple : ∀ i, SimpleQuotients.NonabelianSimple (V i)
  two : ∀ i, Readout.Two (V i)
  ore : ∀ i, Mixed.Ore (V i)
  each : ∀ i, Bands.Eligible Φ K h (V i)

def width (h : Nat) := (3+2+(1+2+0+1)+(0+(2+h)+1)+0+1)+(h+0+1)

theorem Plan.width_bound (p : Plan K h J U) (big : 2 ≤ K) (alpha : a ≤ K^h) :
    c ≤ K^(width h) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl 1⟩
  have two : Bound K 1 2 := Bound.num big (by decide)
  have eight : Bound K 3 8 := Bound.num big (by decide)
  have sq : Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  have x : Bound K h a := ⟨alpha⟩
  have n := ((eight.prod sq).prod ((two.prod sq).plus one big)).prod
    (one.plus (sq.prod x) big)
  exact Nat.le_trans p.size (((n.plus one big).prod (x.plus one big)).le)

def rate (h : Nat) := Bands.scale (width h + h)
def limit (K h : Nat) := 2^(rate h*(ceilLog K*ceilLog K))

variable {Φ : Bands.Fields}

theorem Plan.inverse (p : Plan K h J U) (big : 2 ≤ K) (alpha : a ≤ K^h)
    (models : Models Φ K h V) :
    ∃ I : Dictionary c c, Small I (limit K h) ∧
      ∀ n (G : FinGroup n) S, Bands.Allowed c V n G S → Succeeds G S I := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have len := Nat.le_trans (p.width_bound big alpha)
    (Nat.pow_le_pow_right pos (Nat.le_add_right _ h))
  have few := Nat.le_trans models.few (Nat.pow_le_pow_right pos (Nat.le_add_left _ (width h)))
  obtain ⟨v,cost,I,eq,good⟩ := Bands.uniform big len few models.simple models.two models.ore
    (fun i => (models.each i).weaken pos (Nat.le_add_left _ _))
  refine ⟨I,fun i => Nat.le_trans (Nat.le_of_eq (eq i)) (Nat.le_trans (Nat.le_succ _) cost),?_⟩
  intro n G S allowed i
  rw [good n G S allowed i,G.mul_inv]

end

end SWP.FinalUpdate
