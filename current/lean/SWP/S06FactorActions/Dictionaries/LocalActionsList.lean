import SWP.S06FactorActions.Dictionaries.LocalActionsHits

/-! # Transfer readings and power fibre bounds to isomorphic copies -/

namespace SWP.LocalActions
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Section (Hom index)
open SWP.Support (Action)
open SWP.Affine (gp)
open SWP.CosetWords (Whole SignedGenerates diam)
variable {n m a b c d f l r K D u v h j k t q s e w L N B R Q p : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin 2 → Fin n} {H : Fin n → Prop} {F : Action G b}
  {σ : Fin n → Fin b → Fin m → Fin m} {x y : Fin n} {π : Fin n → Fin m} {z : Fin m}
set_option exponentiation.threshold 1000

section
open SWP.Extract (pack)
open SWP.AltSample (Hit)
variable {A : FinGroup a} {f : Fin a → Fin m} {ws : List (PositiveWord 2)}

theorem Supplies.iso (p : Supplies T k b R B ws)
    (e : SimpleQuotients.Epi A T f) (inj : ∀ x y, f x = f y → x = y) :
    Supplies A k b R B ws := by
  intro n G S H inst π group gen fit ep order z hit
  have hom : KernelTests.Hom A T f := e.map_mul
  have val (x) (hx : Hit A k z x) : Hit T k (f z) (f x) := by
    change gp T (f x) k = f z
    rw [← Segment.gp_map hom,show gp A x k = z from hx]
  have le := Section.card_inj f val (fun _ _ _ _ h => inj _ _ h)
  obtain ⟨v,hv⟩ := CosetWords.finite_selection _ e.onto
  have size : m ≤ a := SimultaneousLinear.count v (fun x y h =>
    (hv x).symm.trans ((congrArg f h).trans (hv y)))
  have onto : Onto G H T (fun x => f (π x)) := by
    refine ⟨?_,?_⟩
    · intro x y hx hy
      rw [ep.mul _ _ hx hy,e.map_mul]
    intro t
    obtain ⟨u,rfl⟩ := e.onto t
    obtain ⟨x,hx,rfl⟩ := ep.surj u
    exact ⟨x,hx,rfl⟩
  obtain ⟨w,hw,mem,eq⟩ := p n G S H _ group gen fit onto order (f z)
    (Nat.le_trans size (Nat.le_trans hit (Nat.mul_le_mul_left R le)))
  exact ⟨w,hw,mem,inj _ _ eq⟩

theorem squares (P : Gain.Pair a a) (L : Gain.Pair m m)
    (e : SimpleQuotients.Epi A T f) (inj : ∀ x y, f x = f y → x = y) :
    ∃ g, SimpleQuotients.Epi (square A P) (square T L) g ∧ ∀ x y, g x = g y → x = y := by
  let g := fun x => pack (f (P.left x)) (f (P.right x))
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x y
    dsimp only [g,square]
    rw [P.fst,P.snd,L.fst,L.snd,L.fst,L.snd,e.map_mul,e.map_mul]
  · intro z
    obtain ⟨x,hx⟩ := e.onto (L.left z)
    obtain ⟨y,hy⟩ := e.onto (L.right z)
    refine ⟨pack x y,?_⟩
    unfold g
    rw [P.fst,P.snd,hx,hy,L.recover]
  intro x y h
  unfold g at h
  have h₁ := congrArg L.left h
  have h₂ := congrArg L.right h
  rw [L.fst,L.fst] at h₁
  rw [L.snd,L.snd] at h₂
  exact (P.recover x).symm.trans (by rw [inj _ _ h₁,inj _ _ h₂,P.recover])

/-! ## A common binary list for the singleton and distinct-pair requirements -/

def orderBits (K : Nat) := K^2+K^2
def lengthBound (K R D : Nat) := bound (slots K) (R*R) (orderBits K) (squareCost D)
def countBound (K R : Nat) := 2*amount (slots K) (R*R) (orderBits K)

structure Both (T : FinGroup m) (k K R : Nat) (ws : List (PositiveWord 2)) : Prop where
  single : Supplies T k (slots K) (R*R) (orderBits K) ws
  pair : ∃ L : Gain.Pair m m, Supplies (square T L) k (slots K) (R*R) (orderBits K) ws

theorem Both.iso (p : Both T k K R ws)
    (e : SimpleQuotients.Epi A T f) (inj : ∀ x y, f x = f y → x = y) : Both A k K R ws := by
  obtain ⟨L,both⟩ := p.pair
  obtain ⟨P⟩ := Gain.pairs a a
  obtain ⟨g,ep,i⟩ := squares P L e inj
  exact ⟨p.single.iso e inj,P,both.iso ep i⟩

theorem Supplies.sub {vs : List (PositiveWord 2)} (p : Supplies T k b R B ws)
    (sub : ∀ w ∈ ws, w ∈ vs) : Supplies T k b R B vs := by
  intro n G S H inst π group gen fit ep size z hit
  obtain ⟨w,hw,h⟩ := p n G S H π group gen fit ep size z hit
  exact ⟨w,sub w hw,h⟩

theorem Both.sub {vs : List (PositiveWord 2)} (p : Both T k K R ws)
    (sub : ∀ w ∈ ws, w ∈ vs) : Both T k K R vs := by
  obtain ⟨L,h⟩ := p.pair
  exact ⟨p.single.sub sub,L,h.sub sub⟩

theorem model (T : FinGroup m) (k : Nat) (order : m ≤ 2^(K^2))
    (dia : diam T ≤ D) (pk : 0 < K) (pr : 0 < R) :
    ∃ ws : List (PositiveWord 2), ws.length = countBound K R ∧
      (∀ w ∈ ws, k ≤ w.length ∧ w.length ≤ k*lengthBound K R D) ∧ Both T k K R ws := by
  have pos := Nat.pow_pos (n:=2) pk
  have pb : 0 < slots K := Nat.mul_pos (Nat.mul_pos pos pos) (Nat.mul_pos pos pos)
  have q := Nat.mul_pos pr pr
  have fit := Nat.le_trans order (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right (K^2) (K^2)))
  have le : D ≤ 1+2*D := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.le_add_left _ _)
  have len : diam T ≤ squareCost D := Nat.le_trans dia (Nat.le_trans le
    (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _))))
  obtain ⟨L⟩ := Gain.pairs m m
  have dbl := Nat.mul_le_mul order order
  rw [← Nat.pow_add] at dbl
  obtain ⟨us,u,hu,s⟩ := supply T k fit len pb q
  obtain ⟨vs,v,hv,t⟩ := supply (square T L) k dbl (square_diam T L dia) pb q
  refine ⟨us++vs,?_,?_,s.sub (fun _ h => mem_append_left h),L,
    t.sub (fun _ h => mem_append_right _ h)⟩
  · rw [List.length_append,u,v,countBound,Nat.two_mul]; rfl
  intro w hw
  rcases List.mem_append.mp hw with x|x
  · exact hu w x
  exact hv w x

end

section
open SWP.Extract (pack)
open SWP.AltSample (Hit)
variable {ws : List (PositiveWord 2)}

/-! ## The binary list prescribes the desired inner action and a disjoint identity -/

def Request (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i j : Fin b) (z : Fin m) (x : Fin n) :=
  ActsBy F σ T i x z ∧ (i ≠ j → ActsBy F σ T j x T.one)

theorem Both.prescribe (p : Both T k K R ws) (l : Local K F σ T)
    (gen : SignedGenerates G S) (order : n ≤ 2^(K^2))
    (hit : m ≤ R*coreCard (Hit T k z))
    (id : m ≤ R*coreCard (Hit T k T.one)) (i j) :
    ∃ w ∈ ws, Request F σ T i j z (evalPositive G S w) := by
  have size : n ≤ 2^orderBits K := Nat.le_trans order (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_right _ _))
  by_cases eq : i = j
  · obtain ⟨π,ep,read⟩ := l.single i
    have pos : 0 < R := by
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul] at hit
      exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt) hit
    have prob := Nat.le_trans hit (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos))
    obtain ⟨w,hw,mem,e⟩ := p.single n G S _ π (subgroup l.wreath _ _) gen
      (l.index i i) ep size z prob
    exact ⟨w,hw,e ▸ read _ mem,fun ne => (ne eq).elim⟩
  obtain ⟨L,pair⟩ := p.pair
  obtain ⟨π,ep,read⟩ := l.double eq L
  obtain ⟨w,hw,mem,e⟩ := pair n G S _ π (subgroup l.wreath _ _) gen
    (l.index i j) ep size (pack z T.one) (hits T L _ _ hit id)
  have h := read _ mem
  rw [e,L.fst,L.snd] at h
  exact ⟨w,hw,h.1,fun _ => h.2⟩

end

section
open SWP.OrbitPull (Node)
open SWP.AltSample (Hit)
variable {A : FinGroup a} {P : FinGroup p} {ψ : Fin n → Fin a} {θ : Fin n → Fin p}
  {o : Node G H A ψ P θ} {ws : List (PositiveWord 2)}

/-! ## The point and factor actions descend to the numbered action quotient -/

theorem respects (o : Node G H A ψ P θ) (eq : ψ x = ψ y) (i) :
    o.F.act x i = o.F.act y i ∧ ∀ t, o.σ x i t = o.σ y i t := by
  let u := G.mul x (G.inv y)
  have ker : ψ u = A.one := by
    unfold u
    rw [o.action.map_mul,o.action.inv,eq,A.mul_inv]
  have h := (OrbitTests.action_kernel o.coord o.wreath o.law u).mp ((o.kernel _).mp ker)
  have e : G.mul u y = x := by
    unfold u
    rw [G.mul_assoc,G.inv_mul,G.mul_one]
  rw [← e,o.F.mul,h.1]
  exact ⟨rfl,fun t => by rw [o.wreath.mul,h.2]⟩

theorem descend [DecidablePred H] (o : Node G H A ψ P θ)
    (points : o.b ≤ K^2) (deg : Section.Degree o.T d) (fit : d ≤ K)
    (input : Outer.OuterDegreeInput o.T) :
    ∃ F : Action A o.b, ∃ σ : Fin a → Fin o.b → Fin o.d → Fin o.d, Local K F σ o.T ∧
      ∀ x i, F.act (ψ x) i = o.F.act x i ∧ ∀ t, σ (ψ x) i t = o.σ x i t := by
  obtain ⟨f,r⟩ := CosetWords.finite_selection _ o.action.onto
  have one (i) := respects o ((r A.one).trans o.action.one.symm) i
  have mul (x y i) := respects o ((r (A.mul x y)).trans
    (show ψ (G.mul (f x) (f y)) = A.mul x y by rw [o.action.map_mul,r,r]).symm) i
  let F : Action A o.b := ⟨fun x => o.F.act (f x),
    fun i => (one i).1.trans (o.F.one i),
    fun x y i => (mul x y i).1.trans (o.F.mul _ _ _)⟩
  let σ := fun x => o.σ (f x)
  have w : OrbitAction.Wreath A o.T F σ :=
    ⟨fun x i => o.wreath.auto _ _,fun i t => ((one i).2 t).trans (o.wreath.one _ _),
      fun x y i t => ((mul x y i).2 t).trans (o.wreath.mul _ _ _ _)⟩
  obtain ⟨k,size,V,cover⟩ := input.representatives o.coord.simple deg
  refine ⟨F,σ,⟨o.coord.simple,w,?_,points,k,Nat.le_trans size (Nat.pow_le_pow_left fit 2),
    V,cover⟩,fun x i => respects o (r _) i⟩
  intro v
  obtain ⟨x,hx,e⟩ := o.coord.joint v
  refine ⟨ψ x,fun i => ?_⟩
  have same := respects o (r (ψ x)) i
  exact ⟨same.1.trans (o.inside hx i),fun t =>
    (same.2 t).trans ((o.inner hx i t).trans (by rw [e]))⟩

end

section
open SWP.OrbitPull (Node)
open SWP.AltSample (Hit)
variable {A : FinGroup a} {P : FinGroup p} {ψ : Fin n → Fin a} {θ : Fin n → Fin p}
  {o : Node G H A ψ P θ} {ws : List (PositiveWord 2)}
open SWP.AltInvert (Dictionary val)

/-! ## Obtain the degree and order bounds and supply the raw action list -/

theorem size (e : SimpleQuotients.Epi G A ψ) (det : FinalUpdate.Detected K G ψ) : a ≤ 2^(K^2) := by
  obtain ⟨F,h⟩ := det
  obtain ⟨f,hf⟩ := CosetWords.finite_selection _ e.onto
  have le : a ≤ K^K := by
    apply SimultaneousLinear.count (fun x => SimultaneousLinear.code _ _ (F.act (f x)))
    intro x y eq
    exact (hf x).symm.trans ((h _ _ (SimultaneousLinear.read eq)).trans (hf y))
  rw [Nat.pow_two,Nat.pow_mul]
  exact Nat.le_trans le (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)

structure Scene (K : Nat) (S : Fin 2 → Fin n) (o : Node G H A ψ P θ) : Prop where
  gen : SignedGenerates G S
  order : a ≤ 2^(K^2)
  points : o.b ≤ K^2
  degree : ∃ d, Section.Degree o.T d ∧ d ≤ K
  input : Outer.OuterDegreeInput o.T

theorem scene [DecidablePred H] (o : Node G H A ψ P θ)
    {ord : Fin s → Nat} {V : ∀ i, FinGroup (ord i)} {q : ∀ i, Fin n → Fin (ord i)}
    (fam : OrbitAction.Family G V q) (pos : 0 < o.b)
    (U : ∀ i, Action (V i) K) (faith : ∀ i, Faithful (U i) Whole)
    (gen : SignedGenerates G S) (deg : Section.Degree o.T d) (fit : d ≤ K)
    (input : Outer.OuterDegreeInput o.T) : Scene K S o :=
  ⟨gen,size o.action (FinalUpdate.detected o fam pos U faith),
    (OrbitAction.orbit_size o.coord fam pos U faith).2.2.2,⟨d,deg,fit⟩,input⟩

def Dense (T : FinGroup m) (Y : Fin l → Fin m) (k R : Nat) :=
  m ≤ R*coreCard (Hit T k T.one) ∧ ∀ i, m ≤ R*coreCard (Hit T k (Y i))

theorem Both.raw [DecidablePred H] (h : Both o.T k K R ws)
    (ok : Scene K S o) {Y : Fin l → Fin o.d} (dense : Dense o.T Y k R)
    {W : Dictionary 2 r} (list : Loops.Indexes ws W) :
    Triples.Raw o.F o.σ (val G S W) o.T Y := by
  obtain ⟨d,deg,fit⟩ := ok.degree
  obtain ⟨F,σ,l,law⟩ := descend o ok.points deg fit ok.input
  intro i j y
  obtain ⟨w,hw,pair⟩ := h.prescribe l (Coord.target_generates o.action ok.gen) ok.order
    (dense.2 y) dense.1 i j
  obtain ⟨v,rfl⟩ := list w hw
  rw [← AltLoops.evaluate o.action] at pair
  have up (a) := law (evalPositive G S (W v)) a
  refine ⟨v,(up i).1.symm.trans pair.1.1,fun t =>
    ((up i).2 t).symm.trans (pair.1.2 t),?_⟩
  intro ne
  obtain ⟨fix,id⟩ := pair.2 ne
  exact ⟨(up j).1.symm.trans fix,fun t =>
    ((up j).2 t).symm.trans ((id t).trans (conjugate_one _ _))⟩

end

section
open SWP.Extract (pack)
open SWP.AltInvert (Dictionary Small val)
variable {ord : Fin s → Nat} {V : ∀ i, FinGroup (ord i)} {ws : List (PositiveWord 2)}
  {W : Dictionary 2 r}

/-! ## Concatenate the lists for all model and power pairs, including the empty family -/

def total (K R s : Nat) := countBound K R * (s*R)

theorem joined {N : Nat} (f : Fin N → List (PositiveWord 2)) (len : ∀ i, (f i).length = d) :
    (expand (Catalog.points N) f).length = d*N := by
  have eq := wsum_expand (fun _ => 1) (Catalog.points N) f
  rw [wsum_const,Nat.one_mul] at eq
  rw [eq]
  have h (i) (_ : i ∈ Catalog.points N) : wsum (fun _ => 1) (f i) = d := by
    rw [wsum_const,Nat.one_mul,len]
  rw [wsum_congr h,wsum_const,catalog_points_length]

theorem collect (order : ∀ i, ord i ≤ 2^(K^2)) (dia : ∀ i, diam (V i) ≤ D)
    (pk : 0 < K) (pr : 0 < R) :
    ∃ ws : List (PositiveWord 2), ws.length = total K R s ∧
      (∀ w ∈ ws, 0 < w.length ∧ w.length ≤ R*lengthBound K R D) ∧
      ∀ (i : Fin s) k, 0 < k → k ≤ R → Both (V i) k K R ws := by
  obtain ⟨L⟩ := Gain.pairs s R
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ (fun z =>
    model (V (L.left z)) ((L.right z).val+1) (order _) (dia _) pk pr)
  let ws := expand (Catalog.points (s*R)) f
  refine ⟨ws,joined f (fun i => (h i).1),?_,?_⟩
  · intro w hw
    obtain ⟨z,_,mem⟩ := mem_expand_elim hw
    obtain ⟨low,high⟩ := (h z).2.1 _ mem
    exact ⟨Nat.lt_of_lt_of_le (Nat.succ_pos _) low,Nat.le_trans high
      (Nat.mul_le_mul_right _ (L.right z).isLt)⟩
  intro i k pos le
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ k =>
    let j : Fin R := ⟨k,le⟩
    have e := (h (pack i j)).2.2
    rw [L.fst,L.snd] at e
    exact e.sub (fun w hw => mem_expand_intro (Catalog.point (pack i j)) hw)

end

section
open SWP.Extract (pack)
open SWP.AltInvert (Dictionary Small val)
variable {ord : Fin s → Nat} {V : ∀ i, FinGroup (ord i)} {ws : List (PositiveWord 2)}
  {W : Dictionary 2 r}
open SWP.OrbitPull (Node)
variable {A : FinGroup a} {P : FinGroup p} {ψ : Fin n → Fin a} {θ : Fin n → Fin p}
  {o : Node G H A ψ P θ}

/-! ## An indexed dictionary that works simultaneously across all represented models -/

def Works (K R : Nat) {s : Nat} {ord : Fin s → Nat} (V : ∀ i, FinGroup (ord i))
    (W : Dictionary 2 r) :=
  ∀ n a p l (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (A : FinGroup a) (ψ : Fin n → Fin a) (P : FinGroup p) (θ : Fin n → Fin p)
    (S : Fin 2 → Fin n) (o : Node G H A ψ P θ) (Y : Fin l → Fin o.d),
    Scene K S o → Gate.Modelled V o.T →
      (∃ k, 0 < k ∧ k ≤ R ∧ Dense o.T Y k R) → Triples.Raw o.F o.σ (val G S W) o.T Y

theorem dictionary (order : ∀ i, ord i ≤ 2^(K^2)) (dia : ∀ i, diam (V i) ≤ D)
    (pk : 0 < K) (pr : 0 < R) :
    ∃ W : Dictionary 2 (total K R s), (∀ i, 0 < (W i).length) ∧
      Small W (R*lengthBound K R D) ∧ Works K R V W := by
  obtain ⟨ws,len,fit,all⟩ := collect order dia pk pr
  obtain ⟨W,sub,list⟩ := AltInvert.index ws len
  refine ⟨W,fun i => (fit _ (sub i)).1,fun i => (fit _ (sub i)).2,?_⟩
  intro n a p l G H inst A ψ P θ S o Y ok model powers
  obtain ⟨i,π,e,inj⟩ := model
  obtain ⟨k,pos,le,h⟩ := powers
  exact ((all i k pos le).iso e inj).raw ok h list

end

section
open SWP.Gate (Bound)

/-! ## Polynomial estimates for the number of words and their lengths -/

theorem slots_bound (le : K ≤ Q) : Bound Q 8 (slots K) := by
  have a : Bound Q 2 (K^2) := ⟨Nat.pow_le_pow_left le 2⟩
  exact (a.prod a).prod (a.prod a)

theorem order_bound (big : 2 ≤ Q) (le : K ≤ Q) : Bound Q 5 (orderBits K) := by
  have a : Bound Q 2 (K^2) := ⟨Nat.pow_le_pow_left le 2⟩
  exact a.plus a big

def countPower (h : Nat) := 1+(1+(8+(h+h))+25)+(h+h)

theorem count_bound (big : 2 ≤ K) (small : R ≤ K^h) (few : s ≤ K^h) :
    total K R s ≤ K^(countPower h) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl _⟩
  have two : Bound K 1 2 := Bound.num big (by decide)
  have r : Bound K h R := ⟨small⟩
  have n : Bound K h s := ⟨few⟩
  have x := slots_bound (Nat.le_refl K)
  have y := order_bound big (Nat.le_refl K)
  have z := ((x.plus y big).prod ((x.prod two).plus one big)).plus one big
  have a := two.prod (x.prod (r.prod r))
  exact ((two.prod (a.prod z)).prod (n.prod r)).le

def liftPower (h : Nat) := ((0+(1+h)+1)+(0+(1+h)+1))+(8+0+1+8+1)+8+1
def scalePower (h : Nat) := 2+(8+(h+h))+liftPower h
def wordPower (h : Nat) := h+(1+(1+0+1)+(5+0+1)+(scalePower h+scalePower h))

theorem word_bound (big : 2 ≤ Q) (le : K ≤ Q) (small : R ≤ Q^h)
    (dia : D ≤ Q^h) : R*lengthBound K R D ≤ Q^(wordPower h) := by
  have one : Bound Q 0 1 := ⟨Nat.le_refl _⟩
  have two : Bound Q 1 2 := Bound.num big (by decide)
  have four : Bound Q 2 4 := Bound.num big (by decide)
  have r : Bound Q h R := ⟨small⟩
  have d : Bound Q h D := ⟨dia⟩
  have x := slots_bound le
  have y := order_bound big le
  have z := one.plus (two.prod d) big
  have price := ((z.prod z).prod ((x.plus one big).plus x big)).plus x big
  have v := (four.prod (x.prod (r.prod r))).prod price
  have base := (two.prod (two.plus one big)).prod (y.plus one big)
  exact (r.prod (base.prod (v.prod v))).le

end

section
open SWP.OrbitPull (Node)
open SWP.AltSample (Hit)

/-! ## Sampling powers for alternating and polynomial-order probes -/

theorem Dense.weaken {Y : Fin l → Fin m} (h : Dense T Y k R) (le : R ≤ Q) : Dense T Y k Q :=
  ⟨Nat.le_trans h.1 (Nat.mul_le_mul_right _ le),fun i =>
    Nat.le_trans (h.2 i) (Nat.mul_le_mul_right _ le)⟩

theorem alternating {U : Action T d} {Y : Fin l → Fin m} (big : 10 ≤ d) (fit : d ≤ K)
    (alt : Pure.Alternating U) (list : Cycles.Listing U Y) (price : K^10 ≤ R) :
    ∃ k, 0 < k ∧ k ≤ R ∧ Dense T Y k R := by
  obtain ⟨i,le,_,h⟩ := AltSample.sampling big alt list
  obtain ⟨j,eq⟩ := list.unit
  have id := (h j).2
  rw [eq] at id
  have two := Nat.le_trans (by decide : 2 ≤ 10) (Nat.le_trans big fit)
  have c : Gate.Bound K 6 60 := Gate.Bound.num two (by decide)
  have a : Gate.Bound K 4 (d^4) := ⟨Nat.pow_le_pow_left fit _⟩
  have dense : Dense T Y (PowerHit.exponent i) (60*d^4) := ⟨id,fun j => (h j).2⟩
  have le' : K ≤ K^10 := by
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) two
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one K).symm)
      (Nat.pow_le_pow_right pos (by decide : 1 ≤ 10))
  exact ⟨_,Nat.succ_pos _,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans le
    (Nat.le_trans fit (Nat.le_trans le' price))),dense.weaken (Nat.le_trans (c.prod a).le price)⟩

end

end SWP.LocalActions
