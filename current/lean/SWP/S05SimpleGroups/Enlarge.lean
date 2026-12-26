import SWP.S05SimpleGroups.CompressionGrowth
import SWP.S03GroupWords.Permutations.AlternatingTable

/-! # A finite walk law controlling every large event -/

namespace SWP.Enlarge
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Probability.StopLaw (Atom)
open SWP.CosetWords (SignedGenerates)
variable {n m a N Q k L t b r B D R : Nat} {G : FinGroup n} {S : Fin a → Fin n}

def horizon (a B D R : Nat) :=
  let v := 4*R*D
  2*(a+1)*(B+1)*(v*v)

def samples (a B D R : Nat) := ShortLaw.samples a (horizon a B D R)

theorem positive (a B : Nat) (pd : 0 < D) (pr : 0 < R) :
    0 < wsum Prod.snd (samples a B D R) := by
  rw [samples,ShortLaw.total_mass]
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) pr) pd
  exact averageDenominator_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.mul_pos p p))

theorem scaled (c : Nat) (μ : Fin n → Nat) (E : Fin n → Prop) [DecidablePred E] :
    eventMass (fun i => c*μ i) E = c*eventMass μ E := by
  rw [eventMass,eventMass,← Probability.sumFin_mul_const]
  apply Probability.sumFin_congr
  intro i
  by_cases e : E i
  · rw [ite_eq_left e,ite_eq_left e]
  · rw [ite_eq_right e,ite_eq_right e,Nat.mul_zero]

theorem constant (c : Nat) (E : Fin n → Prop) [DecidablePred E] :
    eventMass (fun _ => c) E = c*coreCard E := by
  rw [eventMass,coreCard,← Probability.sumFin_mul_const]
  apply Probability.sumFin_congr
  intro i
  by_cases e : E i
  · rw [ite_eq_left e,ite_eq_left e,Nat.mul_one]
  · rw [ite_eq_right e,ite_eq_right e,Nat.mul_zero]

theorem discrepancy (G : FinGroup n) (S : Fin a → Fin n)
    (order : n ≤ 2^B) (pd : 0 < D) (pr : 0 < R) (diam : SignedDiameterLe G S D) :
    2*R*tvNum (fun i => n*averageInducedNum G S (horizon a B D R) i)
      (fun _ => averageDenominator a (horizon a B D R)) ≤
    n*averageDenominator a (horizon a B D R) := by
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) pr) pd
  have bound := short_walk_uniform (N:=horizon a B D R) (u:=1) G S order p
    (by rw [Nat.one_mul,Nat.mul_one]; exact Nat.le_refl _) diam
  rw [Nat.one_mul,← Nat.mul_assoc (tvNum _ _) (4*R),Nat.mul_comm (tvNum _ _),
    show 4 = 2*2 from rfl,Nat.mul_assoc 2 2 R,Nat.mul_assoc 2 (2*R)] at bound
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right bound pd) (by decide)

theorem transfer {M c x err : Nat} (pn : 0 < n) (size : n ≤ R*c)
    (loss : M*c ≤ n*x+err) (small : 2*R*err ≤ n*M) :
    M ≤ 2*R*x := by
  have a := Nat.mul_le_mul_left (2*R) loss
  rw [Nat.mul_add,Nat.mul_left_comm (2*R) n x,
    Nat.mul_assoc 2 R (M*c),Nat.mul_left_comm R M c] at a
  have start := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M size)
  rw [Nat.mul_comm M n,Nat.two_mul] at start
  have end' := Nat.le_trans (Nat.le_trans start a) (Nat.add_le_add_left small _)
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right end') pn

theorem event (G : FinGroup n) (S : Fin a → Fin n)
    (order : n ≤ 2^B) (pd : 0 < D) (pr : 0 < R) (diam : SignedDiameterLe G S D)
    (E : Fin n → Prop) [DecidablePred E] (size : n ≤ R*coreCard E) :
    wsum Prod.snd (samples a B D R) ≤ 2*R*
      wsum (fun x => if E (evalPositive G S x.1) then x.2 else 0) (samples a B D R) := by
  let N := horizon a B D R
  let M := averageDenominator a N
  let μ := averageInducedNum G S N
  have h := eventMass_le (fun _ => M) (fun i => n*μ i) E
  rw [constant,scaled,tvNum_comm] at h
  have e : eventMass μ E = eventMass (ShortLaw.values (samples a B D R) G S) E := by
    apply Probability.sumFin_congr
    intro i
    by_cases hi : E i
    · rw [ite_eq_left hi,ite_eq_left hi]
      exact (ShortLaw.values_eq a N G S i).symm
    · rw [ite_eq_right hi,ite_eq_right hi]
  rw [← Compression.pullback,← e,samples,ShortLaw.total_mass]
  exact transfer (Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt) size h
    (discrepancy G S order pd pr diam)

/-! ## One positive word list for finitely many dense requests -/

/-- A request may be vacuous. Every other request is tested in one
finite group, on one assignment, with an event of density at least 1/R. -/
def Request (B D R : Nat) (P : PositiveWord a → Prop) :=
  (∀ w, P w) ∨ ∃ n, ∃ (G : FinGroup n) (S : Fin a → Fin n) (E : Fin n → Prop)
    (dec : DecidablePred E), n ≤ 2^B ∧ SignedDiameterLe G S D ∧ n ≤ R*@coreCard n E dec ∧
      ∀ w, E (evalPositive G S w) → P w

theorem Request.test {P : PositiveWord a → Prop} (req : Request B D R P)
    (pd : 0 < D) (pr : 0 < R) :
    ∃ f : Atom a → Bool, (∀ x, f x = true → P x.1) ∧
      wsum Prod.snd (samples a B D R) ≤ 2*R*masked Prod.snd f (samples a B D R) := by
  rcases req with free|⟨n,G,S,E,dec,bound,diam,size,valid⟩
  · refine ⟨fun _ => true,fun x _ => free _,?_⟩
    have eq : masked Prod.snd (fun _ => true) (samples a B D R) =
        wsum Prod.snd (samples a B D R) := wsum_congr (fun _ _ => rfl)
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) pr)
  · let f := fun x : Atom a => decide (E (evalPositive G S x.1))
    refine ⟨f,fun x h => valid _ (of_decide_eq_true h),?_⟩
    apply Nat.le_trans (event G S bound pd pr diam E size)
    apply Nat.le_of_eq
    apply congrArg (fun v => 2*R*v)
    apply wsum_congr
    intro x _
    unfold maskWeight f
    by_cases h : E (evalPositive G S x.1)
    · rw [ite_eq_left h,decide_eq_true h]
    · rw [ite_eq_right h,decide_eq_false h]

/-- All the requests are fixed before sampling. The same word list
hits each request, with repeated letters and repeated samples allowed. -/
theorem common (P : Fin N → PositiveWord a → Prop)
    (fit : N ≤ 2^t) (pd : 0 < D) (pr : 0 < R) (req : ∀ i, Request B D R (P i)) :
    ∃ xs : List (PositiveWord a), xs.length = 2*R*(t+1) ∧
      (∀ w ∈ xs, w.length < horizon a B D R) ∧ ∀ i, ∃ w ∈ xs, P i w := by
  let Y := samples a B D R
  obtain ⟨f,hf⟩ := CosetWords.finite_selection (fun i (p : Atom a → Bool) =>
    (∀ x, p x = true → P i x.1) ∧ wsum Prod.snd Y ≤ 2*R*masked Prod.snd p Y)
    (fun i => (req i).test pd pr)
  let tests := (Catalog.points N).map f
  have bound : tests.length < 2^(t+1) := by
    rw [List.length_map,catalog_points_length,Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_of_le_of_lt fit (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  have hit (p) (h : p ∈ tests) : wsum Prod.snd Y ≤ 2*R*masked Prod.snd p Y := by
    obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases h
    exact (hf i).2
  obtain ⟨xs,len,mem,cov,_⟩ := weighted_cover Prod.snd Y tests _ _
    (Nat.le_mul_of_pos_right 2 pr) (positive a B pd pr) hit bound
  refine ⟨xs.map Prod.fst,(List.length_map _).trans len,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Sweep.mem_map_cases hw
    exact (ShortLaw.support (mem _ hx)).1
  · intro i
    obtain ⟨x,hx,hit⟩ := cov _ (Sweep.mem_map_of (Catalog.point i) f)
    exact ⟨x.1,Sweep.mem_map_of hx Prod.fst,(hf i).1 x hit⟩

/-! ## One sample covering all entries of every indexed family of assignments -/

def read (e : Fin n) (i : Fin Q) := if h : i.val < n then (⟨i.val,h⟩ : Fin n) else e

theorem recovering (e : Fin n) (cap : n ≤ Q) (x : Fin n) :
    read e (⟨x.val,Nat.lt_of_lt_of_le x.isLt cap⟩ : Fin Q) = x := by
  rw [read,dite_eq_left x.isLt]

/-- Pad the vectors in each model to a common label set. No extensional
equality of functions or choice of an input group is needed. -/
theorem enumerate (r : Nat) {ord : Fin b → Nat} (unit : ∀ i, Fin (ord i))
    (cap : ∀ i, ord i ≤ Q) :
    ∃ u, u ≤ Q^r ∧ ∃ v : ∀ i, Fin u → Fin r → Fin (ord i),
      ∀ i (f : Fin r → Fin (ord i)), ∃ j, ∀ l, v i j l = f l := by
  obtain ⟨u,h,inj,all⟩ := Gain.vectors Q r
  let V : Extract.Cell u := ⟨fun _ => True,fun _ => isTrue trivial⟩
  have e : V.size = u := card_full (P:=V.has) (fun _ => True.intro)
  have size := Nat.le_trans (Nat.le_of_eq e.symm) (Gain.tuples V h (fun i j _ _ => inj i j))
  refine ⟨u,size,fun i j l => read (unit i) (h j l),?_⟩
  intro i f
  obtain ⟨j,hj⟩ := all (fun l => ⟨(f l).val,Nat.lt_of_lt_of_le (f l).isLt (cap i)⟩)
  exact ⟨j,fun l => (congrArg (read (unit i)) (hj l)).trans (recovering _ (cap i) _)⟩

theorem together {ord : Fin b → Nat} (unit : ∀ i, Fin (ord i)) (cap : ∀ i, ord i ≤ Q)
    (P : ∀ i, (Fin r → Fin (ord i)) → PositiveWord a → Prop)
    (fit : b*Q^r ≤ 2^t) (pd : 0 < D) (pr : 0 < R)
    (req : ∀ i f, Request B D R (P i f))
    (ext : ∀ i f h, (∀ j, f j = h j) → ∀ w, P i f w → P i h w) :
    ∃ xs : List (PositiveWord a), xs.length = 2*R*(t+1) ∧
      (∀ w ∈ xs, w.length < horizon a B D R) ∧ ∀ i f, ∃ w ∈ xs, P i f w := by
  obtain ⟨u,le,v,all⟩ := enumerate r unit cap
  obtain ⟨L⟩ := Gain.pairs b u
  let demand := fun j => P (L.left j) (v (L.left j) (L.right j))
  obtain ⟨xs,len,short,hit⟩ := common demand
    (Nat.le_trans (Nat.mul_le_mul_left b le) fit) pd pr (fun _ => req _ _)
  refine ⟨xs,len,short,?_⟩
  intro i f
  obtain ⟨j,h⟩ := all i f
  obtain ⟨w,hw,ok⟩ := hit (Extract.pack i j)
  unfold demand at ok
  rw [L.fst,L.snd] at ok
  exact ⟨w,hw,ext i _ _ h w ok⟩

/-! ## Covering all generators and targets of every model before choosing the input -/

def front (v : Fin (a+1) → Fin n) (i : Fin a) := v i.castSucc

def test (G : FinGroup n) (v : Fin (a+1) → Fin n) (w : PositiveWord a) :=
  SignedGenerates G (front v) → evalPositive G (front v) w = v (Fin.last a)

theorem test_request (G : FinGroup n) (v : Fin (a+1) → Fin n) (cap : n ≤ Q) :
    Request Q Q Q (test G v) := by
  let _ : Decidable (SignedGenerates G (front v)) :=
    inferInstanceAs (Decidable (∀ x, Powers.Span G (front v) x))
  by_cases gen : SignedGenerates G (front v)
  · let E := fun x => x = v (Fin.last a)
    refine .inr ⟨n,G,front v,E,inferInstance,
      Nat.le_trans cap (Nat.le_of_lt Nat.lt_two_pow_self),?_,?_,fun _ h _ => h⟩
    · intro x
      obtain ⟨w,len,eq⟩ := Powers.cayley_short gen x
      exact ⟨w,Nat.le_trans len (Nat.le_trans (Nat.sub_le _ _) cap),eq⟩
    · rw [card_single (P:=E) (v (Fin.last a)) (fun _ => Iff.rfl),Nat.mul_one]
      exact cap
  exact .inl (fun _ h => (gen h).elim)

theorem same (G : FinGroup n) {S T : Fin a → Fin n} (e : ∀ i, S i = T i) (w : SignedWord a) :
    evalWord G S w = evalWord G T w := CosetWords.map_eval G G id (fun _ _ => rfl) S T e w

theorem equivalent (G : FinGroup n) {S T : Fin a → Fin n} (e : ∀ i, S i = T i)
    (w : PositiveWord a) : evalPositive G S w = evalPositive G T w := by
  rw [← evalPositive_asSigned,← evalPositive_asSigned,same G e]

theorem transport (G : FinGroup n) {S T : Fin a → Fin n} (e : ∀ i, S i = T i)
    (gen : SignedGenerates G S) : SignedGenerates G T := by
  intro x
  obtain ⟨w,h⟩ := gen x
  exact ⟨w,(same G e w).symm.trans h⟩

theorem test_ext (G : FinGroup n) {f h : Fin (a+1) → Fin n} (e : ∀ i, f i = h i)
    (w) (ok : test G f w) : test G h w := by
  have eq (i : Fin a) : front f i = front h i := e i.castSucc
  intro gen
  rw [← equivalent G eq,← e]
  exact ok (transport G (fun i => (eq i).symm) gen)

def trials (a Q : Nat) := 2*Q*(Q*(a+2)+1)

theorem raw {ord : Fin b → Nat} (models : ∀ i, FinGroup (ord i))
    (positive : 0 < Q) (few : b ≤ Q) (cap : ∀ i, ord i ≤ Q) (a : Nat) :
    ∃ xs : List (PositiveWord a), xs.length = trials a Q ∧
      (∀ w ∈ xs, w.length < horizon a Q Q Q) ∧ ∀ i (S : Fin a → Fin (ord i)),
        SignedGenerates (models i) S → ∀ x, ∃ w ∈ xs, evalPositive (models i) S w = x := by
  have fit : b*Q^(a+1) ≤ 2^(Q*(a+2)) := by
    rw [Nat.pow_mul]
    apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    rw [Nat.pow_succ Q (a+1),Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ few
  obtain ⟨xs,len,short,all⟩ := together (fun i => (models i).one) cap
    (fun i => test (a:=a) (models i)) fit positive positive
    (fun i f => test_request _ f (cap i)) (fun i _ _ => test_ext (models i))
  refine ⟨xs,len,short,?_⟩
  intro i S gen x
  obtain ⟨w,hw,ok⟩ := all i (Coord.extend S x)
  have e (j) : front (Coord.extend S x) j = S j := Coord.extend_old _ _ _
  have val := ok (transport _ (fun j => (e j).symm) gen)
  exact ⟨w,hw,(equivalent _ e _).symm.trans (val.trans (Coord.extend_last _ _))⟩

/-! ## Retaining all original entries and pulling covers back through isomorphisms -/

def originals (a : Nat) : List (PositiveWord a) := (Catalog.points a).map (fun i => [i])

def Covers (G : FinGroup n) (S : Fin a → Fin n) (ys : List (PositiveWord a)) :=
  ∀ x, ∃ w ∈ ys, evalPositive G S w = x

theorem pull {Y : FinGroup m} {π : Fin n → Fin m} {ys : List (PositiveWord a)}
    (ep : SimpleQuotients.Epi G Y π) (inj : ∀ x y, π x = π y → x = y)
    (gen : SignedGenerates G S)
    (hits : ∀ T, SignedGenerates Y T → Covers Y T ys) : Covers G S ys := by
  intro x
  obtain ⟨w,hw,e⟩ := hits _ (Coord.target_generates ep gen) (π x)
  refine ⟨w,hw,inj _ _ ?_⟩
  rw [← evalPositive_asSigned,CosetWords.map_eval G Y π ep.map_mul S (fun i => π (S i))
    (fun _ => rfl),evalPositive_asSigned]
  exact e

/-- Prefix every sampled word with one fixed original position. This
keeps the covering property and ensures that all entries are nonempty. -/
def extend (i : Fin a) (xs : List (PositiveWord a)) :=
  originals a ++ xs.map (fun w => i :: w)

theorem longer {xs : List (PositiveWord a)} (cover : Covers G S xs) (i : Fin a) :
    Covers G S (extend i xs) := by
  intro x
  obtain ⟨w,hw,e⟩ := cover (G.mul (G.inv (S i)) x)
  refine ⟨i::w,SWP.mem_append_right _ (Sweep.mem_map_of hw (fun w => i::w)),?_⟩
  change G.mul (S i) (evalPositive G S w) = x
  rw [e,← G.mul_assoc,G.mul_inv,G.one_mul]

theorem extend_bounds (i : Fin a) {xs : List (PositiveWord a)}
    (len : xs.length = t) (short : ∀ w ∈ xs, w.length < L) (pos : 0 < L) :
    (extend i xs).length = a+t ∧ ∀ w ∈ extend i xs, 0 < w.length ∧ w.length ≤ L := by
  constructor
  · rw [extend,originals,List.length_append,List.length_map,
      List.length_map,catalog_points_length,len]
  · intro w hw
    rcases List.mem_append.mp hw with left|right
    · obtain ⟨j,_,rfl⟩ := Sweep.mem_map_cases left
      exact ⟨Nat.succ_pos _,pos⟩
    · obtain ⟨u,hu,rfl⟩ := Sweep.mem_map_cases right
      exact ⟨Nat.succ_pos _,short u hu⟩

theorem dictionary {ord : Fin b → Nat} (models : ∀ i, FinGroup (ord i))
    (positive : 0 < Q) (few : b ≤ Q) (cap : ∀ i, ord i ≤ Q) (pos : 0 < a) :
    ∃ ys : List (PositiveWord a), (∃ extra, ys = originals a ++ extra) ∧
      ys.length = a+trials a Q ∧ (∀ w ∈ ys, 0 < w.length ∧ w.length ≤ horizon a Q Q Q) ∧
      ∀ i T, SignedGenerates (models i) T → Covers (models i) T ys := by
  obtain ⟨xs,len,short,all⟩ := raw models positive few cap a
  let i : Fin a := ⟨0,pos⟩
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) positive) positive
  have h : 0 < horizon a Q Q Q := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.mul_pos p p)
  obtain ⟨size,each⟩ := extend_bounds i len short h
  exact ⟨_,⟨_,rfl⟩,size,each,fun j S gen => longer (all j S gen) i⟩

/-! ## A polynomial positive enlargement in the order setting -/

theorem sum_bound (big : 2 ≤ Q) (x : a ≤ Q^r) (y : b ≤ Q^r) :
    a+b ≤ Q^(r+1) := by
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ big)
  rw [Nat.mul_two]
  exact Nat.add_le_add x y

theorem upper (big : 2 ≤ Q) (two : 2 ≤ a) (le : a ≤ Q^r) :
    a+trials a Q ≤ Q^(r+6) ∧ horizon a Q Q Q ≤ Q^(r+12) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have one : 1 ≤ Q^r := Nat.pow_pos pos
  have scale (x : Nat) {u : Nat} (b : u ≤ Q^x) : Q*u ≤ Q^(x+1) := by
    rw [Nat.mul_comm,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ b
  have double (x : Nat) {u : Nat} (b : u ≤ Q^x) : 2*u ≤ Q^(x+1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ big) (scale x b)
  have next : Q+1 ≤ Q^2 := sum_bound big (Nat.le_of_eq (Nat.pow_one Q).symm)
    (Nat.pow_pos pos)
  have s : Q*(a+2)+1 ≤ Q^(r+3) :=
    sum_bound big (scale _ (sum_bound big le (Nat.le_trans two le))) (Nat.pow_pos pos)
  have tries : trials a Q ≤ Q^(r+5) := by
    rw [trials,Nat.mul_assoc]
    exact double _ (scale _ s)
  have v : 4*Q*Q ≤ Q^4 := by
    have h := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right Q (Nat.pow_le_pow_left big 2))
    rwa [← Nat.pow_succ,← Nat.pow_succ] at h
  have mul {x y u v : Nat} (hx : u ≤ Q^x) (hy : v ≤ Q^y) : u*v ≤ Q^(x+y) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hx hy
  exact ⟨sum_bound big (Nat.le_trans le (Nat.pow_le_pow_right pos (Nat.le_add_right r 5))) tries,
    mul (x:=r+4) (y:=8) (mul (x:=r+2) (y:=2) (double _ (sum_bound big le one)) next) (mul (x:=4) (y:=4) v v)⟩

/-- Lemma 5.2. One list including all the original positions, before
choosing a model, an isomorphic group or an assignment of its generators. -/
theorem enlarge {ord : Fin b → Nat} (models : ∀ i, FinGroup (ord i))
    (big : 2 ≤ Q) (few : b ≤ Q) (cap : ∀ i, ord i ≤ Q)
    (two : 2 ≤ a) (scale : k ≤ Q) (size : a ≤ k^r) :
    ∃ ys : List (PositiveWord a), (∃ extra, ys = originals a ++ extra) ∧
      ys.length ≤ Q^(r+6) ∧ (∀ w ∈ ys, 0 < w.length ∧ w.length ≤ Q^(r+12)) ∧
      ∀ i n (G : FinGroup n) (π : Fin n → Fin (ord i)), SimpleQuotients.Epi G (models i) π →
        (∀ x y, π x = π y → x = y) →
        ∀ S : Fin a → Fin n, SignedGenerates G S → Covers G S ys := by
  obtain ⟨ys,prefix',len,short,all⟩ := dictionary models
    (Nat.lt_of_lt_of_le (by decide) big) few cap (Nat.lt_of_lt_of_le (by decide) two)
  obtain ⟨le,price⟩ := upper big two (Nat.le_trans size (Nat.pow_le_pow_left scale _))
  exact ⟨ys,prefix',Nat.le_trans (Nat.le_of_eq len) le,
    fun w h => ⟨(short w h).1,Nat.le_trans (short w h).2 price⟩,
    fun i _ _ _ ep inj _ gen => pull ep inj gen (all i)⟩

end SWP.Enlarge
