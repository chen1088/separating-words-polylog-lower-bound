import SWP.S06FactorActions.Models.ClassicalData
import SWP.S03GroupWords.SimpleGroups.Clique
import SWP.S05SimpleGroups.ReadoutPair

/-! # Generating a window with a smaller set of letters -/

namespace SWP.ModelProbes
open SWP.PositiveWalk SWP.Counting
open SWP.ClassicalData (Offers Admits Invariant SmallInvolution)
open SWP.ReadingShift (Representatives System SectionAt)
open SWP.ReadingInterval (Spells ordered_list cost letters)
open SWP.Interval (move move_add)
open SWP.Outer (Auto)
open SWP.SimpleQuotients (NonabelianSimple Epi)
open SWP.KernelTests (Hom)
variable {n m a b d e h t k q s u p l r v c w : Nat} {T : FinGroup m} {G : FinGroup n}
  {F : FinGroup a} {Y : Fin a → Fin m} {R : Fin s → Int → Fin a → Fin m}
  {E : Fin s → Fin n → Fin m} {B : Int → Fin a → Fin n} {D : Fin m → Prop} {S : Fin a → Fin m}
  {x y : Fin n} {i j : Int}

section
variable {U : Fin l → Fin a}

def alphabet (B : Int → Fin a → Fin n) (U : Fin l → Fin a) :=
  fun i z => B i (U z)

theorem generates (simple : NonabelianSimple T) (rep : Representatives T Y k R)
    (sys : System G T R E B) (hom : Hom F T Y) (gen : CosetWords.SignedGenerates F U)
    (V : Gain.Pair (cost n) l) :
    CosetWords.SignedGenerates G (letters V (alphabet B U)) := by
  let X := letters V (alphabet B U)
  have group := Powers.span_subgroup G X
  apply ReadingShift.all rep sys 1 group
  intro j lt z
  have map := ReadingInterval.at_hom simple rep sys hom (move 1 j)
  obtain ⟨w,rfl⟩ := gen z
  have mem (i) : Powers.Span G X (B (move 1 j) (U i)) := by
    have h := Powers.in_span G X (Extract.pack ⟨j,lt⟩ i)
    unfold X letters alphabet at h
    rw [V.fst,V.snd] at h
    exact h
  rw [CosetWords.map_eval F G _ map U (fun i => B (move 1 j) (U i)) (fun _ => rfl)]
  exact Powers.word_in group mem w

theorem window_width (B : Int → Fin a → Fin n) (U : Fin l → Fin a)
    (V : Gain.Pair (cost n) l)
    (diam : ∀ x, ∃ w : SignedWord (cost n*l), w.length ≤ v ∧
      evalWord G (letters V (alphabet B U)) w = x) :
    Interval.Width G (Interval.Union (Interval.series (SectionAt B) 1) 0 (cost n)) v := by
  have mem (j) : Interval.Union (Interval.series (SectionAt B) 1) 0 (cost n)
      (letters V (alphabet B U) j) := by
    refine ⟨V.left j,?_⟩
    rw [Nat.zero_add]
    exact ⟨U (V.right j),rfl⟩
  intro y
  obtain ⟨w,le,rfl⟩ := diam y
  obtain ⟨t,eq,h,r⟩ := ReadingInterval.transfer (G:=G) _ mem w
  exact ⟨t,Nat.le_trans (Nat.le_of_eq eq) le,h,r⟩

end

/-! ## Movement from a common bound for the reading system -/

def length (t v) := 4*(v+1)*(1+t)^2

theorem log_bound (sys : System G T R E B) (order : m ≤ 2^t) (reps : s ≤ u) :
    DyadicCalendar.ceilLog n ≤ t*u := by
  have h := Nat.pow_le_pow_left order s
  rw [← Nat.pow_mul] at h
  exact (DyadicCalendar.ceilLog_spec _).2 _ (Nat.le_trans (ReadingInterval.size sys)
    (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ reps))))

theorem move_all (simple : NonabelianSimple T) (rep : Representatives T Y k R)
    (sys : System G T R E B) (hom : Hom F T Y) (all : ∀ y, (∃ x, Y x = y) ↔ D y)
    {U : Fin l → Fin a} (V : Gain.Pair (cost n) l)
    (diam : ∀ x, ∃ w : SignedWord (cost n*l), w.length ≤ v ∧
      evalWord G (letters V (alphabet B U)) w = x)
    (log : DyadicCalendar.ceilLog n ≤ t) : Spells T D k (length t v) := by
  have w := window_width B U V (v:=v+1) (fun x => by
    obtain ⟨z,e,p⟩ := diam x
    exact ⟨z,Nat.le_trans e (Nat.le_succ _),p⟩)
  intro b long i j z hz
  have low := Nat.mul_le_mul_left (4*(v+1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left log 1) 2)
  obtain ⟨x,rfl⟩ := (all z).mpr hz
  obtain ⟨f,e⟩ := ordered_list simple rep sys hom (Nat.succ_pos _) w
    (Nat.le_trans low long) i j x
  exact ⟨fun t => Y (f t),fun t => (all _).mp ⟨_,rfl⟩,fun r read =>
    (ReadingInterval.convert T r Y i f).trans (e _ (ReadingInterval.constrain read _))⟩

/-! ## Two generator images determine the return automorphism -/

theorem thin (f : Fin s → Fin u) :
    ∃ b, b ≤ u ∧ ∃ g : Fin b → Fin s, ∀ i, ∃ j, f i = f (g j) := by
  let P := fun z => ∃ i, f i = z
  let _ : DecidablePred P := fun z => existsDec (fun i => f i = z)
  obtain ⟨p,h⟩ := Section.enumerate P
  obtain ⟨g,e⟩ := CosetWords.finite_selection (fun j i => f i = p j) (fun i => h.valid i)
  refine ⟨_,coreCard_le_n P,g,fun i => ?_⟩
  obtain ⟨j,k⟩ := h.cover _ ⟨i,rfl⟩
  exact ⟨j,(e j).trans k |>.symm⟩

theorem auto_list (two : Readout.Two T) :
    ∃ b, b ≤ m^2 ∧ ∃ A : Fin b → Fin m → Fin m,
      (∀ i, Auto T (A i)) ∧ ∀ θ, Auto T θ → ∃ i, ∀ x, θ x = A i x := by
  obtain ⟨U,gen⟩ := two
  obtain ⟨b,A,p,c⟩ := Readings.catalog T
  let key := fun j => SimultaneousLinear.code m 2 (fun i => A j (U i))
  obtain ⟨l,le,f,h⟩ := thin key
  refine ⟨l,le,fun i => A (f i),fun i => p (f i),?_⟩
  intro θ aut
  obtain ⟨i,e⟩ := c θ aut
  obtain ⟨j,q⟩ := h i
  refine ⟨j,fun x => ?_⟩
  obtain ⟨w,rfl⟩ := gen x
  apply (e _).trans
  let Z := fun t => A (f j) (U t)
  exact (CosetWords.map_eval T T _ (p i).mul U Z (SimultaneousLinear.read q) w).trans
    (CosetWords.map_eval T T _ (p (f j)).mul U Z (fun _ => rfl) w).symm

theorem finite_reps (simple : NonabelianSimple T) (two : Readout.Two T) (k : Nat) :
    ∃ s, s ≤ k*k*(m^2*m^2) ∧
      ∃ R : Fin s → Int → Fin m → Fin m, Representatives T id k R := by
  obtain ⟨b,e,A,p,c⟩ := auto_list two
  have cls : Readings.Classes T A := by
    refine ⟨p,fun θ a => ?_⟩
    obtain ⟨i,h⟩ := c _ a
    exact ⟨i,id,Readings.id_auto _,h⟩
  have r : Readings.Restrictions T id A := ⟨p,c⟩
  obtain ⟨s,h,u⟩ := Readings.representatives simple cls r k
  exact ⟨s,Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul e e)),u⟩

section
variable {Z : Fin s → Int → Fin m → Fin m} {L : Int → Fin m → Fin n}

/-! ## Movement in a simple group of polynomial order -/

theorem onto (simple : NonabelianSimple T) (rep : Representatives T id k Z)
    (sys : System G T Z E L) (j : Fin s) : Epi G T (E j) := by
  refine ⟨sys.hom j,?_⟩
  obtain ⟨i,z,ne⟩ := rep.live j
  rcases ReadingInterval.component simple (rep.reads j) i with zero|⟨f,a,e⟩
  · exact (ne (zero z)).elim
  intro y
  obtain ⟨x,rfl⟩ := a.onto y
  exact ⟨L i x,(sys.at_time _ _ _).trans (e _)⟩

theorem diameter (T : FinGroup m) : CosetWords.diam T ≤ m := by
  apply (CosetWords.diam_spec T _).mpr
  intro a X gen x
  obtain ⟨w,h,p⟩ := Powers.cayley_short gen x
  exact ⟨w,Nat.le_trans h (Nat.sub_le _ _),p⟩

def count (m k : Nat) := k*k*(m^2*m^2)
def span (m k : Nat) := length (m*count m k) (90*m*(count m k)^3*m)

theorem finite_movement (simple : NonabelianSimple T) (two : Readout.Two T) (k) :
    Spells T CosetWords.Whole k (span m k) := by
  obtain ⟨s,h,Z,rep⟩ := finite_reps simple two k
  obtain ⟨n,G,E,L,sys⟩ := ReadingInterval.system rep
  have sep : Coord.Separates G T E :=
    fun x e => sys.sep _ _ (fun i => (e i).trans (sys.hom i).one.symm)
  have est := Powers.simple_power simple (onto simple rep sys) sep
  have le := Nat.le_trans est (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)) (diameter T))
  obtain ⟨V⟩ := Gain.pairs (cost n) m
  have hom : Hom T T id := fun _ _ => rfl
  have gen : CosetWords.SignedGenerates T id := fun x => Powers.in_span T id x
  have all (y : Fin m) : (∃ x, id x = y) ↔ CosetWords.Whole y :=
    ⟨fun _ => trivial,fun _ => ⟨y,rfl⟩⟩
  have words := (CosetWords.diam_spec G _).mp le _ (generates simple rep sys hom gen V)
  exact move_all simple rep sys hom all V words
    (log_bound sys (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m))) h)

end

/-! ## The inverse-pair argument for the small-order family -/

theorem parity (u v) : 1+(u+u) ≠ 2*v := by
  rw [← Nat.two_mul,Nat.add_comm]
  intro e
  rcases Nat.lt_or_ge u v with h|h
  · have l := Nat.mul_le_mul_left 2 h
    rw [Nat.mul_succ,← e] at l
    exact Nat.not_succ_le_self _ l
  have l := Nat.mul_le_mul_left 2 h
  rw [← e] at l
  exact Nat.not_succ_le_self _ l

theorem inverse_pairs (T : FinGroup m) (even : 2 ∣ m) :
    ∃ x, x ≠ T.one ∧ T.mul x x = T.one := by
  rcases casesOf (fun x => x ≠ T.one ∧ T.mul x x = T.one) with h|h
  · exact h
  let P := fun x => x ≠ T.one
  let Q := fun x : Fin m => x.val < (T.inv x).val
  have sub (x) (hx : Q x) : P x := by
    intro e
    unfold Q at hx
    rw [e,inv_one] at hx
    exact Nat.lt_irrefl _ hx
  let f : FinBij m := ⟨T.inv,T.inv,inv_inv T,inv_inv T⟩
  have e : coreCard Q = coreCard (fun x => P x ∧ ¬Q x) := by
    apply card_reindex f
    intro x
    change (T.inv x).val < (T.inv (T.inv x)).val ↔ P x ∧ ¬Q x
    rw [inv_inv]
    constructor
    · intro lt
      refine ⟨?_,fun e => Nat.lt_asymm lt e⟩
      intro e
      rw [e,inv_one] at lt
      exact Nat.lt_irrefl _ lt
    rintro ⟨p,q⟩
    have ne : (T.inv x).val ≠ x.val := by
      intro eq
      exact h _ ⟨p,(congrArg (T.mul x) (Fin.ext eq).symm).trans (T.mul_inv x)⟩
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt q) ne
  have eq := card_split (P:=P) (Q:=Q) sub
  rw [← e] at eq
  have total := card_split (P:=CosetWords.Whole) (Q:=fun x => x = T.one) (fun _ _ => trivial)
  rw [card_full (P:=CosetWords.Whole) (n:=m) (fun _ => trivial),card_single T.one (fun _ => Iff.rfl),
    card_congr (P:=fun x => CosetWords.Whole x ∧ ¬x = T.one) (Q:=P) (fun _ => ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩),← eq] at total
  obtain ⟨v,w⟩ := even
  exact (parity _ _ (total.trans w)).elim

theorem finite_involution (T : FinGroup m) (even : 2 ∣ m) : SmallInvolution T m := by
  obtain ⟨x,ne,e⟩ := inverse_pairs T even
  exact ⟨x,ne,e,m,Nat.le_refl _,id,fun _ _ => ⟨_,rfl⟩⟩

section
open SWP.Affine (gp gp_one)
open SWP.ClassicalPowers (address address_value Uniform)

/-! ## All probe data for a small nonabelian simple group -/

theorem repetitions (T : FinGroup m) (k) : Alt.FixedCost T k (fun x => gp T x k) := by
  induction k with
  | zero => exact ⟨[],Nat.le_refl _,fun _ => rfl⟩
  | succ k ih => exact ih.mul (Alt.input T)

theorem small_words (T : FinGroup m) : Uniform T m := by
  apply ClassicalPowers.uniform
  intro z
  exact ((repetitions T (address T z).val).congr (address_value T z)).mono
    (Nat.le_of_lt (address T z).isLt)

theorem every_hit (T : FinGroup m) (z : Fin m) :
    m ≤ m*coreCard (AltSample.Hit T 1 z) := by
  have p : 1 ≤ coreCard (AltSample.Hit T 1 z) := card_pos (i:=z) (gp_one T z)
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ p)

theorem small_offers (simple : NonabelianSimple T) (two : Readout.Two T) :
    Offers T id (fun _ => CosetWords.Whole) (m*m) (span m) := by
  refine ⟨fun _ => CosetWords.whole_subgroup T,fun _ => trivial,?_,fun _ => finite_movement simple two⟩
  rw [Probability.sumFin_const,card_full (P:=CosetWords.Whole) (fun _ => trivial)]

theorem small (simple : NonabelianSimple T) (two : Readout.Two T) (even : 2 ∣ m)
    (ore : Mixed.Ore T) : Admits T (m^10) (span m) := by
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt
  have l := Nat.pow_le_pow_right pos (by decide : 1 ≤ 10)
  rw [Nat.pow_one] at l
  have z := Nat.pow_le_pow_right pos (by decide : 2 ≤ 10)
  rw [Nat.pow_two] at z
  have hits : ClassicalSampling.Hits T id 1 m := ⟨every_hit T _,fun _ => every_hit T _⟩
  exact ⟨m,id,fun _ => CosetWords.Whole,fun _ => inferInstance,
    fun θ _ i => ⟨θ i,rfl⟩,⟨_,Nat.le_refl _,Mixed.simple_data simple ore⟩,(small_words T).mono l,
    (small_offers simple two).mono z (fun _ => Nat.le_refl _),
    ⟨1,by decide,Nat.le_trans pos l,ClassicalData.hits_mono hits l⟩,
    (finite_involution T even).mono l⟩

end

section
open SWP.Pure (Alternating cycle Triple move_cycle)
open SWP.Support (Action Injective)
open SWP.Clique (localGroup region)
variable {A : Action T d} {W : Fin 5 → Fin d} {θ α β : Fin m → Fin m} {z : Fin m}
  {f : Fin d → Fin d}

/-! ## Every automorphism of the large alternating group acts by permuting points -/

structure Spatial (A : Action T d) (θ : Fin m → Fin m) (f : Fin d → Fin d) : Prop where
  inj : Injective f
  onto : ∀ y, ∃ x, f x = y
  action : ∀ z i, A.act (θ z) (f i) = f (A.act z i)

/-- Apply the same point-recovery circuit to a list of every element
and its entrywise image. Both lists cover all three-cycles. -/
theorem spatial (big : 9 ≤ d) (alt : Alternating A) (aut : Auto T θ) :
    ∃ f, Spatial A θ f := by
  have cover : Error.Covers A id := fun c => alt.full _ (Pure.cycle_even c.ok)
  have other : Error.Covers A θ := by
    intro c
    obtain ⟨x,h⟩ := cover c
    obtain ⟨i,e⟩ := aut.onto x
    exact ⟨i,by rw [e]; exact h⟩
  obtain ⟨C,_,read,can⟩ := Points.find_points (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m))) d
  obtain ⟨N,l⟩ := read m T d A id big (Nat.le_refl _) alt cover
  obtain ⟨M,r⟩ := read m T d A θ big (Nat.le_refl _) alt other
  have e := (can _ _ _ _ _ _ _ _ _ _ θ l r ⟨aut.mul,aut.onto⟩ aut.inj (fun _ => rfl)).2
  let f := fun i => M.invFun (N.toFun i)
  let g := fun i => N.invFun (M.toFun i)
  have left (i) : g (f i) = i := by unfold g f; rw [M.left_inv,N.right_inv]
  have right (i) : f (g i) = i := by unfold g f; rw [N.left_inv,M.right_inv]
  refine ⟨f,fun i j h => (left i).symm.trans ((congrArg g h).trans (left j)),
    fun y => ⟨_,right y⟩,?_⟩
  intro z i
  have h := Fin.ext (e z (N.toFun i) (N.toFun i) rfl)
  change N.toFun (A.act z (N.invFun (N.toFun i))) = M.toFun (A.act (θ z) (f i)) at h
  rw [N.right_inv] at h
  exact (M.right_inv _).symm.trans (congrArg M.invFun h.symm)

theorem Spatial.cycle (p : Spatial A θ f) {a b c : Fin d}
    (h : ∀ i, A.act z i = Pure.cycle a b c i) :
    ∀ i, A.act (θ z) i = Pure.cycle (f a) (f b) (f c) i := by
  intro i
  obtain ⟨x,rfl⟩ := p.onto i
  rw [p.action,h,move_cycle p.inj]

theorem invariant (big : 9 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    Invariant T S := by
  intro θ h i
  rcases list.only i with eq|⟨c,p⟩
  · rw [eq,Readings.auto_one h]
    exact list.unit
  obtain ⟨f,a⟩ := spatial big alt h
  have t : Triple (f c.a) (f c.b) (f c.c) :=
    ⟨fun e => c.ok.1 (a.inj _ _ e),fun e => c.ok.2.1 (a.inj _ _ e),
      fun e => c.ok.2.2 (a.inj _ _ e)⟩
  obtain ⟨j,e⟩ := list.includeThree ⟨_,_,_,t⟩
  exact ⟨j,alt.faithful _ _ (fun x => (e x).trans
    (a.cycle (a:=c.a) (b:=c.b) (c:=c.c) p x).symm)⟩

end

section
open SWP.Pure (Alternating cycle Triple move_cycle)
open SWP.Support (Action Injective)
open SWP.Clique (localGroup region)
variable {A : Action T d} {W : Fin 5 → Fin d} {θ α β : Fin m → Fin m} {z : Fin m}
  {f : Fin d → Fin d}
open SWP.Affine (gp gp_add gp_one)
variable {V : FinGroup b} {P : Action V d} {ι : Fin m → Fin b} {x₀ z₀ : Fin b}
  {r₀ : Int → Fin a → Fin m}

/-! ## A single symmetric group for the return permutations -/

structure Ambient (A : Action T d) (P : Action V d) (ι : Fin m → Fin b) : Prop where
  faith : ∀ u v, (∀ i, P.act u i = P.act v i) → u = v
  acts : ∀ x i, P.act (ι x) i = A.act x i
  full : ∀ f, Injective f → ∃ u, ∀ i, P.act u i = f i

theorem ambient (A : Action T d) :
    ∃ b, ∃ V : FinGroup b, ∃ P : Action V d, ∃ ι, Ambient A P ι := by
  obtain ⟨b,V,P,faith,full⟩ := Gain.symmetric d
  obtain ⟨ι,h⟩ := CosetWords.finite_selection (fun x u => ∀ i, P.act u i = A.act x i)
    (fun x => full _ (A.inj x))
  exact ⟨b,V,P,ι,faith,h,full⟩

theorem Ambient.map (M : Ambient A P ι) : Hom T V ι := by
  intro x y
  exact M.faith _ _ (fun i => by rw [M.acts,A.mul,P.mul,M.acts,M.acts])

theorem Ambient.inj (M : Ambient A P ι) (alt : Alternating A) :
    ∀ x y, ι x = ι y → x = y := by
  intro x y e
  exact alt.faithful _ _ (fun i => by rw [← M.acts,e,M.acts])

theorem Ambient.implement (M : Ambient A P ι)
    (big : 9 ≤ d) (alt : Alternating A) (aut : Auto T θ) :
    ∃ x, ∀ z, ι (θ z) = conjugate V x (ι z) := by
  obtain ⟨f,p⟩ := spatial big alt aut
  obtain ⟨x,h⟩ := M.full f p.inj
  refine ⟨x,fun z => M.faith _ _ ?_⟩
  intro i
  obtain ⟨j,rfl⟩ := p.onto i
  rw [M.acts,p.action,conjugate,P.mul,P.mul,← h j,P.undo,M.acts,h]

theorem Ambient.inside (M : Ambient A P ι) (h : localGroup A W z) :
    Extract.Inside P (region W) (ι z) :=
  fun i e => Clique.localized _ _ _ h i (fun k => e ((M.acts z i).trans k))

/-! ## Removing the first-visit change of coordinates -/

def start (V : FinGroup b) (t j : Nat) (z₀ : Fin b) := if j = t then z₀ else V.one

structure Return (V : FinGroup b) (ι : Fin m → Fin b) (T : FinGroup m) (Y : Fin a → Fin m)
    (r : Int → Fin a → Fin m) (h t : Nat) (β : Fin m → Fin m) (x : Fin b) : Prop where
  visit : t < h
  change : Auto T β
  at_start : ∀ j, j < h → ∀ z, ι (β (r (move 0 j) z)) = start V t j (ι (Y z))
  step : ∀ i z, ι (β (r (move i h) z)) = conjugate V x (ι (β (r i z)))

theorem normalize (M : Ambient A P ι) (big : 9 ≤ d) (alt : Alternating A)
    (w : Readings.Window T Y r₀ h t θ α) :
    ∃ β x, Return V ι T Y r₀ h t β x := by
  obtain ⟨β,a,l,r⟩ := Readings.reverse w.init
  obtain ⟨x,p⟩ := M.implement big alt (Readings.comp a (Readings.comp w.ret w.init))
  refine ⟨β,x,w.visit,a,?_,?_⟩
  · intro j h z
    unfold start
    by_cases e : j = t
    · rw [ite_eq_left e,e,w.hit,l]
    rw [ite_eq_right e,w.miss _ h e,Readings.auto_one a,M.map.one]
  intro i z
  rw [w.repeat_at,← p]
  exact congrArg (fun u => ι (β (θ u))) (r _).symm

theorem Return.forward (f : Return V ι T Y r₀ h t β x₀)
    (j) (lt : j < h) (q) (z) :
    ι (β (r₀ (move 0 (h*q+j)) z)) = conjugate V (gp V x₀ q) (start V t j (ι (Y z))) := by
  induction q with
  | zero => rw [Nat.mul_zero,Nat.zero_add,f.at_start _ lt,gp,conjugate_one]
  | succ q ih =>
    rw [Nat.mul_succ,Nat.add_right_comm,move_add,f.step,ih,← conjugate_mul]
    have e : V.mul x₀ (gp V x₀ q) = gp V x₀ (q+1) := by
      rw [Nat.add_comm q,gp_add,gp_one]
    rw [e]

end

end SWP.ModelProbes
