import SWP.S06FactorActions.Dictionaries.AltInvert
import SWP.S06FactorActions.Dictionaries.Loops
import SWP.S06FactorActions.Orbits.OrbitPull
import SWP.S06FactorActions.Dictionaries.Transport
import SWP.S06FactorActions.Dictionaries.OrbitTriples

/-! # Uniform transports in the group multiplication order -/

namespace SWP.AltLoops
open SWP.PositiveWalk SWP.Pure SWP.Section
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small expand)
open SWP.Gate (Bound)
open SWP.OrbitPull (Node)
variable {n m a b c d f l r Q K D u v h j k : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b} {A : Action T d}
  {π : Fin b → Fin n → Fin m} {σ : Fin n → Fin b → Fin m → Fin m} {Y : Fin l → Fin m}
  {W : Dictionary a r} {J : Dictionary a a} {U : Dictionary a c}
set_option exponentiation.threshold 1000

section
open SWP.Transport (Reach run rev Uniform)

def table (F : Action G b) (S : Fin a → Fin n) : Transport.Table a b :=
  fun i => F.act (S i)

theorem reaches (F : Action G b) (S : Fin a → Fin n) (x : Fin b) (w : SignedWord a) :
    Reach (table F S) x (F.act (evalWord G S w) x) := by
  induction w with
  | nil => rw [evalWord,F.one]; exact .start
  | cons z w ih =>
    obtain ⟨i,dir⟩ := z
    rw [evalWord,F.mul]
    cases dir with
    | true => exact .step i ih
    | false =>
      apply Reach.back i
      change Reach _ _ (F.act (S i) (F.act (G.inv (S i)) _))
      rw [F.redo]
      exact ih

theorem runs (F : Action G b) (S : Fin a → Fin n) (x : Fin b) (p : PositiveWord a) :
    F.act (evalPositive G S (rev p)) x = Transport.run (table F S) x p := by
  induction p generalizing x with
  | nil => exact F.one _
  | cons i p ih =>
    rw [rev,word_eval_append,F.mul,evalPositive,evalPositive,G.mul_one]
    exact ih (F.act (S i) x)

theorem send {L : List (PositiveWord a)} (good : Uniform D L) (fit : b ≤ D)
    (trans : Blocks.Transitive F) (gen : CosetWords.SignedGenerates G S) (x y : Fin b) :
    ∃ s ∈ L.map rev, F.act (evalPositive G S s) x = y := by
  obtain ⟨g,e⟩ := trans x y
  obtain ⟨w,rfl⟩ := gen g
  obtain ⟨p,hp,eq⟩ := good _ (table F S) fit (fun i => F.inj (S i)) _ _ (reaches F S x w)
  exact ⟨_,Sweep.mem_map_of hp _,(runs F S x p).trans (eq.trans e)⟩

end

section
open SWP.Transport (trials horizon rev)

/-! ## One polynomial loop alphabet for every admissible action -/

def count (K a r : Nat) := (trials a (K*K)+1)*(Error.stride r)^5*(a+1)
def cost (K a u v : Nat) := (5*u+horizon a (K*K)+1)*(v+1)

def Includes (W : Dictionary a r) (ws : List (PositiveWord a)) (s : PositiveWord a) :=
  ∀ w : PositiveWord r, w.length ≤ 5 → expand W w ++ s ∈ ws

set_option genInjectivity false in
structure Plan (K : Nat) (W : Dictionary a r) (J : Dictionary a a) (U : Dictionary a c) where
  ws : List (PositiveWord a)
  nil : [] ∈ ws
  idx : Loops.Indexes (Loops.alphabet J ws) U
  sub : ∀ i, U i ∈ Loops.alphabet J ws
  size : c ≤ count K a r
  short : ∀ u v, Small W u → Small J v → Small U (cost K a u v)
  covers : ∀ n b (G : FinGroup n) (S : Fin a → Fin n) (F : Action G b),
    b ≤ K*K → Blocks.Transitive F → CosetWords.SignedGenerates G S →
      ∀ x y, ∃ s, F.act (evalPositive G S s) x = y ∧ Includes W ws s

theorem plan (pk : 0 < K) (W : Dictionary a r) (J : Dictionary a a) :
    ∃ c, ∃ U : Dictionary a c, Nonempty (Plan K W J U) := by
  obtain ⟨L,len,small,good⟩ := Transport.transports a (Nat.mul_pos pk pk)
  obtain ⟨B,short,full⟩ := Error.words r 5
  let M : List (PositiveWord a) := [] :: L.map rev
  let build := fun (s : PositiveWord a) i => expand W ((B i).map Prod.fst) ++ s
  let ws := Gate.grid build M
  have covers (s) (hs : s ∈ M) : Includes W ws s := by
    intro w le
    obtain ⟨i,e⟩ := full (positiveToSigned w) (Nat.le_trans
      (Nat.le_of_eq (positiveToSigned_length _)) le)
    have back : (positiveToSigned w).map Prod.fst = w := by
      clear e
      induction w with
      | nil => rfl
      | cons z w ih => exact congrArg (List.cons z) (ih (Nat.le_of_succ_le le))
    refine Gate.grid_mem.mpr ⟨_,hs,i,?_⟩
    dsimp only [build]
    rw [e,back]
  obtain ⟨U,sub,idx⟩ := AltInvert.index (Loops.alphabet J ws) rfl
  refine ⟨_,U,⟨⟨ws,covers [] (.head _) [] (Nat.zero_le _),idx,sub,?_,?_,?_⟩⟩⟩
  · have h := Loops.count J ws
    have eq : ws.length = (trials a (K*K)+1)*(Error.stride r)^5 := by
      rw [show ws = Gate.grid build M from rfl,Gate.grid_length]
      change ((L.map rev).length + 1) * _ = _
      rw [List.length_map,len]
    rw [eq] at h
    exact h
  · intro u v su sv i
    apply Loops.bound sv _ (sub i)
    intro p hp
    obtain ⟨s,hs,z,rfl⟩ := Gate.grid_mem.mp hp
    dsimp only [build]
    rw [List.length_append]
    apply Nat.add_le_add
    · have h := AltInvert.expand_length su ((B z).map Prod.fst)
      rw [List.length_map] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (short _))
    change s ∈ ([] :: L.map rev) at hs
    cases hs with
    | head => exact Nat.zero_le _
    | tail _ hs =>
      obtain ⟨q,hq,rfl⟩ := Sweep.mem_map_cases hs
      rw [Transport.cost]
      exact Nat.le_of_lt (small q hq)
  intro n b G S F fit tr gen x y
  obtain ⟨s,hs,e⟩ := send good fit tr gen x y
  exact ⟨_,e,covers s (.tail _ hs)⟩

end

section

/-! ## Trivial projections and transport of a live entry -/

/-- The product may be pulled back along a quotient. We only need homomorphisms
on that subgroup and equivariance under the ambient group. -/
structure Frame (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin b → Fin n → Fin m) (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) : Prop where
  normal : SimpleQuotients.Normal G H
  hom : ∀ i, Hom G H T (π i)
  wreath : OrbitAction.Wreath G T F σ
  act : OrbitAction.Realizes G H T π F σ
  trans : Blocks.Transitive F

def invisible (H : Fin n → Prop) (T : FinGroup m) (π : Fin b → Fin n → Fin m) (x : Fin n) :=
  H x ∧ ∀ i, π i x = T.one

namespace Frame
variable (p : Frame G H T π F σ)
include p

theorem fixed (g i) : σ g i T.one = T.one :=
  (show KernelTests.Hom T T (σ g i) from (p.wreath.auto g i).mul).one

theorem kernel : SimpleQuotients.Normal G (invisible H T π) := by
  have h := p.normal.1
  apply SimpleQuotients.normal_of_closed
  · refine ⟨⟨h.1,fun i => (p.hom i).one h⟩,?_,?_⟩
    · intro x y hx hy
      refine ⟨h.2.1 _ _ hx.1 hy.1,?_⟩
      intro i
      rw [p.hom i _ _ hx.1 hy.1,hx.2,hy.2,T.one_mul]
    intro x hx
    refine ⟨h.2.2 _ hx.1,?_⟩
    intro i
    rw [(p.hom i).inv h hx.1,hx.2,← T.mul_one (T.inv T.one),T.inv_mul]
  intro g x hx
  refine ⟨(p.normal.2 _ _).mpr hx.1,?_⟩
  intro i
  have e := p.act g (F.act (G.inv g) i) x hx.1
  rw [F.redo,hx.2,p.fixed] at e
  exact e.symm

theorem shift {x : Fin n} (hx : H x) {i j : Fin b} (ne : π i x ≠ T.one)
    {g} (e : F.act g i = j) : π j (conjugate G g x) ≠ T.one := by
  intro z
  apply ne
  apply (p.wreath.auto g i).inj
  rw [p.act _ _ _ hx,e,z,p.fixed]

end Frame

def faults (G : FinGroup n) (S : Fin a → Fin n) (J : Dictionary a a) : Fin a → Fin n :=
  val G S (Loops.err J)

theorem dichotomy (T : FinGroup m) (π : Fin b → Fin n → Fin m) (err : Loops.Errors G S H J) :
    (∃ i z, π i (faults G S J z) ≠ T.one) ∨ Loops.Errors G S (invisible H T π) J := by
  let R := fun i => ∃ z, π i (faults G S J z) ≠ T.one
  have dec (i) : R i ∨ ¬R i := by
    rcases Counting.casesOf (fun z => π i (faults G S J z) ≠ T.one) with yes|no
    · exact Or.inl yes
    exact Or.inr (fun ⟨z,h⟩ => no z h)
  rcases Coord.finite_cases R dec with yes|no
  · exact Or.inl yes
  refine Or.inr (fun z => ⟨err z,fun i => ?_⟩)
  by_cases e : π i (faults G S J z) = T.one
  · exact e
  exact False.elim (no i ⟨z,e⟩)

end

/-! ## Replacing the transported enlargement by pairs of loops -/

def shifted (G : FinGroup n) (S : Fin a → Fin n) (J : Dictionary a a) (s : PositiveWord a) :=
  fun i => conjugate G (evalPositive G S s) (faults G S J i)

theorem Plan.inside (p : Plan K W J U) (h : SimpleQuotients.Normal G H)
    (err : Loops.Errors G S H J) (i) : H (val G S U i) := Loops.all h err (p.sub i)

theorem Plan.pairs (p : Plan K W J U) (q : Triples.Plan r a) {s} (inc : Includes W p.ws s)
    (j) : ∃ w : SignedWord c, w.length ≤ 2 ∧ ∀ n (G : FinGroup n) (S : Fin a → Fin n),
    evalWord G (val G S U) w = q.letters G (val G S W) (shifted G S J s) j := by
  obtain ⟨w,len,eq⟩ := Loops.signed p.idx (inc (q.word j) (q.length _)) (q.dir.source j)
  refine ⟨_,len,?_⟩
  intro n G S
  have e := eq n G S
  rw [word_eval_append,AltInvert.evaluate,conjugate_mul] at e
  exact e

theorem double {X : Fin c → Fin m} {V : Fin r → Fin m} (dia : SignedDiameterLe T V (4*d))
    (pairs : ∀ j, ∃ w : SignedWord c, w.length ≤ 2 ∧ evalWord T X w = V j) :
    SignedDiameterLe T X (8*d) := by
  obtain ⟨B,all⟩ := CosetWords.finite_selection _ pairs
  intro g
  obtain ⟨w,len,eq⟩ := dia g
  refine ⟨CosetWords.lift B w,?_,?_⟩
  · have e : 4*d*2 = 8*d := by rw [Nat.mul_assoc,Nat.mul_comm d 2,← Nat.mul_assoc]
    exact Nat.le_trans (CosetWords.lift_length B (fun j => (all j).1) w)
      (Nat.le_trans (Nat.mul_le_mul_right 2 len) (Nat.le_of_eq e))
  rw [CosetWords.lift_eval]
  exact (CosetWords.map_eval T T id (fun _ _ => rfl) _ V (fun j => (all j).2) w).trans eq

theorem Plan.diameter (p : Plan K W J U) (frame : Frame G H T π F σ)
    (err : Loops.Errors G S H J) (raw : Triples.Raw F σ (val G S W) T Y)
    (list : Cycles.Listing A Y) (alt : Alternating A) (big : 5 ≤ d)
    (i) {s} (inc : Includes W p.ws s) (live : ∃ z, π i (shifted G S J s z) ≠ T.one) :
    SignedDiameterLe T (fun j => π i (val G S U j)) (8*d) := by
  obtain ⟨q⟩ := Triples.plan r a
  have mem : ∀ z, H (shifted G S J s z) := fun z => (frame.normal.2 _ _).mpr (err z)
  have contains := q.contains (raw.projects frame.act i) frame.normal list alt mem
  apply double (Error.alternating contains live big alt list.includeThree)
  intro j
  obtain ⟨w,len,e⟩ := p.pairs q inc j
  refine ⟨_,len,?_⟩
  rw [← Triples.project frame.normal.1 (frame.hom i) (p.inside frame.normal err),e]

/-! ## The diameter dichotomy including the case of zero errors -/

def projected (G : FinGroup n) (S : Fin a → Fin n) (U : Dictionary a c)
    (π : Fin b → Fin n → Fin m) (i : Fin b) := fun j => π i (val G S U j)

theorem Plan.all (p : Plan K W J U) (frame : Frame G H T π F σ)
    (err : Loops.Errors G S H J) (raw : Triples.Raw F σ (val G S W) T Y)
    (list : Cycles.Listing A Y) (alt : Alternating A) (big : 5 ≤ d)
    (fit : b ≤ K*K) (gen : CosetWords.SignedGenerates G S) :
    (∀ i j, projected G S U π i j = T.one) ∨
    (∀ i, SignedDiameterLe T (projected G S U π i) (8*d)) := by
  rcases dichotomy T π err with ⟨x,z,ne⟩|silent
  · right
    intro i
    obtain ⟨s,e,inc⟩ := p.covers n b G S F fit frame.trans gen x i
    exact p.diameter frame err raw list alt big i inc ⟨z,frame.shift (err z) ne e⟩
  exact Or.inl (fun i j => (p.inside frame.kernel silent j).2 i)

theorem Plan.allowed (p : Plan K W J U) (frame : Frame G H T π F σ)
    (err : Loops.Errors G S H J) (raw : Triples.Raw F σ (val G S W) T Y)
    (list : Cycles.Listing A Y) (alt : Alternating A) (big : 10 ≤ d) (le : d ≤ Q)
    (fit : b ≤ K*K) (gen : CosetWords.SignedGenerates G S) (i) :
    AltInvert.Allowed T (projected G S U π i) Q (8*Q) := by
  rcases p.all frame err raw list alt (Nat.le_trans (by decide : 5 ≤ 10) big) fit gen with
    silent|live
  · exact Or.inl (silent i)
  exact AltInvert.Allowed.weaken (D := 8*d) (Or.inr ⟨_,A,big,le,alt,live i⟩)
    (Nat.mul_le_mul_left 8 le)

theorem Plan.invisible (p : Plan K W J U) (frame : Frame G H T π F σ)
    (err : Loops.Errors G S H J) {P : Dictionary c c}
    (success : ∀ i, WordMerge.Succeeds T (projected G S U π i) P) (j) :
    invisible H T π (G.mul (val G S U j) (evalPositive G S (expand U (P j)))) := by
  rw [AltInvert.evaluate]
  have inside := p.inside frame.normal err
  have sub := frame.normal.1
  have mem := Powers.word_in sub inside (positiveToSigned (P j))
  rw [evalPositive_asSigned] at mem
  refine ⟨sub.2.1 _ _ (inside j) mem,fun i => ?_⟩
  rw [frame.hom i _ _ (inside j) mem,← evalPositive_asSigned,
    Triples.project sub (frame.hom i) inside,evalPositive_asSigned]
  exact success i j

section
variable {P : FinGroup f} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {x y : Fin n}

/-! ## Reading product entries from the orbit quotient -/

theorem transitive (p : Node G H T ψ P θ) : Blocks.Transitive p.F := by
  intro i j
  obtain ⟨g,h⟩ := p.coord.orbit i j
  refine ⟨g,OrbitAction.Sends.unique p.coord ?_ h⟩
  intro y hy
  rw [← p.law _ _ _ hy]
  have id : p.σ g i p.T.one = p.T.one :=
    (show KernelTests.Hom p.T p.T (p.σ g i) from (p.wreath.auto g i).mul).one
  exact ⟨fun e => (p.wreath.auto g i).inj _ _ (e.trans id.symm),
    fun e => (congrArg _ e).trans id⟩

theorem same_action (p : Node G H T ψ P θ) (eq : ψ x = ψ y) (i z) :
    p.σ x i z = p.σ y i z := by
  have h : ψ (G.mul x (G.inv y)) = T.one := by
    rw [p.action.map_mul,p.action.inv,eq,T.mul_inv]
  have k := (OrbitTests.action_kernel p.coord p.wreath p.law _).mp ((p.kernel _).mp h)
  have e := p.wreath.mul (G.mul x (G.inv y)) y i z
  rw [G.mul_assoc,G.inv_mul,G.mul_one,k.2] at e
  exact e

theorem unique_inner (simple : SimpleQuotients.NonabelianSimple T) {u v : Fin m}
    (eq : ∀ z, conjugate T u z = conjugate T v z) : u = v := by
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply Mixed.center simple
  intro z
  rw [conjugate_mul,eq,← conjugate_mul,T.mul_inv,conjugate_one]

theorem decode (simple : SimpleQuotients.NonabelianSimple T) (α : Fin m → Fin m) :
    ∃ u, ∀ v, (∀ z, α z = conjugate T v z) → u = v := by
  rcases Counting.casesOf (fun v => ∀ z, α z = conjugate T v z) with ⟨u,h⟩|no
  · exact ⟨u,fun v e => unique_inner simple (fun z => (h z).symm.trans (e z))⟩
  exact ⟨T.one,fun v h => False.elim (no v h)⟩

def Extends (p : Node G H T ψ P θ) (ρ : Fin p.b → Fin n → Fin p.d) :=
  ∀ i x y, H y → ψ x = ψ y → ρ i x = p.π i y

theorem extend (p : Node G H T ψ P θ) : ∃ ρ, Extends p ρ := by
  refine CosetWords.finite_selection (fun i (r : Fin n → Fin p.d) =>
    ∀ x y, H y → ψ x = ψ y → r x = p.π i y) ?_
  intro i
  refine CosetWords.finite_selection (fun x (u : Fin p.d) =>
    ∀ y, H y → ψ x = ψ y → u = p.π i y) ?_
  intro x
  obtain ⟨u,e⟩ := decode p.coord.simple (p.σ x i)
  exact ⟨u,fun y hy eq => e _ (fun z => (same_action p eq i z).trans (p.inner hy i z))⟩

end

section
variable {P : FinGroup f} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {x y : Fin n}

/-! ## The full inverse image of the product in an orbit quotient -/

def product (ψ : Fin n → Fin m) (H : Fin n → Prop) (x) := SimpleQuotients.Image ψ H (ψ x)

theorem normal (ep : SimpleQuotients.Epi G T ψ) (h : SimpleQuotients.Normal G H) :
    SimpleQuotients.Normal G (product ψ H) := by
  have q := ep.image h
  apply SimpleQuotients.normal_of_closed
  · unfold product
    refine ⟨?_,?_,?_⟩
    · change SimpleQuotients.Image ψ H (ψ G.one)
      rw [ep.one]
      exact q.1.1
    · intro x y hx hy
      rw [ep.map_mul]
      exact q.1.2.1 _ _ hx hy
    intro x hx
    rw [ep.inv]
    exact q.1.2.2 _ hx
  intro g x hx
  unfold product
  rw [ep.conj]
  exact (q.2 _ _).mpr hx

variable {p : Node G H T ψ P θ} {ρ : Fin p.b → Fin n → Fin p.d}

theorem Extends.frame (e : Extends p ρ) :
    Frame G (product ψ H) p.T ρ p.F p.σ := by
  have sub := Triples.normal p.coord
  refine ⟨normal p.action sub,?_,p.wreath,?_,transitive p⟩
  · intro i x y hx hy
    obtain ⟨v,hv,ev⟩ := hx
    obtain ⟨w,hw,ew⟩ := hy
    have mul : ψ (G.mul x y) = ψ (G.mul v w) := by
      rw [p.action.map_mul,p.action.map_mul,ev,ew]
    rw [e i _ _ (sub.1.2.1 _ _ hv hw) mul,e i _ _ hv ev.symm,e i _ _ hw ew.symm]
    exact (p.coord.onto i).mul _ _ hv hw
  intro g i x hx
  obtain ⟨v,hv,ev⟩ := hx
  have eq : ψ (conjugate G g x) = ψ (conjugate G g v) := by
    rw [p.action.conj,p.action.conj,ev]
  rw [e i _ _ hv ev.symm,e _ _ _ ((sub.2 _ _).mpr hv) eq]
  exact p.law g i v hv

theorem Extends.trivial (e : Extends p ρ) (hx : invisible (product ψ H) p.T ρ x) :
    ψ x = T.one := by
  obtain ⟨⟨v,hv,ev⟩,all⟩ := hx
  rw [← ev]
  apply (p.kernel v).mpr
  intro i y hy
  have h : Hom G H p.T (p.π i) := (p.coord.onto i).mul
  have unit := (e i _ _ hv ev.symm).symm.trans (all i)
  rw [h.conj p.coord.normal.group hv hy,unit,conjugate_one]

theorem evaluate (ep : SimpleQuotients.Epi G T ψ) (S : Fin a → Fin n) (w : PositiveWord a) :
    ψ (evalPositive G S w) = evalPositive T (fun i => ψ (S i)) w := by
  induction w with
  | nil => exact ep.one
  | cons i w ih => rw [evalPositive,ep.map_mul,ih]; rfl

end

/-! ## Pricing the common dictionary in the ambient parameter -/

def degree (h : Nat) : Nat :=
  let bits := 4+h+5+1
  let trials := 3+(bits+1)
  let alphabet := trials+1+(1+h+1)*5+(h+1)
  alphabet+4+1

def limit (K Q h : Nat) := AltInvert.limit K Q (degree h)

theorem bound (two : 2 ≤ K) (fit : Q ≤ K) (letters : a ≤ K^h) (words : r ≤ K^h) :
    count K a r + 8*Q ≤ K^(degree h) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl 1⟩
  have double : Bound K 1 2 := Bound.num two (by decide)
  have times : Bound K 3 8 := Bound.num two (by decide)
  have x : Bound K h a := ⟨letters⟩
  have y : Bound K h r := ⟨words⟩
  have z : Bound K 1 Q := ⟨Nat.le_trans fit (Naming.unit_bound K).le⟩
  have sq := (Naming.unit_bound K).prod (Naming.unit_bound K)
  have bits := ((sq.exp 2).prod x).plus (sq.plus sq two) two
  have trials := (double.prod sq).prod (bits.plus one two)
  have stride := (double.prod y).plus one two
  have price := ((trials.plus one two).prod (stride.exp 5)).prod (x.plus one two)
  exact (price.plus (times.prod z) two).le

def Good (Q : Nat) (P : Dictionary c c) :=
  ∀ n (G : FinGroup n) (S : Fin c → Fin n), AltInvert.Allowed G S Q (8*Q) →
    WordMerge.Succeeds G S P

theorem Plan.inverse (p : Plan K W J U) (big : 10 ≤ Q) (fit : Q ≤ K)
    (letters : a ≤ K^h) (words : r ≤ K^h) :
    ∃ P : Dictionary c c, Small P (limit K Q h) ∧ Good Q P := by
  have two := Nat.le_trans (by decide : 2 ≤ 10) (Nat.le_trans big fit)
  have h := bound two fit letters words
  exact AltInvert.simultaneous big fit
    (Nat.le_trans p.size (Nat.le_trans (Nat.le_add_right _ _) h))
    (Nat.le_trans (Nat.le_add_left _ _) h)

end SWP.AltLoops
