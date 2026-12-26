import SWP.S03GroupWords.SimpleGroups.PairCounting
import SWP.S08OrbitComparisons.Classical.ReadingsAuto

/-! # A cyclic shift whose only nonidentity label occurs at the wrap -/

namespace SWP.Readings
open SWP.PositiveWalk SWP.Counting
open SWP.ReadingShift (Vector singleton Reading Representatives)
open SWP.Interval (move move_one)
open SWP.Outer (Auto)
open SWP.SimpleQuotients (NonabelianSimple)
variable {n m a b d e h t k q s u p l : Nat} {T : FinGroup m} {f g α θ : Fin m → Fin m}
  {i j v w : Fin d} {C B : Vector m d → Vector m d} {Y : Fin a → Fin m} {r z : Int → Fin a → Fin m}

section

def next (pos : 0 < h) (i : Fin h) : Fin h :=
  if e : i.val+1 < h then ⟨i.val+1,e⟩ else ⟨0,pos⟩

theorem next_inj (pos : 0 < h) (i j : Fin h) (e : next pos i = next pos j) : i = j := by
  have eq := congrArg Fin.val e
  by_cases a : i.val+1 < h
  · by_cases b : j.val+1 < h
    · rw [next,next,dite_eq_left a,dite_eq_left b] at eq
      exact Fin.ext (Nat.succ.inj eq)
    rw [next,next,dite_eq_left a,dite_eq_right b] at eq
    exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) eq)
  by_cases b : j.val+1 < h
  · rw [next,next,dite_eq_right a,dite_eq_left b] at eq
    exact False.elim (Nat.ne_of_lt (Nat.succ_pos _) eq)
  apply Fin.ext
  exact Nat.succ.inj ((Nat.le_antisymm i.isLt (Nat.le_of_not_gt a)).trans
    (Nat.le_antisymm (Nat.le_of_not_gt b) j.isLt))

def flag (θ : Fin m → Fin m) (i : Fin h) := if i.val+1 < h then id else θ

def rotation (pos : 0 < h) (θ : Fin m → Fin m) (x : Vector m h) (i) :=
  flag θ i (x (next pos i))

theorem rotate_rev (pos : 0 < h) (a : Auto T θ) : Reversible T (rotation pos θ) := by
  refine inverse_wiring (p:=next pos) (A:=flag θ) ⟨next_inj pos,?_,fun _ _ => rfl⟩
  intro i
  unfold flag
  split
  · exact id_auto T
  exact a

variable {P : Int → Vector m h → Vector m h} {pos : 0 < h}

theorem walk (step : ∀ i x j, P (i+1) x j = rotation pos θ (P i x) j)
    (i x) (j : Nat) (lt : j < h) : P (move i j) x ⟨0,pos⟩ = P i x ⟨j,lt⟩ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [move,← move_one,ih _ (Nat.lt_of_succ_lt lt),step,rotation,flag,ite_eq_left lt,
      next,dite_eq_left lt]
    rfl

theorem wrap (step : ∀ i x j, P (i+1) x j = rotation pos θ (P i x) j)
    (i x) : P (move i h) x ⟨0,pos⟩ = θ (P i x ⟨0,pos⟩) := by
  cases h with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ j =>
    have no := Nat.lt_irrefl (j+1)
    rw [move,← move_one,walk step _ _ j (Nat.lt_succ_self _),step,
      rotation,flag,ite_eq_right no,next,dite_eq_right no]

end

section

/-! ## Realizing every return window and reducing by conjugacy -/

theorem realize (T : FinGroup m) (Y : Fin a → Fin m)
    (le : h ≤ k) (lt : t < h) (ret : Auto T θ) (init : Auto T α) :
    ∃ r, Reading T Y k r ∧ Window T Y r h t θ α := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  obtain ⟨P,b,step,zero⟩ := both_directions (rotate_rev pos ret) (diagonal_rev init)
  let r := fun i z => P i (singleton T ⟨t,lt⟩ (Y z)) ⟨0,pos⟩
  refine ⟨r,⟨h,le,⟨t,lt⟩,⟨0,pos⟩,_,(rotate_rev pos ret).1,P,b,step,fun _ _ => rfl⟩,
    lt,ret,init,fun i z => wrap step i _,?_,?_⟩
  · intro x
    unfold r
    rw [walk step _ _ _ lt,zero,diagonal,ReadingShift.singleton,ite_eq_left rfl]
  intro j hj ne x
  have n : (⟨j,hj⟩ : Fin h) ≠ ⟨t,lt⟩ := fun e => ne (congrArg Fin.val e)
  unfold r
  rw [walk step _ _ _ hj,zero,diagonal,ReadingShift.singleton,ite_eq_right n,auto_one init]

/-- A.16 for the entire automorphism group, including outer automorphisms. -/
structure Classes (T : FinGroup m) (A : Fin s → Fin m → Fin m) : Prop where
  auto : ∀ j, Auto T (A j)
  cover : ∀ θ, Auto T θ → ∃ j f, Auto T f ∧ ∀ x, θ (f x) = f (A j x)

/-- Representatives for restrictions to the fixed list of input elements. -/
structure Restrictions (T : FinGroup m) (Y : Fin a → Fin m)
    (U : Fin b → Fin m → Fin m) : Prop where
  auto : ∀ j, Auto T (U j)
  cover : ∀ θ, Auto T θ → ∃ j, ∀ i, θ (Y i) = U j (Y i)

variable {A : Fin s → Fin m → Fin m} {U : Fin b → Fin m → Fin m}

theorem reduce (c : Classes T A) (u : Restrictions T Y U) (w : Window T Y r h t θ α) :
    ∃ i j f, Auto T f ∧ ∀ z, Window T Y z h t (A i) (U j) →
      ∀ n x, r n x = f (z n x) := by
  obtain ⟨i,f,a,e⟩ := c.cover _ w.ret
  obtain ⟨g,ag,_,right⟩ := reverse a
  obtain ⟨j,m⟩ := u.cover _ (comp ag w.init)
  refine ⟨i,j,f,a,fun _ v => w.equiv v a e ?_⟩
  intro x
  exact (right _).symm.trans (congrArg f (m x))

end

section
variable {A : Fin s → Fin m → Fin m} {U : Fin b → Fin m → Fin m}
open SWP.Extract (pack)

/-! ## A finite array of genuine readings valid for all product sizes at once -/

def visit (i j : Fin k) := if j.val < i.val+1 then j.val else 0

theorem before (i j : Fin k) : visit i j < i.val+1 := by
  unfold visit
  split
  · assumption
  exact Nat.succ_pos _

theorem covering (simple : NonabelianSimple T) (c : Classes T A) (u : Restrictions T Y U)
    (k : Nat) (nz : ∃ x, Y x ≠ T.one) :
    ∃ R : Fin (k*k*(s*b)) → Int → Fin a → Fin m, Representatives T Y k R := by
  obtain ⟨L⟩ := Gain.pairs k k
  obtain ⟨V⟩ := Gain.pairs s b
  obtain ⟨W⟩ := Gain.pairs (k*k) (s*b)
  let I := fun z => L.left (W.left z)
  let J := fun z => L.right (W.left z)
  let X := fun z => V.left (W.right z)
  let Z := fun z => V.right (W.right z)
  let P := fun z r => Reading T Y k r ∧
    Window T Y r ((I z).val+1) (visit (I z) (J z)) (A (X z)) (U (Z z))
  obtain ⟨R,hR⟩ := CosetWords.finite_selection P (fun z =>
    realize T Y (I z).isLt (before (I z) (J z)) (c.auto (X z)) (u.auto (Z z)))
  refine ⟨R,fun z => (hR z).1,fun z => (hR z).2.live nz,?_⟩
  intro r read live
  obtain ⟨h,t,θ,α,le,w⟩ := window simple read live
  obtain ⟨i,j,f,aut,matchR⟩ := reduce c u w
  cases h with
  | zero => exact False.elim (Nat.not_lt_zero _ w.visit)
  | succ h =>
    let l : Fin k := ⟨h,le⟩
    let v : Fin k := ⟨t,Nat.lt_of_lt_of_le w.visit le⟩
    let z := pack (pack l v) (pack i j)
    refine ⟨z,f,aut,matchR (R z) ?_⟩
    have b := (hR z).2
    unfold I J X Z z at b
    rw [W.fst,W.snd,L.fst,L.snd,V.fst,V.snd,visit,ite_eq_left w.visit] at b
    exact b

theorem representatives (simple : NonabelianSimple T) (c : Classes T A) (u : Restrictions T Y U)
    (k : Nat) : ∃ l, l ≤ k*k*(s*b) ∧
      ∃ R : Fin l → Int → Fin a → Fin m, Representatives T Y k R := by
  rcases casesOf (fun i => Y i ≠ T.one) with nz|no
  · exact ⟨_,Nat.le_refl _,covering simple c u k nz⟩
  refine ⟨0,Nat.zero_le _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  intro r read live
  obtain ⟨d,_,h,v,C,_,B,b,_,e⟩ := read
  obtain ⟨i,x,ne⟩ := live
  have eq : Y x = T.one := by
    by_cases y : Y x = T.one
    · exact y
    exact False.elim (no x y)
  rw [e,eq] at ne
  exact False.elim (ne (axis_hom (b i) v h).one)

end

section
open SWP.Offered (Projection Comparison ActsLinearly IsOffered)
open SWP.Pairing (Ambient Copy Elementary prime fixed_prime generated Fixed Volume Mat
  Full characterization)
open SWP.SimultaneousLinear (Alphabet)
variable {G : FinGroup n} {K : Fin n → Prop} {π : Fin n → Fin m} {R : Type} [Field R]
  {H : Ambient G R d e} {label : R → Fin q} {δ γ : Fin n → Fin n} {x y : Fin n}

/-! ## One bit determines the field and graph actions on the prime-field copy -/

def normal : Fin 2 := ⟨0,by decide⟩
def dual : Fin 2 := ⟨1,by decide⟩

def Mode (H : Ambient G R d e) (δ : Fin n → Fin n) (b : Fin 2) :=
  ∀ i j s x, i ≠ j → Pairing.Prime s → Elementary H i j s x →
    if b = normal then Elementary H i j s (δ x) else Elementary H j i (-s) (δ x)

theorem mode {φ : R → R} (law : Fixed φ 1) (act : Offered.SameOnBlocks H φ δ) :
    ∃ b, Mode H δ b := by
  rcases act with h|h
  · refine ⟨normal,?_⟩
    intro i j s x ne mem e
    have q := h _ _ _ _ ne e
    rw [(fixed_prime law s mem).fix] at q
    rw [ite_eq_left rfl]
    exact q
  refine ⟨dual,?_⟩
  intro i j s x ne mem e
  have q := h _ _ _ _ ne e
  rw [(fixed_prime law s mem).fix] at q
  rw [ite_eq_right (by decide : dual ≠ normal)]
  exact q

theorem Mode.unique {b : Fin 2} (p : Mode H δ b) (q : Mode H γ b)
    (h : KernelTests.Hom G G δ) (k : KernelTests.Hom G G γ) (hx : Copy H Pairing.Prime x) : δ x = γ x := by
  apply hx.apply (prime R) (P:=fun x => δ x = γ x) (h.one.trans k.one.symm)
  intro i j s y ne mem e z hz
  have a := p _ _ _ _ ne mem e
  have c := q _ _ _ _ ne mem e
  have eq : δ y = γ y := by
    by_cases t : b = normal
    · rw [ite_eq_left t] at a c
      exact Offered.same_element a c
    rw [ite_eq_right t] at a c
    exact Offered.same_element a c
  rw [h,k,hz,eq]

theorem Mode.keep {b : Fin 2} (p : Mode H δ b)
    (h : KernelTests.Hom G G δ) (hx : Copy H Pairing.Prime x) : Copy H Pairing.Prime (δ x) := by
  apply hx _ (Offered.preimage h (Pairing.subgroup H Pairing.Prime))
  intro i j s y ne mem e
  have a := p _ _ _ _ ne mem e
  by_cases t : b = normal
  · rw [ite_eq_left t] at a
    exact generated H Pairing.Prime _ _ _ _ ne mem a
  rw [ite_eq_right t] at a
  exact generated H Pairing.Prime _ _ _ _ (Ne.symm ne) ((prime R).neg mem) a

/-! ## The 256r entries of a conjugator and one bit name an automorphism restriction -/

def width (q d e : Nat) := 2*q^((d+d+e)*(d+d)+(d+d)*(d+d+e))

def tag (H : Ambient G R d e) (label : R → Fin q) (b : Fin 2) (g : Fin n) :
    Fin (width q d e) :=
  Extract.pack b (Offered.join (Offered.nameCols label (H.act g))
    (Offered.nameRows label (H.act (G.inv g))))

def Describes (H : Ambient G R d e) (π : Fin n → Fin m)
    (label : R → Fin q) (f : Fin m → Fin m) (i : Fin (width q d e)) :=
  ∃ b g δ, tag H label b g = i ∧ Mode H δ b ∧ KernelTests.Hom G G δ ∧
    ∀ x, Copy H Pairing.Prime x → f (π x) = π (conjugate G g (δ x))

theorem describes (p : Projection H K T π) (cmp : Comparison H K T π)
    (all : Pairing.Available H Pairing.Prime) (perf : Pairing.Perfect G (Copy H Pairing.Prime)) (sub : ∀ x, Copy H Pairing.Prime x → K x)
    (a : Auto T f) : ∃ i, Describes H π label f i := by
  obtain ⟨φ,δ,g,law,hom,act,y⟩ := cmp.natural p a
  obtain ⟨b,hb⟩ := mode law act
  refine ⟨_,b,g,δ,rfl,hb,hom,?_⟩
  have into (x) (hx : Copy H Pairing.Prime x) :
      ∃ u v, Offered.Central G u ∧ K v ∧ conjugate G g (δ x) = G.mul u v := by
    obtain ⟨u,v,c,k,e,_⟩ := y x (sub _ hx)
    exact ⟨u,v,c,k,e⟩
  intro x hx
  obtain ⟨u,v,c,k,eq,e⟩ := y x (sub _ hx)
  have every (x) (h : Copy H Pairing.Prime x) :
      ∃ u v, Offered.Central G u ∧ K v ∧ conjugate G g x = G.mul u v := by
    obtain ⟨w,hw,rfl⟩ := Offered.onto_copy law hom act all h
    exact into w hw
  have z := Offered.perfect_into p.group perf every _ (hb.keep hom hx)
  exact e.symm.trans (p.agree z k eq c).symm

theorem Describes.unique {i : Fin (width q d e)} (a : Alphabet R q label)
    (lin : ActsLinearly H) (p : Describes H π label f i) (s : Describes H π label g i)
    (hx : Copy H Pairing.Prime x) : f (π x) = g (π x) := by
  obtain ⟨b,u,δ,rfl,h,k,e⟩ := p
  obtain ⟨c,v,γ,l,t,j,z⟩ := s
  obtain ⟨rfl,eq⟩ := Extract.unpack l
  obtain ⟨cl,r⟩ := Offered.split_join eq
  rw [e _ hx,z _ hx,t.unique h j k hx,
    Offered.conjugate_same lin (h.keep k hx) (Offered.read_cols a cl) (Offered.read_rows a r)]

end

/-! ## Finite selection for restrictions without quotienting functions -/

theorem finite_list {X : Type} (xs : List X) :
    ∃ b, ∃ f : Fin b → X, ∀ x, x ∈ xs → ∃ i, f i = x := by
  induction xs with
  | nil => exact ⟨0,Fin.elim0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨b,f,h⟩ := ih
    let g : Fin (b+1) → X := fun i => if lt : i.val < b then f ⟨i.val,lt⟩ else x
    refine ⟨b+1,g,?_⟩
    intro y mem
    cases mem with
    | head => exact ⟨⟨b,Nat.lt_succ_self _⟩,dite_eq_right (Nat.lt_irrefl b)⟩
    | tail _ e =>
      obtain ⟨i,rfl⟩ := h y e
      exact ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,dite_eq_left i.isLt⟩

theorem auto_cases (T : FinGroup m) (f : Fin m → Fin m) : Auto T f ∨ ¬ Auto T f := by
  let _ : DecidablePred (fun y => ∃ x, f x = y) := fun y => existsDec (fun x => f x = y)
  by_cases mul : ∀ x y, f (T.mul x y) = T.mul (f x) (f y)
  · by_cases inj : ∀ x y, f x = f y → x = y
    · by_cases onto : ∀ y, ∃ x, f x = y
      · exact Or.inl ⟨mul,inj,onto⟩
      exact Or.inr (fun a => onto a.onto)
    exact Or.inr (fun a => inj a.inj)
  exact Or.inr (fun a => mul a.mul)

theorem congr_auto (a : Auto T f) (eq : ∀ x, g x = f x) : Auto T g := by
  refine ⟨fun x y => ?_,fun x y e => a.inj _ _ ((eq x).symm.trans (e.trans (eq y))),?_⟩
  · rw [eq,eq,eq,a.mul]
  intro y
  obtain ⟨x,rfl⟩ := a.onto y
  exact ⟨x,eq x⟩

theorem catalog (T : FinGroup m) :
    ∃ l, ∃ A : Fin l → Fin m → Fin m, (∀ i, Auto T (A i)) ∧
      ∀ f, Auto T f → ∃ i, ∀ x, f x = A i x := by
  obtain ⟨l,V,h⟩ := finite_list (Catalog.vectors (Catalog.points m) m)
  have choice (i) : ∃ g, Auto T g ∧ (Auto T (V i) → ∀ x, V i x = g x) := by
    rcases auto_cases T (V i) with a|no
    · exact ⟨_,a,fun _ _ => rfl⟩
    exact ⟨_,id_auto T,fun a => False.elim (no a)⟩
  obtain ⟨A,e⟩ := CosetWords.finite_selection
    (fun i g => Auto T g ∧ (Auto T (V i) → ∀ x, V i x = g x)) choice
  refine ⟨l,A,fun i => (e i).1,?_⟩
  intro f a
  obtain ⟨g,mem,eq⟩ := Catalog.vector (fun i => Catalog.point i) f
  obtain ⟨i,rfl⟩ := h _ mem
  exact ⟨i,fun x => (eq x).symm.trans ((e i).2 (congr_auto a eq) x)⟩

section

/-! ## Turning a bound on names into a simultaneous list of automorphisms -/

theorem choose_names (T : FinGroup m) (Y : Fin a → Fin m)
    (P : (Fin m → Fin m) → Fin b → Prop)
    (all : ∀ f, Auto T f → ∃ i, P f i)
    (eq : ∀ f g i, P f i → P g i → ∀ x, f (Y x) = g (Y x)) :
    ∃ U : Fin b → Fin m → Fin m, Restrictions T Y U := by
  obtain ⟨l,V,auto,c⟩ := catalog T
  obtain ⟨w,h⟩ := CosetWords.finite_selection (fun i j => P (V i) j) (fun i => all _ (auto i))
  let Q := fun j f => Auto T f ∧ ∀ i, w i = j → ∀ x, V i (Y x) = f (Y x)
  have choose (j) : ∃ f, Q j f := by
    rcases casesOf (fun i => w i = j) with ⟨k,rfl⟩|none
    · exact ⟨V k,auto k,fun i e => eq _ _ _ (e ▸ h i) (h k)⟩
    exact ⟨_,id_auto T,fun i e => False.elim (none i e)⟩
  obtain ⟨U,u⟩ := CosetWords.finite_selection Q choose
  refine ⟨U,fun i => (u i).1,?_⟩
  intro f a
  obtain ⟨i,v⟩ := c _ a
  exact ⟨w i,fun x => (v _).trans ((u _).2 i rfl x)⟩

open SWP.Offered (Projection Comparison ActsLinearly IsOffered)
open SWP.Pairing (Ambient Copy Elementary prime fixed_prime generated Fixed Volume Mat
  Full characterization)
open SWP.SimultaneousLinear (Alphabet)
variable {G : FinGroup n} {K : Fin n → Prop} {π : Fin n → Fin m} {R : Type} [Field R]
  {H : Ambient G R d e} {label : R → Fin q} {δ γ : Fin n → Fin n} {x y : Fin n}

/-- Y need only be contained in one offered copy, and may have repetitions. -/
theorem restrictions (p : Projection H K T π) (cmp : Comparison H K T π)
    (all : Pairing.Available H Pairing.Prime) (perf : Pairing.Perfect G (Copy H Pairing.Prime))
    (sub : ∀ x, Copy H Pairing.Prime x → K x)
    (a : Alphabet R q label) (lin : ActsLinearly H) (base : Auto T θ)
    (inputs : ∀ i, ∃ x, Copy H Pairing.Prime x ∧ θ (π x) = Y i) :
    ∃ U : Fin (width q d e) → Fin m → Fin m, Restrictions T Y U := by
  refine choose_names T Y (fun f => Describes H π label (fun x => f (θ x)))
    (fun f hf => describes p cmp all perf sub (comp hf base)) ?_
  intro f g i hf hg z
  obtain ⟨x,hx,e⟩ := inputs z
  rw [← e]
  have y := Describes.unique a lin hf hg hx
  exact y

end

section
set_option exponentiation.threshold 500

/-! ## Explicit polynomial bound for the representative list -/

theorem width_exact (q e : Nat) : width q 64 e = 2*(q^(128+e))^256 := by
  change 2*q^((128+e)*128+128*(128+e)) = _
  rw [Nat.mul_comm 128 (128+e),← Nat.mul_add,← Nat.pow_mul]

theorem polynomial (large : 2 ≤ q) (classes : s ≤ 100*q^(128+e)) (k : Nat) :
    k*k*(s*width q 64 e) ≤ (k*q^(128+e))^261 := by
  rw [width_exact]
  cases k with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact Nat.zero_le _
  | succ k =>
    let X := (k+1)*q^(128+e)
    have big : 100 ≤ q^(128+e) := by
      have lower : 7 ≤ 128+e := Nat.le_trans (by decide) (Nat.le_add_right _ _)
      exact Nat.le_trans (by decide : 100 ≤ 2^7) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) lower) (Nat.pow_le_pow_left large _))
    have le : q^(128+e) ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hund := Nat.le_trans big le
    have two := Nat.le_trans (by decide : 2 ≤ 100) hund
    have kl : k+1 ≤ X := Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) big)
    have c : s ≤ X*X := Nat.le_trans classes (Nat.mul_le_mul hund le)
    have h := Nat.mul_le_mul (Nat.mul_le_mul kl kl)
      (Nat.mul_le_mul c (Nat.mul_le_mul two (Nat.pow_le_pow_left le 256)))
    apply Nat.le_trans h
    apply Nat.le_of_eq
    change X*X*(X*X*(X*X^256)) = X^261
    rw [Nat.mul_comm X (X^256),← Nat.pow_succ,← Nat.pow_two,← Nat.pow_add,
        ← Nat.pow_add]

end

section
open SWP.Offered (Projection Comparison ActsLinearly IsOffered)
open SWP.Pairing (Ambient Copy Elementary prime fixed_prime generated Fixed Volume Mat
  Full characterization)
open SWP.SimultaneousLinear (Alphabet)
variable {G : FinGroup n} {K : Fin n → Prop} {π : Fin n → Fin m} {R : Type} [Field R]
  {H : Ambient G R d e} {label : R → Fin q} {δ γ : Fin n → Fin n} {x y : Fin n}
set_option exponentiation.threshold 500

/-! ## Simultaneous readings of a fixed offered copy -/

/-- 8.27 with the A.16 class count in its finite covering form. The
output automorphism is fixed for all input elements and integer times.
The representatives are genuine readings, including at negative times. -/
theorem simultaneous_readings {H : Ambient G R 64 e} [DecidableEq R]
    {Δ : Mat R 64 → R} {σ : R → R} {kind : Pairing.Kind}
    {form : Pairing.Vec R e → Pairing.Vec R e → R} {D : Fin m → Prop}
    (simple : NonabelianSimple T)
    (p : Projection H K T π) (full : Full H) (det : Volume Δ)
    (rest : Pairing.Compatible form) (law : kind = .unitary → Fixed σ 1)
    (chain : Pairing.SolubleOver G K (Pairing.Isometry H kind σ form))
    (cmp : Comparison H K T π) (alpha : Alphabet R q label) (lin : ActsLinearly H)
    (large : 2 ≤ q) (classes : ∃ s, s ≤ 100*q^(128+e) ∧
      ∃ A : Fin s → Fin m → Fin m, Classes T A)
    (offered : IsOffered H T π Δ D) (inside : ∀ i, D (Y i)) (k : Nat) :
    ∃ l, l ≤ (k*q^(128+e))^261 ∧ ∃ r : Fin l → Int → Fin a → Fin m,
      Representatives T Y k r := by
  obtain ⟨s,size,A,c⟩ := classes
  obtain ⟨θ,base,eq⟩ := offered
  have all := full.available Pairing.Prime
  obtain ⟨perf,sub⟩ := Pairing.embedded (by decide : 3 ≤ 64) (prime R).one all rest
    (Pairing.base_coefficients kind law) chain
  have inputs (i) : ∃ x, Copy H Pairing.Prime x ∧ θ (π x) = Y i := by
    obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := (eq _).mpr (inside i)
    exact ⟨_,(characterization (prime R) det all _).mp hx,e⟩
  obtain ⟨U,u⟩ := restrictions p cmp all perf sub alpha lin base inputs
  obtain ⟨l,le,w⟩ := representatives simple c u k
  exact ⟨l,Nat.le_trans le (polynomial large size k),w⟩

end

end SWP.Readings
