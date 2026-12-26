import SWP.S03GroupWords.SimpleGroups.SimplePowers
import SWP.S03GroupWords.Permutations.ActionKernels
import SWP.S04Periods.PowerOrders

/-! # Constructing a minimal normal subgroup inside a finite kernel

Search the finite table of Boolean membership predicates. Minimality
is by the number of elements, among the nonidentity normal subgroups
contained in the specified subgroup. No classical choice is needed.
-/

namespace SWP.Minimal

section
open SWP.PositiveWalk SWP.Counting SWP.Section
variable {n : Nat} {G : FinGroup n} {U M K N : Fin n → Prop}

def Live (G : FinGroup n) (K : Fin n → Prop) := ∃ x, K x ∧ x ≠ G.one

structure Atom (G : FinGroup n) (U M : Fin n → Prop) : Prop where
  normal : NormalIn G U M
  live : Live G M
  minimal : ∀ (N : Fin n → Prop) [DecidablePred N], NormalIn G U N →
    (∀ x, N x → M x) → Live G N → ∀ x, M x → N x

def Eligible (G : FinGroup n) (U K M : Fin n → Prop) :=
  NormalIn G U M ∧ (∀ x, M x → K x) ∧ Live G M

theorem eligible_cases (G : FinGroup n) (U K M : Fin n → Prop)
    [DecidablePred U] [DecidablePred K] [DecidablePred M] :
    Eligible G U K M ∨ ¬Eligible G U K M := by
  have test : FiniteSubgroup G M ∨ ¬FiniteSubgroup G M := by
    unfold FiniteSubgroup; exact Decidable.em _
  rcases test with group | group
  · by_cases sub : ∀ x, M x → U x
    · by_cases stable : ∀ g, U g → ∀ x, M x → M (conjugate G g x)
      · by_cases keep : ∀ x, M x → K x
        · rcases casesOf (fun x => M x ∧ x ≠ G.one) with some | none
          · exact .inl ⟨⟨group,sub,stable⟩,keep,some⟩
          · exact .inr (fun ⟨_,_,x,hx⟩ => none x hx)
        · exact .inr (fun e => keep e.2.1)
      · exact .inr (fun e => stable e.1.stable)
    · exact .inr (fun e => sub e.1.sub)
  · exact .inr (fun e => group e.1.group)

theorem choose_least {X : Type} (test : X → Prop) (weight : X → Nat)
    (dec : ∀ x, test x ∨ ¬ test x) (xs : List X) {x : X} (ok : test x) :
    ∃ y, test y ∧ weight y ≤ weight x ∧ ∀ z ∈ xs, test z → weight y ≤ weight z := by
  induction xs with
  | nil => exact ⟨x,ok,Nat.le_refl _,fun _ h => nomatch h⟩
  | cons a xs ih =>
    obtain ⟨y,hy,le,best⟩ := ih
    have step (h : test a → weight y ≤ weight a) :
        ∀ z ∈ a::xs, test z → weight y ≤ weight z := by
      intro z hz
      cases hz with
      | head => exact h
      | tail _ t => exact best _ t
    rcases dec a with good | bad
    · rcases Nat.le_total (weight y) (weight a) with lo | hi
      · exact ⟨_,hy,le,step (fun _ => lo)⟩
      · refine ⟨_,good,Nat.le_trans hi le,?_⟩
        intro z hz h
        cases hz with
        | head => exact Nat.le_refl _
        | tail _ t => exact Nat.le_trans hi (best _ t h)
    · exact ⟨_,hy,le,step (fun t => (bad t).elim)⟩

def mask (f : Fin n → Bool) (i : Fin n) := f i = true
instance maskDec (f : Fin n → Bool) : DecidablePred (mask f) :=
  fun i => inferInstanceAs (Decidable (f i = true))

theorem encode (N : Fin n → Prop) [DecidablePred N] :
    ∃ f ∈ Catalog.vectors [true,false] n, ∀ i, mask f i ↔ N i := by
  have all : ∀ b, b ∈ [true,false] := by
    intro b
    cases b with
    | false => exact .tail _ (.head _)
    | true => exact .head _
  obtain ⟨f,hf,e⟩ := Catalog.vector all (fun i => decide (N i))
  refine ⟨_,hf,?_⟩
  intro i
  rw [mask,e]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem Eligible.transfer (h : Eligible G U K N) (equiv : ∀ i, M i ↔ N i) :
    Eligible G U K M := by
  obtain ⟨⟨group,sub,stable⟩,keep,x,hx,nx⟩ := h
  refine ⟨⟨⟨(equiv _).mpr group.1,?_,?_⟩,fun i hi => sub i ((equiv _).mp hi),?_⟩,
    fun i hi => keep i ((equiv _).mp hi),x,(equiv _).mpr hx,nx⟩
  · exact fun _ _ ha hb => (equiv _).mpr (group.2.1 _ _ ((equiv _).mp ha) ((equiv _).mp hb))
  · exact fun _ ha => (equiv _).mpr (group.2.2 _ ((equiv _).mp ha))
  · exact fun g hg _ ha => (equiv _).mpr (stable g hg _ ((equiv _).mp ha))

theorem select [DecidablePred U] [DecidablePred K] (h : NormalIn G U K) (live : Live G K) :
    ∃ f : Fin n → Bool, Atom G U (mask f) ∧ ∀ x, mask f x → K x := by
  let good := fun f => Eligible G U K (mask f)
  let weight := fun f : Fin n → Bool => coreCard (mask f)
  obtain ⟨start,_,eq⟩ := encode K
  have ok : good start := Eligible.transfer ⟨h,fun _ t => t,live⟩ eq
  obtain ⟨f,⟨norm,sub,pos⟩,_,least⟩ := choose_least good weight
    (fun f => eligible_cases _ _ _ _) (Catalog.vectors [true,false] n) ok
  refine ⟨f,⟨norm,pos,?_⟩,sub⟩
  intro N inst hn inc some
  obtain ⟨g,hg,eg⟩ := encode N
  have le := least g hg (Eligible.transfer ⟨hn,fun x hx => sub _ (inc x hx),some⟩ eg)
  exact card_of_equal inc (Nat.le_antisymm (card_mono inc)
    (Nat.le_trans le (Nat.le_of_eq (card_congr eg))))

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section SWP.Affine
variable {n : Nat} {G : FinGroup n} {U M : Fin n → Prop} {x y : Fin n}

/-! ## Element orders and powers of conjugates -/

theorem power_return (G : FinGroup n) (x : Fin n) : ∃ k, 0 < k ∧ gp G x k = G.one := by
  obtain ⟨i,j,lt,_,eq⟩ := repetition n (fun i => (gp G x i).val) (fun _ _ => Fin.isLt _)
  obtain ⟨k,ek⟩ := SWP.gap (Nat.le_of_lt lt)
  refine ⟨k,?_,?_⟩
  · rcases Nat.eq_zero_or_pos k with e | pos
    · rw [e,Nat.add_zero] at ek; exact (Nat.ne_of_lt lt ek).elim
    · exact pos
  · apply cancel_left G (x:=gp G x i)
    rw [G.mul_one,← gp_add,ek]
    exact (Fin.ext eq).symm

theorem conjugate_gp (G : FinGroup n) (g x : Fin n) (k : Nat) :
    gp G (conjugate G g x) k = conjugate G g (gp G x k) := by
  induction k with
  | zero => exact (conjugate_identity _ _).symm
  | succ k ih => rw [gp,ih,← conjugate_product]; rfl

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Normal)
variable {n : Nat} {G : FinGroup n} {M R L : Fin n → Prop}

/-! ## Generation by conjugates and the center of a minimal normal subgroup -/

theorem Atom.full_normal (a : Atom G Whole M) : Normal G M :=
  SimpleQuotients.normal_of_closed _ _ a.normal.group (fun g => a.normal.stable g trivial)

theorem Atom.generate [DecidablePred M] [DecidablePred L] (a : Atom G Whole M)
    (sub : ∀ x, R x → M x) (live : Live G R)
    (l : FiniteSubgroup G L) (contains : ∀ g x, R x → L (conjugate G g x)) :
    ∀ x, M x → L x := by
  let K := fun x => M x ∧ ∀ g, L (conjugate G g x)
  have group := a.normal.group
  have norm : NormalIn G Whole K := by
    refine ⟨⟨⟨group.1,?_⟩,?_,?_⟩,fun _ _ => trivial,?_⟩
    · intro g; rw [conjugate_identity]; exact l.1
    · rintro x y ⟨hx,u⟩ ⟨hy,v⟩
      refine ⟨group.2.1 _ _ hx hy,?_⟩
      intro g; rw [conjugate_product]; exact l.2.1 _ _ (u g) (v g)
    · rintro x ⟨hx,u⟩
      refine ⟨group.2.2 _ hx,?_⟩
      intro g; rw [conjugate_inverse]; exact l.2.2 _ (u g)
    · rintro g _ x ⟨hx,u⟩
      refine ⟨a.normal.stable _ trivial _ hx,?_⟩
      intro b; rw [← conjugate_mul]; exact u _
  obtain ⟨x,hx,ne⟩ := live
  have all := a.minimal K norm (fun _ h => h.1)
    ⟨x,⟨sub x hx,fun g => contains g x hx⟩,ne⟩
  intro y hy
  have h := (all y hy).2 G.one
  rwa [conjugate_one] at h

def Commutes (G : FinGroup n) (M : Fin n → Prop) (x : Fin n) :=
  ∀ y, M y → conjugate G x y = y

instance commDec (G : FinGroup n) (M : Fin n → Prop) [DecidablePred M] :
    DecidablePred (Commutes G M) :=
  fun x => inferInstanceAs (Decidable (∀ y, M y → conjugate G x y = y))

theorem comm_group (G : FinGroup n) (M : Fin n → Prop) :
    FiniteSubgroup G (Commutes G M) := by
  refine ⟨fun y _ => conjugate_one _ _,?_,?_⟩
  · intro a b ha hb y hy
    rw [conjugate_mul,hb y hy,ha y hy]
  · intro a ha y hy
    have h : conjugate G (G.inv a) (conjugate G a y) = y := (conjAction G).undo a y
    rwa [ha _ hy] at h

theorem commutes_conj {x : Fin n} (norm : Normal G M)
    (h : Commutes G M x) (g : Fin n) : Commutes G M (conjugate G g x) := by
  intro y hy
  have hg := h _ ((norm.2 (G.inv g) y).mpr hy)
  have law : conjugate G (conjugate G g x) y =
      conjugate G g (conjugate G x (conjugate G (G.inv g) y)) := by
    change conjugate G (G.mul (G.mul g x) (G.inv g)) y = _
    rw [conjugate_mul,conjugate_mul]
  rw [law,hg,← conjugate_mul,G.mul_inv,conjugate_one]

theorem Atom.centerless [DecidablePred M] (a : Atom G Whole M)
    (nonab : ¬Abelian G M) {x} (hx : M x) (central : Commutes G M x) : x = G.one := by
  by_cases eq : x = G.one
  · exact eq
  let Z := fun z => M z ∧ Commutes G M z
  have norm : NormalIn G Whole Z := by
    have grp := a.normal.group
    have com := comm_group G M
    refine ⟨⟨⟨grp.1,com.1⟩,?_,?_⟩,fun _ _ => trivial,?_⟩
    · exact fun _ _ u v => ⟨grp.2.1 _ _ u.1 v.1,com.2.1 _ _ u.2 v.2⟩
    · exact fun _ u => ⟨grp.2.2 _ u.1,com.2.2 _ u.2⟩
    · exact fun g _ _ h => ⟨a.normal.stable g trivial _ h.1,commutes_conj a.full_normal h.2 g⟩
  have all := a.minimal Z norm (fun _ h => h.1) ⟨x,⟨hx,central⟩,eq⟩
  exact (nonab (fun b c hb hc => (commuting _ _ _).mp ((all _ hb).2 c hc))).elim

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm comm_alt comm_one)
variable {n : Nat} {G : FinGroup n} {M R L : Fin n → Prop} {x t y : Fin n}

/-! ## Conjugation inside a minimal normal factor

Two distinct conjugates commute. Consequently the action of the whole
minimal normal subgroup M on an individual minimal normal factor R is
inner: the elements acting by an inner automorphism form a subgroup
containing every conjugate of R.
-/

def Agrees (G : FinGroup n) (R : Fin n → Prop) (x t : Fin n) :=
  ∀ y, R y → conjugate G x y = conjugate G t y

def Inner (G : FinGroup n) (R : Fin n → Prop) (x : Fin n) :=
  ∃ t, R t ∧ Agrees G R x t

instance innerDec (G : FinGroup n) (R : Fin n → Prop) [DecidablePred R] :
    DecidablePred (Inner G R) :=
  fun x => existsDec (fun t => R t ∧ ∀ y, R y → conjugate G x y = conjugate G t y)

theorem Agrees.mul {b u} (r : FiniteSubgroup G R) (a : Agrees G R x t)
    (c : Agrees G R b u) (hu : R u) : Agrees G R (G.mul x b) (G.mul t u) := by
  intro y hy
  rw [conjugate_mul,conjugate_mul,c y hy,a _ ((normal_self r).stable u hu y hy)]

theorem Agrees.inv (r : FiniteSubgroup G R) (a : Agrees G R x t)
    (ht : R t) : Agrees G R (G.inv x) (G.inv t) := by
  intro y hy
  have e := a _ ((normal_self r).stable _ (r.2.2 t ht) _ hy)
  rw [← conjugate_mul G t,G.mul_inv,conjugate_one] at e
  have cancel := congrArg (conjugate G (G.inv x)) e
  rw [← conjugate_mul,G.inv_mul,conjugate_one] at cancel
  exact cancel.symm

theorem inner_group (r : FiniteSubgroup G R) : FiniteSubgroup G (Inner G R) := by
  refine ⟨⟨_,r.1,fun _ _ => rfl⟩,?_,?_⟩
  · rintro x y ⟨a,ha,e⟩ ⟨b,hb,f⟩
    exact ⟨_,r.2.1 _ _ ha hb,e.mul r f hb⟩
  · rintro x ⟨a,ha,e⟩
    exact ⟨_,r.2.2 _ ha,e.inv r ha⟩

theorem common_comm (l : NormalIn G M L) (r : NormalIn G M R)
    (hx : L x) (hy : R y) : L (comm G x y) ∧ R (comm G x y) := by
  constructor
  · rw [comm_alt]
    exact l.group.2.1 _ _ hx (l.stable y (r.sub _ hy) _ (l.group.2.2 _ hx))
  · exact r.group.2.1 _ _ (r.stable x (l.sub _ hx) _ hy) (r.group.2.2 _ hy)

theorem conjugate_inner [DecidablePred R] (a : Atom G Whole M) (b : Atom G M R)
    (g : Fin n) (hx : R x) : Inner G R (conjugate G g x) := by
  let L := Outer.Transport G (G.inv g) R
  have l := Outer.transport_normal a.full_normal b.normal (G.inv g)
  have mem : L (conjugate G g x) := by
    unfold L Outer.Transport
    rw [← conjugate_mul,G.inv_mul,conjugate_one]; exact hx
  by_cases inside : R (conjugate G g x)
  · exact ⟨_,inside,fun _ _ => rfl⟩
  refine ⟨_,b.normal.group.1,?_⟩
  intro y hy
  rw [conjugate_one]
  apply (commuting _ _ _).mpr
  apply (comm_one _ _ _).mp
  by_cases eq : comm G (conjugate G g x) y = G.one
  · exact eq
  have both := common_comm l b.normal mem hy
  have sub : ∀ t, R t → L t := by
    have all := b.minimal (fun t => L t ∧ R t) (l.meet b.normal)
      (fun _ e => e.2) ⟨_,both,eq⟩
    exact fun t h => (all t h).1
  have sz : coreCard R = coreCard L := (Outer.transport_size G R (G.inv g)).symm
  exact (inside (card_of_equal sub sz _ mem)).elim

theorem all_inner [DecidablePred M] [DecidablePred R] (a : Atom G Whole M)
    (b : Atom G M R) : ∀ x, M x → Inner G R x :=
  a.generate b.normal.sub b.live (inner_group b.normal.group)
    (fun g _ hx => conjugate_inner a b g hx)

end

section
open SWP.PositiveWalk SWP.Powers
open SWP.CosetWords (UnitSub Covers)
variable {m a : Nat} {T : FinGroup m} {N : Fin m → Prop} {t : Fin m}

/-! ## A decidable normal closure inside an arbitrary normal subgroup

The shared simplicity predicate quantifies over all predicates.
Restrict a nontrivial normal subgroup to the normal closure of a single
witness. Its membership is decidable by the short simple-path spelling.
-/

theorem span_test (T : FinGroup m) (S : Fin a → Fin m) (y : Fin m) :
    Span T S y ↔ Covers T (fun z => z = y) (UnitSub T) S (m-1) := by
  constructor
  · rintro ⟨w,rfl⟩ z rfl
    have cos : CosetWords.RightCosets T (fun x => x = T.one) (fun x => x) :=
      fun x y => (SimpleQuotients.ratio_one T x y).symm
    obtain ⟨v,e,_,le⟩ := CosetWords.simple_path T S cos w
    exact ⟨v,le,(CosetWords.same_unit T _ _).mpr e.symm⟩
  · intro hit
    obtain ⟨v,_,e⟩ := hit _ rfl
    exact ⟨v,((CosetWords.same_unit T _ _).mp e).symm⟩

instance spanDec (T : FinGroup m) (S : Fin a → Fin m) : DecidablePred (Span T S) :=
  fun y => match CosetWords.coversDecision T (fun z => z = y) (UnitSub T) S (m-1) with
  | .isTrue h => .isTrue ((span_test T S y).mpr h)
  | .isFalse h => .isFalse (fun e => h ((span_test T S y).mp e))

def closure (T : FinGroup m) (t : Fin m) := Span T (fun u => conjugate T u t)

instance closureDec (T : FinGroup m) (t : Fin m) : DecidablePred (closure T t) :=
  spanDec _ _

theorem closure_self (T : FinGroup m) (t : Fin m) : closure T t t := by
  have h := in_span T (fun u => conjugate T u t) T.one
  rw [conjugate_one] at h
  exact h

theorem closure_sub (norm : SimpleQuotients.Normal T N) (ht : N t) : ∀ x, closure T t x → N x := by
  rintro _ ⟨w,rfl⟩
  exact word_in norm.1 (S:=fun u => conjugate T u t) (fun u => (norm.2 u t).mpr ht) w

theorem closure_normal (T : FinGroup m) (t : Fin m) : SimpleQuotients.Normal T (closure T t) := by
  let F := fun x => conjugate T x t
  apply SimpleQuotients.normal_of_closed _ _ (span_subgroup T F)
  rintro g y ⟨w,rfl⟩
  rw [CosetWords.map_eval T T (conjugate T g) (conjugate_product T g) F
    (fun i => F (T.mul g i)) (fun i => (conjugate_mul T g i t).symm)]
  exact word_in (span_subgroup T F) (fun i => in_span T F (T.mul g i)) w

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (NonabelianSimple Image Normal)
variable {n h : Nat} {G : FinGroup n} {T : FinGroup h} {M R : Fin n → Prop} [DecidablePred M]
  [DecidablePred R] {f : Fin h → Fin n} {d : Fin n → Fin h} {x y : Fin n}

/-! ## Simple factors of a nonabelian minimal normal subgroup -/

theorem factor_centerless (a : Atom G Whole M) (b : Atom G M R) (nonab : ¬Abelian G M)
    (hx : R x) (com : Commutes G R x) : x = G.one := by
  apply a.centerless nonab (b.normal.sub _ hx)
  intro y hy
  obtain ⟨t,ht,e⟩ := all_inner a b y hy
  apply (commuting G x y).mpr
  symm
  apply (commuting G y x).mp
  rw [e _ hx]
  exact (commuting _ _ _).mpr ((commuting G x t).mp (com _ ht)).symm

theorem agrees_unique (a : Atom G Whole M) (b : Atom G M R) (nonab : ¬Abelian G M)
    (hx : R x) (hy : R y) (e : Agrees G R x y) : x = y := by
  have r := b.normal.group
  have eq : G.mul (G.inv x) y = G.one := by
    apply factor_centerless a b nonab (r.2.1 _ _ (r.2.2 _ hx) hy)
    intro t ht
    rw [conjugate_mul,← e t ht,← conjugate_mul,G.inv_mul,conjugate_one]
  exact cancel_left G (x:=G.inv x) ((G.inv_mul x).trans eq.symm)

theorem image_normal (a : Atom G Whole M) (b : Atom G M R)
    (num : Numbering R f d) (hom : KernelTests.Hom T G f)
    {N : Fin h → Prop} (norm : Normal T N) : NormalIn G M (Image f N) := by
  refine ⟨⟨⟨_,norm.1.1,hom.one⟩,?_,?_⟩,?_,?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,norm.1.2.1 _ _ hx hy,hom x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,norm.1.2.2 _ hx,hom.inv x⟩
  · rintro _ ⟨x,_,rfl⟩
    exact b.normal.sub _ (num.valid x)
  · rintro g hg _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,eq⟩ := all_inner a b g hg
    refine ⟨_,(norm.2 (d t) x).mpr hx,?_⟩
    rw [hom.conj,num.decode _ ht,eq _ (num.valid x)]

theorem factor_simple (a : Atom G Whole M) (b : Atom G M R) (nonab : ¬Abelian G M)
    (num : Numbering R f d) (hom : KernelTests.Hom T G f) : NonabelianSimple T := by
  constructor
  · obtain ⟨x,hx,nx⟩ := b.live
    rcases casesOf (fun y => R y ∧ G.mul x y ≠ G.mul y x) with ⟨y,hy,ne⟩ | all
    · refine ⟨d x,d y,?_⟩
      intro e
      have eq := congrArg f e
      rw [hom,hom,num.decode _ hx,num.decode _ hy] at eq
      exact ne eq
    · apply False.elim
      apply nx
      apply factor_centerless a b nonab hx
      intro y hy
      exact (commuting _ _ _).mpr ((Decidable.em _).elim id (fun ne => (all y ⟨hy,ne⟩).elim))
  · rintro N norm ⟨x,hx,ne⟩ y
    have live : Live G (Image f (closure T x)) :=
      ⟨_,⟨x,closure_self T x,rfl⟩,fun e => ne (num.inj _ _ (e.trans hom.one.symm))⟩
    have sub : ∀ z, Image f (closure T x) z → R z := by
      rintro _ ⟨t,_,rfl⟩; exact num.valid t
    obtain ⟨t,ht,e⟩ := b.minimal _ (image_normal a b num hom (closure_normal T x))
      sub live _ (num.valid y)
    exact (num.inj _ _ e) ▸ closure_sub norm hx t ht

end

end SWP.Minimal
