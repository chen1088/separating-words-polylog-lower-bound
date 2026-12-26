import SWP.S03GroupWords.SimpleGroups.Mixed
import SWP.S06FactorActions.Schedules.OrbitBudget

/-! # Domains and kernels of simple and auxiliary tests -/

namespace SWP.OrbitTests
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Model Step term Derived Simple)
open SWP.OrbitBudget (entry take_next)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Image Epi comm)
variable {n m b s r i j : Nat} {G : FinGroup n} {F : FinGroup m} {T : FinGroup r}
  {H K L : Fin n → Prop} {x y g h : Fin n} {f : Fin n → Fin m} {steps : List Step} {l : List Model}

def Domain (F : FinGroup m) (f : Fin n → Fin m) (steps : List Step) (i : Nat) (x) :=
  term F steps i (f x)

/-- Keep the domain check explicit, even though membership in the
derived subgroup already implies it. -/
def Auxiliary (F : FinGroup m) (f : Fin n → Fin m) (steps : List Step) (i : Nat) (x) :=
  Domain F f steps i x ∧ Derived F (term F steps i) (f x)

theorem inverse_image {R : Fin m → Prop} (ep : Epi G F f) (norm : NormalIn F Whole R) :
    NormalIn G Whole (fun x => R (f x)) := by
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => trivial,?_⟩
  · change R (f G.one)
    rw [ep.one]; exact norm.group.1
  · intro x y hx hy
    rw [ep.map_mul]; exact norm.group.2.1 _ _ hx hy
  · intro x hx
    rw [ep.inv]; exact norm.group.2.2 _ hx
  intro g _ x hx
  rw [ep.conj]; exact norm.stable _ trivial _ hx

theorem test_normal (ep : Epi G F f) (steps : List Step) (i : Nat) :
    NormalIn G Whole Whole ∧ NormalIn G Whole (fun x => f x = F.one) ∧
    NormalIn G Whole (Domain F f steps i) ∧ NormalIn G Whole (Auxiliary F f steps i) ∧
    ∀ x, Auxiliary F f steps i x → Domain F f steps i x := by
  have a := Schedule.term_normal F steps i
  have c : NormalIn F Whole (Derived F (term F steps i)) :=
    Schedule.run_normal (whole_subgroup F) a [.derived]
  have ker : NormalIn G Whole (fun x => f x = F.one) :=
    ⟨ep.ker.1,fun _ _ => trivial,fun g _ x => (ep.ker.2 g x).mpr⟩
  have dom := inverse_image ep a
  exact ⟨normal_self (whole_subgroup G),ker,dom,dom.meet (inverse_image ep c),fun _ h => h.1⟩

theorem step_eq {a : Step} (G : FinGroup n) (h : entry steps i = some a) :
    term G steps (i+1) = Schedule.next G (term G steps i) a := by
  unfold term
  rw [take_next h,Schedule.append]
  rfl

theorem auxiliary_iff (ep : Epi G F f) (h : entry steps i = some .derived) (x) :
    Auxiliary F f steps i x ↔ Image f (term G steps (i+1)) (f x) := by
  refine Iff.trans ?_ (Schedule.quotient ep steps (i+1) _).symm
  rw [step_eq F h]
  exact ⟨And.right,fun p => ⟨Schedule.derived_sub (Schedule.term_normal _ _ _).group _ p,p⟩⟩

/-! ## Passing the simple coordinate tests -/

/-- All coordinates in every eligible orbit act trivially on the
tuple. In particular this condition makes sense even outside H. -/
def Pass (G : FinGroup n) (H : Fin n → Prop) (l : List Model) (x) :=
  ∀ D ∈ l, ∀ p, Onto G H D.group p → ∀ y, H y → p (conjugate G x y) = p y

theorem pass_inside (sub : FiniteSubgroup G H) (hx : H x) (test : Pass G H l x) :
    Simple G H l x := by
  refine ⟨hx,?_⟩
  intro D mem p ep
  have hom : Hom G H D.group p := ep.mul
  apply Mixed.center D.simple
  intro z
  obtain ⟨y,hy,rfl⟩ := ep.surj z
  exact (hom.conj sub hx hy).symm.trans (test D mem p ep y hy)

theorem pass_normal (norm : NormalIn G Whole H) (l : List Model) :
    NormalIn G Whole (Pass G H l) := by
  have id : Pass G H l G.one := by
    intro D _ p _ y _
    rw [conjugate_one]
  have mul (x z) (hx : Pass G H l x) (hz : Pass G H l z) : Pass G H l (G.mul x z) := by
    intro D hD p ep y hy
    rw [conjugate_mul,hx D hD p ep _ (norm.stable _ trivial _ hy),hz D hD p ep _ hy]
  refine ⟨Restriction.monoid id mul,fun _ _ => trivial,?_⟩
  intro g _ x hx D mem p ep y hy
  have a := (Schedule.conjugation (whole_subgroup _) norm (x:=g) trivial).pull ep
  have e := hx D mem _ a _ (norm.stable (G.inv g) trivial _ hy)
  change p (conjugate G g (conjugate G x (conjugate G (G.inv g) y))) =
    p (conjugate G g (conjugate G (G.inv g) y)) at e
  rw [← conjugate_mul G g x,← conjugate_mul,← conjugate_mul,G.mul_inv,conjugate_one] at e
  exact e

theorem pass_pull (ep : Epi G F f)
    (valid : ∀ D ∈ l, ∀ p, Onto F (term F steps i) D.group p →
      ∀ y, term G steps i y → p (f (conjugate G x y)) = p (f y)) :
    Pass F (term F steps i) l (f x) := by
  intro D mem p q z hz
  obtain ⟨y,hy,rfl⟩ := (Schedule.quotient ep _ i z).mpr hz
  rw [← ep.conj]
  exact valid _ mem _ q y hy

theorem pass_push (ep : Epi G F f)
    (valid : Pass F (term F steps i) l (f x)) (D) (mem : D ∈ l)
    (p) (q : Onto F (term F steps i) D.group p) (y) (hy : term G steps i y) :
    p (f (conjugate G x y)) = p (f y) := by
  rw [ep.conj]
  exact valid D mem p q _ ((Schedule.quotient ep _ _ _).mp ⟨y,hy,rfl⟩)

/-! ## Earlier tests and descent to a scheduled image -/

def Strict (F : FinGroup m) (steps : List Step) (j : Nat) (z) :=
  ∀ i, i < j → ∀ l, entry steps i = some (.simple l) → Pass F (term F steps i) l z

theorem strict_normal (F : FinGroup m) (steps j) :
    NormalIn F Whole (Strict F steps j) := by
  have a (i l) := pass_normal (Schedule.term_normal F steps i) l
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => trivial,?_⟩
  · exact fun i _ l _ => (a i l).group.1
  · intro x y hx hy i le l e
    exact (a i l).group.2.1 x y (hx i le l e) (hy i le l e)
  · intro x hx i le l e
    exact (a i l).group.2.2 x (hx i le l e)
  intro g _ x hx i le l e
  exact (a i l).stable g trivial x (hx i le l e)

def Before (G : FinGroup n) (F : FinGroup m) (f : Fin n → Fin m)
    (steps : List Step) (j : Nat) (x) :=
  (∀ i, i < j → entry steps i = some .derived → Auxiliary F f steps i x) ∧
  (∀ i, i < j → ∀ l, entry steps i = some (.simple l) →
    ∀ D ∈ l, ∀ p, Onto F (term F steps i) D.group p →
      ∀ y, term G steps i y → p (f (conjugate G x y)) = p (f y))

theorem Before.strict (ep : Epi G F f) (a : Before G F f steps j x) :
    Strict F steps j (f x) :=
  fun i lt l e => pass_pull ep (a.2 i lt l e)

theorem exists_entry (lt : i < steps.length) : ∃ a, entry steps i = some a := by
  induction steps generalizing i with
  | nil => exact (Nat.not_lt_zero _ lt).elim
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem descent (ep : Epi G F f) (bound : j ≤ steps.length)
    (a : Before G F f steps j x) : Domain F f steps j x := by
  induction j with
  | zero => exact trivial
  | succ j ih =>
    have lt := Nat.lt_succ_self j
    have prev := ih (Nat.le_of_succ_le bound)
      ⟨fun i hi => a.1 i (Nat.lt_trans hi lt),fun i hi => a.2 i (Nat.lt_trans hi lt)⟩
    obtain ⟨s,e⟩ := exists_entry bound
    unfold Domain
    rw [step_eq F e]
    cases s with
    | derived => exact (a.1 j lt e).2
    | simple l =>
      exact pass_inside (Schedule.term_normal F steps j).group prev (a.strict ep j lt l e)

theorem reached (ep : Epi G F f) (bound : j ≤ steps.length)
    (a : Before G F f steps j x) : Image f (term G steps j) (f x) :=
  (Schedule.quotient ep _ _ _).mpr (descent ep bound a)

section
open SWP.Pairing (SolubleOver)

/-! ## Intersecting the point kernel with the schedule -/

theorem refine_series (up : SolubleOver G K H) (low : SolubleOver G L K) :
    SolubleOver G L H := by
  induction up with
  | bottom => exact low
  | next sub incl ab _ ih => exact .next sub incl ab ih

theorem bracket (h : FiniteSubgroup G H) (hx : H x) (hy : H y) : H (comm G x y) :=
  h.2.1 _ _ ((normal_self h).stable _ hx _ hy) (h.2.2 _ hy)

def Cut (G : FinGroup n) (steps : List Step) (j i : Nat) (x) :=
  Strict G steps j x ∧ term G steps i x

theorem cut_group (G : FinGroup n) (steps j i) : FiniteSubgroup G (Cut G steps j i) :=
  Subnormal.intersection (strict_normal _ _ _).group (Schedule.term_normal _ _ _).group

theorem cut_step (bound : j ≤ steps.length) (lt : i < j) :
    SolubleOver G (Cut G steps j (i+1)) (Cut G steps j i) := by
  refine .next (cut_group _ _ _ _) (fun _ hx =>
    ⟨hx.1,OrbitBudget.earlier steps (Nat.le_succ _) hx.2⟩) ?_ .bottom
  intro x y hx hy
  have a := bracket (cut_group G steps j i) hx hy
  refine ⟨a.1,?_⟩
  obtain ⟨s,e⟩ := exists_entry (Nat.lt_of_lt_of_le lt bound)
  rw [step_eq G e]
  cases s with
  | derived => exact Schedule.derived_mem hx.2 hy.2
  | simple l =>
    exact pass_inside (Schedule.term_normal G steps i).group a.2 (a.1 i lt l e)

theorem cuts (bound : j ≤ steps.length) (le : i ≤ j) :
    SolubleOver G (Cut G steps j i) (Strict G steps j) := by
  induction i with
  | zero =>
    exact .next (cut_group G steps j 0) (fun _ h => h.1)
      (fun _ _ hx hy => ⟨bracket (strict_normal _ _ _).group hx hy,trivial⟩) .bottom
  | succ i ih => exact refine_series (ih (Nat.le_of_succ_le le)) (cut_step bound le)

def Soluble (G : FinGroup n) (D : Fin n → Prop) :=
  SolubleOver G (fun x => x = G.one) D

theorem strict_soluble (bound : j ≤ steps.length)
    (last : ∀ x, term G steps j x → x = G.one) : Soluble G (Strict G steps j) := by
  have h := cut_group G steps j j
  have one : FiniteSubgroup G (fun x => x = G.one) := by
    apply Restriction.monoid (U:=fun x => x = G.one) rfl
    rintro _ _ rfl rfl
    exact G.one_mul _
  refine refine_series (cuts bound (Nat.le_refl _)) (.next one ?_ ?_ .bottom)
  · rintro _ rfl
    exact h.1
  exact fun _ _ hx hy => last _ (bracket h hx hy).2

end

/-! ## Lemmas 6.10, 6.12 and 6.13, test kernels, the radical and descent -/

/-- Membership in a soluble normal subgroup, hence in the soluble
radical. No choice of a maximal subgroup is needed. -/
def Radical (F : FinGroup m) (z) :=
  ∃ D, NormalIn F Whole D ∧ Soluble F D ∧ D z

def Pullbacks (G : FinGroup n) (F : FinGroup m) (f : Fin n → Fin m)
    (steps : List Step) (j : Nat) (x) :=
  ∀ i, i < j → ∀ l, entry steps i = some (.simple l) →
    ∀ D ∈ l, ∀ p, Onto F (term F steps i) D.group p →
      ∀ y, term G steps i y → p (f (conjugate G x y)) = p (f y)

theorem pullbacks_iff (ep : Epi G F f) :
    Pullbacks G F f steps j x ↔ Strict F steps j (f x) :=
  ⟨fun a i lt l e => pass_pull ep (a i lt l e),
    fun a i lt l e => pass_push ep (a i lt l e)⟩

theorem radical (ep : Epi G F f) (bound : j ≤ steps.length)
    (last : ∀ y, term F steps j y → y = F.one)
    (pass : Pullbacks G F f steps j x) : Radical F (f x) :=
  ⟨_,strict_normal _ _ _,strict_soluble bound last,(pullbacks_iff ep).mp pass⟩

/-- In wreath coordinates, fixing every coordinate of every tuple
is equivalent to passing the entire orbit action test. -/
theorem action_kernel {π : Fin b → Fin n → Fin r} {V : Support.Action G b} {σ}
    (p : OrbitAction.Coordinates G H T π) (w : OrbitAction.Wreath G T V σ)
    (law : OrbitAction.Realizes G H T π V σ) (x) :
    (∀ i y, H y → π i (conjugate G x y) = π i y) ↔
      (∀ i, V.act x i = i) ∧ ∀ i z, σ x i z = z := by
  constructor
  · intro pass
    have fix (i) : V.act x i = i := by
      apply p.distinct
      intro y hy
      have eq := (law x i y hy).trans (pass _ _ hy)
      have id : σ x i T.one = T.one :=
        (show KernelTests.Hom T T (σ x i) from (w.auto x i).mul).one
      rw [← eq]
      exact ⟨fun h => (w.auto x i).inj _ _ (h.trans id.symm),fun h => (congrArg _ h).trans id⟩
    refine ⟨fix,?_⟩
    intro i z
    obtain ⟨y,hy,rfl⟩ := (p.onto i).surj z
    rw [law x i y hy,fix,pass _ _ hy]
  rintro ⟨fix,id⟩ i y hy
  have eq := law x i y hy
  rw [fix,id] at eq
  exact eq.symm

end SWP.OrbitTests
