import SWP.S07OrbitRouting.Readers.OrbitCodes
import SWP.S06FactorActions.Schedules.Schedule
import SWP.S06FactorActions.Schedules.Subnormal

/-! # A logarithmic list of eligible projections with the same intersection -/

namespace SWP.CellProof
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Normal)
open SWP.Schedule (Model Candidate Simple Pass)
open SWP.Minimal (Commutes)
variable {a b c d e f h i j k l m n r t u v w Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {P : FinGroup f} {H : Fin n → Prop} {x y z : Fin n} {π : Fin n → Fin m} {mods : List Model}

abbrev Residual (G : FinGroup n) (mods : List Model) := Simple G Whole mods

def Eligible (G : FinGroup n) (mods : List Model) (c : Candidate n) :=
  c.model ∈ mods ∧ Onto G Whole c.model.group c.proj

def Tests (G : FinGroup n) (mods : List Model) (xs : Fin t → Candidate n) (H : Fin n → Prop) :=
  (∀ i, Eligible G mods (xs i)) ∧ ∀ x, H x →
    (∀ i, (xs i).proj x = (xs i).model.group.one) → Residual G mods x

theorem detect (G : FinGroup n) (x) (cs : List (Candidate n)) :
    (∃ c ∈ cs, Onto G Whole c.model.group c.proj ∧ c.proj x ≠ c.model.group.one) ∨
    Pass G Whole cs x := by
  induction cs with
  | nil => exact Or.inr ⟨trivial,fun _ h => nomatch h⟩
  | cons c cs ih =>
    rcases ih with ⟨d,m,on,ne⟩ | p
    · exact Or.inl ⟨d,.tail _ m,on,ne⟩
    have last (q : Onto G Whole c.model.group c.proj → c.proj x = c.model.group.one) :
        Pass G Whole (c::cs) x := by
      refine ⟨trivial,?_⟩
      intro d h
      cases h with
      | head => exact q
      | tail _ m => exact p.2 d m
    let _ := Schedule.ontoDec G Whole c.model.group c.proj
    by_cases on : Onto G Whole c.model.group c.proj
    · by_cases kill : c.proj x = c.model.group.one
      · exact Or.inr (last (fun _ => kill))
      exact Or.inl ⟨c,.head _,on,kill⟩
    exact Or.inr (last (fun h => (on h).elim))

theorem missed (bad : ¬Residual G mods x) :
    ∃ c : Candidate n, Eligible G mods c ∧ c.proj x ≠ c.model.group.one := by
  rcases detect G x (Schedule.candidates n mods) with ⟨c,m,on,ne⟩ | h
  · exact ⟨c,⟨Schedule.valid m,on⟩,ne⟩
  exact (bad ((Schedule.simple_iff _ _ _ _).mpr h)).elim

theorem cut [DecidablePred H] (hg : FiniteSubgroup G H)
    (ep : Onto G Whole T π) (hx : H x) (ne : π x ≠ T.one) :
    FiniteSubgroup G (fiber H π T.one) ∧ 2 * coreCard (fiber H π T.one) ≤ coreCard H := by
  have hom : Hom G H T π := fun a b _ _ => ep.mul a b trivial trivial
  have sub := hom.kernel hg
  exact ⟨sub,strictSubgroup_half_card _ _ _ hg sub (fun _ h => h.1) x hx (fun h => ne h.2)⟩

/-- At most one new map per halving. No enumeration of isomorphism
classes of the quotients is needed to bound the list. -/
theorem select (mods : List Model) [DecidablePred H] (hg : FiniteSubgroup G H)
    (le : coreCard H ≤ 2^l) : ∃ t ≤ l, ∃ xs : Fin t → Candidate n, Tests G mods xs H := by
  induction l generalizing H with
  | zero =>
    have lo := card_single (P:=fun x => x = G.one) G.one (fun _ => Iff.rfl)
    have sub (x) (eq : x = G.one) : H x := eq.symm ▸ hg.1
    have eq := Nat.le_antisymm (card_mono sub) (Nat.le_trans le (Nat.le_of_eq lo.symm))
    refine ⟨0,Nat.le_refl _,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro x hx _
    have one := card_of_equal sub eq x hx
    rw [one]
    exact (Schedule.simple_normal (whole_subgroup G) mods).group.1
  | succ l ih =>
    rcases casesOf (fun x => H x ∧ ¬Residual G mods x) with ⟨x,hx,miss⟩ | all
    · obtain ⟨c,ok,ne⟩ := missed miss
      obtain ⟨sub,half⟩ := cut hg ok.2 hx ne
      rw [Nat.pow_succ,Nat.mul_comm] at le
      obtain ⟨t,small,xs,each,meet⟩ := ih sub
        (Nat.le_of_mul_le_mul_left (Nat.le_trans half le) (by decide))
      refine ⟨t+1,Nat.succ_le_succ small,Coord.extend xs c,?_,?_⟩
      · intro i
        rcases Coord.split i with rfl | ⟨j,rfl⟩
        · rw [Coord.extend_last]; exact ok
        rw [Coord.extend_old]; exact each j
      intro y hy pass
      have last := pass (Fin.last t)
      rw [Coord.extend_last] at last
      refine meet y ⟨hy,last⟩ (fun j => ?_)
      have e := pass j.castSucc
      rw [Coord.extend_old] at e
      exact e
    refine ⟨0,Nat.zero_le _,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro x hx _
    by_cases q : Residual G mods x
    · exact q
    exact (all x ⟨hx,q⟩).elim

theorem factors (G : FinGroup n) (mods : List Model) (le : n ≤ 2^(2*k^2)) :
    ∃ t ≤ 2*k^2, ∃ xs : Fin t → Candidate n, Tests G mods xs Whole :=
  select mods (whole_subgroup G) (Nat.le_trans
    (Nat.le_of_eq (card_full (P:=Whole) (fun _ => trivial))) le)

/-! ## The common kernel in a smallest failing quotient -/

def Faithful (G : FinGroup n) (mods : List Model) :=
  ∀ x, Residual G mods x → x = G.one

def Smaller (G : FinGroup n) (mods : List Model) :=
  ∀ m, m < n → ∀ (T : FinGroup m) π, Epi G T π → Faithful T mods

def Rigid (G : FinGroup n) (mods : List Model) :=
  ∀ H, Normal G H → (∃ x, H x ∧ x ≠ G.one) → ∀ x, Residual G mods x → H x

theorem onto (p : Epi G T π) : Onto G Whole T π := by
  refine ⟨fun x y _ _ => p.map_mul x y,?_⟩
  intro z
  obtain ⟨x,h⟩ := p.onto z
  exact ⟨x,trivial,h⟩

theorem order (p : Epi G T π) : n = coreCard (fiber Whole π T.one) * m := by
  have h := kernel_order (whole_subgroup G) (onto p)
  rw [card_full (P:=Whole) (fun _ => trivial)] at h
  exact h

theorem bounded (p : Epi G T π) : m ≤ n := by
  have h := card_pos (P:=fiber Whole π T.one) (i:=G.one) ⟨trivial,p.one⟩
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ h) (Nat.le_of_eq (order p).symm)

theorem strict (p : Epi G T π) (miss : x ≠ G.one) (ker : π x = T.one) : m < n := by
  have single := card_single (P:=fun z => z = G.one) G.one (fun _ => Iff.rfl)
  have h := card_lt (P:=fun z => z = G.one) (Q:=fiber Whole π T.one)
    (fun z hz => ⟨trivial,by rw [hz,p.one]⟩) (i:=x) ⟨trivial,ker⟩ miss
  rw [single] at h
  have lt := Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt)
  rw [Nat.one_mul,← order p] at lt
  exact lt

theorem Smaller.rigid (ih : Smaller G mods) : Rigid G mods := by
  rintro H norm ⟨x,hx,ne⟩ y hy
  obtain ⟨m,T,f,ep,ker⟩ := Subnormal.quotient (Minimal.closure_normal G x)
  have lt := strict ep ne ((ker x).mpr (Minimal.closure_self G x))
  have kill := ih m lt T f ep _ ((Schedule.whole ep).simple_into hy)
  exact Minimal.closure_sub norm hx y ((ker y).mp kill)

theorem residual_normal (G : FinGroup n) (mods : List Model) : Normal G (Residual G mods) := by
  have h := Schedule.simple_normal (whole_subgroup G) mods
  exact SimpleQuotients.normal_of_closed _ _ h.group (fun g => h.stable g trivial)

def Abelian (G : FinGroup n) (H : Fin n → Prop) := ∀ x, H x → Commutes G H x

theorem split (G : FinGroup n) (mods : List Model) :
    Abelian G (Residual G mods) ∨ ¬Abelian G (Residual G mods) := by
  unfold Abelian Commutes
  exact Decidable.em _

theorem Rigid.central (r : Rigid G mods) (ne : x ≠ G.one)
    (cent : Commutes G (Residual G mods) x) : Abelian G (Residual G mods) := by
  have nr := residual_normal G mods
  have nc : Normal G (Commutes G (Residual G mods)) :=
    SimpleQuotients.normal_of_closed _ _ (Minimal.comm_group _ _) (fun g _ h => Minimal.commutes_conj nr h g)
  exact r _ nc ⟨x,cent,ne⟩

section

/-! ## Commuting cell blocks and their centralizers -/

theorem flip (h : conjugate G x y = y) : conjugate G y x = x := by
  have e : G.mul x y = G.mul y x := by
    have z := congrArg (fun t => G.mul t x) h
    change G.mul (G.mul (G.mul x y) (G.inv x)) x = G.mul y x at z
    rw [G.mul_assoc,G.inv_mul,G.mul_one] at z
    exact z
  change G.mul (G.mul y x) (G.inv y) = x
  rw [← e,G.mul_assoc,G.mul_inv,G.mul_one]

def Preserves (G : FinGroup n) (H : Fin n → Prop) (x) :=
  ∀ y, H (conjugate G x y) ↔ H y

theorem normalizer (G : FinGroup n) (H : Fin n → Prop) :
    FiniteSubgroup G (Preserves G H) := by
  constructor
  · intro y
    rw [conjugate_one]
  constructor
  · intro a b ha hb z
    rw [conjugate_mul]
    exact (ha _).trans (hb _)
  intro a ha z
  have h := ha (conjugate G (G.inv a) z)
  rw [← conjugate_mul,G.mul_inv,conjugate_one] at h
  exact h.symm

theorem own (h : FiniteSubgroup G H) (hx : H x) : Preserves G H x := by
  have inwards (g y) (hg : H g) (hy : H y) : H (conjugate G g y) :=
    h.2.1 _ _ (h.2.1 _ _ hg hy) (h.2.2 _ hg)
  intro y
  refine ⟨fun p => ?_,inwards _ _ hx⟩
  have r := inwards _ _ (h.2.2 _ hx) p
  rw [← conjugate_mul,G.inv_mul,conjugate_one] at r
  exact r

theorem central (hx : Commutes G H x) : Preserves G H x := by
  intro y
  constructor
  · intro h
    have e := congrArg (conjugate G (G.inv x)) (hx _ h)
    rw [← conjugate_mul,G.inv_mul,conjugate_one,← conjugate_mul,G.inv_mul,conjugate_one] at e
    rw [← e]
    exact h
  intro h
  rw [hx _ h]
  exact h

variable {α : Type} {U : α → Fin n → Prop} {i j : α}

def Generates (G : FinGroup n) (U : α → Fin n → Prop) :=
  ∀ H, FiniteSubgroup G H → (∀ i x, U i x → H x) → ∀ x, H x

def Disjoint (G : FinGroup n) (U : α → Fin n → Prop) :=
  ∀ i j, i ≠ j → ∀ x, U i x → Commutes G (U j) x

theorem Generates.normal (p : Generates G U) (sub : FiniteSubgroup G H)
    (each : ∀ i x, U i x → H x ∨ Commutes G H x) : Normal G H := by
  refine ⟨sub,p _ (normalizer _ _) ?_⟩
  intro i x hx
  exact (each i x hx).elim (own sub) central

theorem comm_normal [DecidableEq α] (gen : Generates G U) (dis : Disjoint G U) (i : α) :
    Normal G (Commutes G (U i)) := by
  apply gen.normal (Minimal.comm_group _ _)
  intro j x hx
  by_cases e : j = i
  · subst j
    exact Or.inr (fun y hy => flip (hy x hx))
  exact Or.inl (dis j i e x hx)

/-- If two blocks of a partition survive, the common kernel of all
eligible maps is abelian. This uses no choice of minimal subgroups. -/
theorem single [DecidableEq α] (rig : Rigid G mods) (non : ¬Abelian G (Residual G mods))
    (gen : Generates G U) (dis : Disjoint G U)
    (hx : U i x) (nx : x ≠ G.one) (hy : U j y) (ny : y ≠ G.one) : i = j := by
  by_cases e : i = j
  · exact e
  have inC := rig _ (comm_normal gen dis j) ⟨x,dis i j e x hx,nx⟩
  exact (non (rig.central ny (fun z hz => flip (inC z hz y hy)))).elim

end

section

/-! ## Homomorphisms from the simple models in a cell quotient -/

set_option genInjectivity false in
structure Copy (G : FinGroup n) (mods : List Model) where
  D : Model
  allowed : D ∈ mods
  f : Fin D.size → Fin n
  hom : Hom D.group Whole G f

namespace Copy
variable {p q : Copy G mods}

def range (p : Copy G mods) := SimpleQuotients.Image p.f Whole

theorem member (p : Copy G mods) (u) : p.range (p.f u) := ⟨u,trivial,rfl⟩

theorem group (p : Copy G mods) : FiniteSubgroup G p.range :=
  p.hom.group (whole_subgroup _)

theorem inside (p : Copy G mods) (norm : Normal G H)
    (mem : p.range x) (hx : H x) (ne : x ≠ G.one) (y) (hy : p.range y) : H y := by
  let L := fun u => H (p.f u)
  have sub : FiniteSubgroup p.D.group L := by
    unfold L
    refine ⟨?_,?_,?_⟩
    · change H (p.f p.D.group.one)
      rw [p.hom.one (whole_subgroup _)]
      exact norm.1.1
    · intro u v hu hv
      rw [p.hom u v trivial trivial]
      exact norm.1.2.1 _ _ hu hv
    intro u hu
    rw [p.hom.inv (whole_subgroup _) trivial]
    exact norm.1.2.2 _ hu
  have stable : Normal p.D.group L := by
    apply SimpleQuotients.normal_of_closed _ _ sub
    intro u v hv
    unfold L
    rw [p.hom.conj (whole_subgroup _) trivial trivial]
    exact (norm.2 _ _).mpr hv
  obtain ⟨u,_,rfl⟩ := mem
  obtain ⟨v,_,rfl⟩ := hy
  have nz : u ≠ p.D.group.one := fun eq =>
    ne ((congrArg p.f eq).trans (p.hom.one (whole_subgroup _)))
  exact p.D.simple.2 L stable ⟨u,hx,nz⟩ v

theorem inject (p : Copy G mods) (mem : p.range x) (ne : x ≠ G.one) {u v}
    (eq : p.f u = p.f v) : u = v := by
  have ker := p.hom.normal (whole_subgroup _)
  have norm := SimpleQuotients.normal_of_closed _ _ ker.group (fun g => ker.stable g trivial)
  have hk : fiber Whole p.f G.one (p.D.group.mul u (p.D.group.inv v)) := by
    refine ⟨trivial,?_⟩
    rw [p.hom _ _ trivial trivial,p.hom.inv (whole_subgroup _) trivial,eq,G.mul_inv]
  by_cases h : u = v
  · exact h
  have bad := p.D.simple.2 _ norm ⟨_,hk,fun e => h ((SimpleQuotients.ratio_one _ _ _).mp e)⟩
  obtain ⟨t,_,rfl⟩ := mem
  exact (ne (bad t).2).elim

theorem abelian (p : Copy G mods) (ab : Abelian G p.range) (mem : p.range x) :
    x = G.one := by
  by_cases e : x = G.one
  · exact e
  obtain ⟨u,v,ne⟩ := p.D.simple.1
  have commute := ab _ (p.member u) _ (p.member v)
  have mul : G.mul (p.f u) (p.f v) = G.mul (p.f v) (p.f u) := by
    change G.mul (G.mul (p.f u) (p.f v)) (G.inv (p.f u)) = p.f v at commute
    have z := congrArg (fun t => G.mul t (p.f u)) commute
    rw [G.mul_assoc,G.inv_mul,G.mul_one] at z
    exact z
  exact (ne (p.inject mem e (by rw [p.hom _ _ trivial trivial,p.hom v u trivial trivial,mul]))).elim

theorem central (p : Copy G mods) (sub : ∀ x, p.range x → H x)
    (ab : Abelian G H) (mem : p.range x) : x = G.one :=
  p.abelian (fun _ hu _ hv => ab _ (sub _ hu) _ (sub _ hv)) mem

theorem full (p : Copy G mods) (surj : ∀ x, p.range x) (live : x ≠ G.one) :
    Faithful G mods := by
  obtain ⟨g,eq⟩ := CosetWords.finite_selection (fun y t => p.f t = y) (fun y => by
    obtain ⟨t,_,h⟩ := surj y
    exact ⟨t,h⟩)
  have ep : Onto G Whole p.D.group g := by
    constructor
    · intro a b _ _
      apply p.inject (surj x) live
      rw [eq,p.hom _ _ trivial trivial,eq,eq]
    intro t
    exact ⟨p.f t,trivial,p.inject (surj x) live (eq _)⟩
  intro y hy
  have kill := hy.2 _ p.allowed g ep
  exact (eq y).symm.trans ((congrArg p.f kill).trans (p.hom.one (whole_subgroup _)))

end Copy

theorem unit (G : FinGroup n) : FiniteSubgroup G (fun x => x = G.one) :=
  ⟨rfl,fun _ _ a b => by rw [a,b,G.one_mul],fun _ h => by rw [h,inv_one]⟩

/-- Commuting simple images which generate the group already suffice.
For a nonidentity element of the residual, every surviving copy would
contain it, and simplicity forces the converse containment. -/
theorem generated {α : Type} [DecidableEq α] (rig : Rigid G mods) (p : α → Copy G mods)
    (gen : Generates G (fun i => (p i).range)) (dis : Disjoint G (fun i => (p i).range)) :
    Faithful G mods := by
  intro x hx
  by_cases ne : x = G.one
  · exact ne
  apply gen _ (unit G) _ x
  intro i y hy
  by_cases ny : y = G.one
  · exact ny
  have norm : Normal G (p i).range := by
    apply gen.normal (p i).group
    intro j z hz
    by_cases e : j = i
    · exact Or.inl (e ▸ hz)
    exact Or.inr (dis j i e z hz)
  have mem := rig _ norm ⟨y,hy,ny⟩ x hx
  have sub := (p i).inside (residual_normal G mods) mem hx ne
  have non : ¬Abelian G (Residual G mods) :=
    fun ab => ny ((p i).central sub ab hy)
  have all : ∀ z, (p i).range z := by
    apply gen _ (p i).group
    intro j z hz
    by_cases eq : z = G.one
    · exact eq.symm ▸ (p i).group.1
    have same : j = i := single rig non gen dis hz eq hy ny
    exact same ▸ hz
  exact (ne ((p i).full all ny x hx)).elim

end

/-! ## Products for reconstruction and position decomposition -/

def prod (G : FinGroup n) : (v : Nat) → (Fin v → Fin n) → Fin n
  | 0, _ => G.one
  | v+1, g => G.mul (prod G v (fun i => g i.castSucc)) (g (Fin.last v))

theorem prod_mem (h : FiniteSubgroup G H) (g : Fin v → Fin n) (all : ∀ i, H (g i)) :
    H (prod G v g) := by
  induction v with
  | zero => exact h.1
  | succ v ih => exact h.2.1 _ _ (ih _ (fun i => all i.castSucc)) (all _)

theorem prod_off (g : Fin v → Fin n) (off : ∀ i, g i = G.one) : prod G v g = G.one :=
  prod_mem (unit G) g off

theorem prod_single (g : Fin v → Fin n) (i : Fin v) (off : ∀ j, j ≠ i → g j = G.one) :
    prod G v g = g i := by
  induction v with
  | zero => exact Fin.elim0 i
  | succ v ih =>
    rw [prod]
    have ne (j : Fin v) : j.castSucc ≠ Fin.last v :=
      fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    rcases Coord.split i with rfl | ⟨j,rfl⟩
    · rw [prod_off _ (fun j => off _ (ne j)),G.one_mul]
    rw [off (Fin.last v) (Ne.symm (ne j)),G.mul_one]
    exact ih _ j (fun l different => off _ (fun eq =>
      different (Fin.ext (congrArg (@Fin.val (v+1)) eq))))

/-- Arbitrary ordered lists of cell factors in each generator
reconstruction. Empty products are included. -/
def Rebuild {α : Type} (G : FinGroup n) (Y : Fin a → Fin n) (U : α → Fin n → Prop) :=
  ∀ i, ∃ v, ∃ g : Fin v → Fin n, Y i = prod G v g ∧ ∀ j, ∃ c, U c (g j)

theorem Rebuild.generates {α : Type} {Y : Fin a → Fin n} {U : α → Fin n → Prop}
    (p : Rebuild G Y U) (gen : CosetWords.SignedGenerates G Y) : Generates G U := by
  intro H sub member x
  obtain ⟨w,rfl⟩ := gen x
  apply Powers.word_in sub _ w
  intro i
  obtain ⟨v,g,eq,mem⟩ := p i
  rw [eq]
  refine prod_mem sub g (fun j => ?_)
  obtain ⟨c,h⟩ := mem j
  exact member c _ h

theorem Generators.map {Y : Fin a → Fin n} (gen : CosetWords.SignedGenerates G Y) (ep : Epi G T π) :
    CosetWords.SignedGenerates T (fun i => π (Y i)) := by
  intro x
  obtain ⟨y,rfl⟩ := ep.onto x
  obtain ⟨w,rfl⟩ := gen y
  exact ⟨w,(CosetWords.map_eval G T π ep.map_mul Y (fun i => π (Y i)) (fun _ => rfl) w).symm⟩

end SWP.CellProof
