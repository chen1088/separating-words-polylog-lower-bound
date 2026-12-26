import SWP.S07OrbitRouting.Tags.SeriesProduct

/-! # The least index of a proper subgroup by finite search -/

namespace SWP.Degree
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.Powers (Simple)
open SWP.Minimal (mask)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Image)
variable {n m a b d i j k r t q : Nat} {G : FinGroup n} {T : FinGroup m} {A : Action G d}
  {H U V : Fin n → Prop} {π : Fin n → Fin m}

def Proper (G : FinGroup n) (H : Fin n → Prop) :=
  FiniteSubgroup G H ∧ ∃ x, ¬H x

/-- μ(G) as the least index of a proper subgroup. Only finite,
decidable membership tables are quantified over. -/
def Least (G : FinGroup n) (k : Nat) : Prop :=
  (∃ (H : Fin n → Prop) (inst : DecidablePred H),
    Proper G H ∧ (letI := inst; index G Whole H = k)) ∧
  ∀ (H : Fin n → Prop) [DecidablePred H], Proper G H → k ≤ index G Whole H

theorem test (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] :
    Proper G H ∨ ¬ Proper G H := by
  have dec : FiniteSubgroup G H ∨ ¬ FiniteSubgroup G H := by
    unfold FiniteSubgroup; exact Decidable.em _
  rcases dec with grp|grp
  · rcases casesOf (fun x => ¬H x) with ex|all
    · exact .inl ⟨grp,ex⟩
    · exact .inr fun ⟨_,x,h⟩ => all x h
  · exact .inr fun h => grp h.1

theorem transport (h : Proper G U) (e : ∀ i, V i ↔ U i) : Proper G V := by
  obtain ⟨⟨one,mul,inv⟩,x,miss⟩ := h
  exact ⟨⟨(e _).mpr one,fun a b ha hb => (e _).mpr (mul a b ((e _).mp ha) ((e _).mp hb)),
    fun i hi => (e _).mpr (inv i ((e _).mp hi))⟩,x,fun t => miss ((e x).mp t)⟩

theorem index_eq [DecidablePred U] [DecidablePred V] (h : Proper G U)
    (e : ∀ i, V i ↔ U i) : index G Whole V = index G Whole U := by
  have eq := (full_index (transport h e).1).symm.trans (full_index h.1)
  rw [card_congr e] at eq
  have pos := card_pos h.1.1
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq.symm) pos)

theorem least (live : ∃ x, x ≠ G.one) : ∃ k, Least G k := by
  let good := fun f => Proper G (mask f)
  let value := fun f => index G Whole (mask f)
  obtain ⟨start,_,eq⟩ := Minimal.encode (CosetWords.UnitSub G)
  have ok : good start := transport ⟨CosetWords.unit_subgroup G,live⟩ eq
  obtain ⟨f,proper,_,best⟩ := Minimal.choose_least good value
    (fun f => test G _) (Catalog.vectors [true,false] n) ok
  refine ⟨value f,⟨mask f,inferInstance,proper,rfl⟩,?_⟩
  intro U inst h
  obtain ⟨g,mem,e⟩ := Minimal.encode U
  exact Nat.le_trans (best g mem (transport h e)) (Nat.le_of_eq (index_eq h e))

/-! ## Least faithful action degree and least index coincide -/

theorem Least.degree (h : Least G k) : Section.Degree G k := by
  obtain ⟨H,inst,⟨grp,x,hx⟩,eq⟩ := h.1
  let _ := inst
  subst k
  exact degree_index grp hx

theorem Least.acts (h : Least G k) {g : Fin n} {x : Fin d} (mv : A.act g x ≠ x) : k ≤ d := by
  have sub := stabilizer A (whole_subgroup G) x
  have bound := h.2 _ ⟨sub,g,fun he => mv he.2⟩
  have e := orbit_stabilizer A (whole_subgroup G) x
  rw [card_full (P:=Whole) (fun _ => trivial)] at e
  have le := Nat.le_of_mul_le_mul_left (Nat.le_of_eq ((full_index sub).symm.trans e))
    (card_pos sub.1)
  exact Nat.le_trans bound (Nat.le_trans le (coreCard_le_n _))

theorem Least.minimum (h : Least G k) : Series.Minimum G k := by
  refine ⟨h.degree,?_⟩
  rintro a ⟨_,A,g,x,mv⟩
  exact h.acts mv

theorem faithful_of_move (simple : Simple G) {g : Fin n} {x : Fin d}
    (mv : A.act g x ≠ x) : Faithful A Whole := by
  intro y _ kern
  by_cases e : y = G.one
  · exact e
  · exact (mv (simple _ (Split.kernel_normal A) ⟨y,kern,e⟩ g x)).elim

theorem moved (faith : Faithful A H) {g : Fin n} (hg : H g) (ne : g ≠ G.one) :
    ∃ x, A.act g x ≠ x := by
  rcases casesOf (fun x => A.act g x ≠ x) with done|no
  · exact done
  · exact (ne (faith g hg (fun i => Decidable.byContradiction (no i)))).elim

def FaithfulMinimum (G : FinGroup n) (k : Nat) :=
  (∃ A : Action G k, Faithful A Whole) ∧
    ∀ d, ∀ A : Action G d, Faithful A Whole → k ≤ d

/-- Lemma 5.10, with a witness to the least index and the least
faithful action. Abelian simple groups are included. -/
theorem least_faithful (simple : Simple G) (live : ∃ x, x ≠ G.one) :
    ∃ k, Least G k ∧ FaithfulMinimum G k := by
  obtain ⟨k,h⟩ := least live
  obtain ⟨_,A,g,x,mv⟩ := h.degree
  refine ⟨k,h,⟨A,faithful_of_move simple mv⟩,?_⟩
  intro d B faith
  obtain ⟨y,hy⟩ := live
  obtain ⟨i,hi⟩ := moved faith (g:=y) trivial hy
  exact h.acts hi

/-! ## A permutation subgroup bounds the least index of every nontrivial quotient -/

theorem image_index [DecidablePred H] (group : FiniteSubgroup G H)
    (onto : Onto G H T π) (A : Action G d) (x : Fin d) :
    index T Whole (Image π (Stab A H x)) ≤ d := by
  have hom : Hom G H T π := onto.mul
  have sub := stabilizer A group x
  have res := hom.restrict (H:=Stab A H x) (fun _ h => h.1)
  have img := res.group sub
  have le : coreCard (fiber (Stab A H x) π T.one) ≤ coreCard (fiber H π T.one) :=
    card_mono (fun _ h => ⟨h.1.1,h.2⟩)
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_right (coreCard (Image π (Stab A H x))) le)
    (coreCard_le_n (Orbit A H x))
  have lower := res.order sub
  rw [← lower,← orbit_stabilizer A group x] at bound
  have eq := (kernel_order group onto).trans
    (congrArg (fun j => coreCard (fiber H π T.one) * j) (full_index img))
  rw [← Nat.mul_assoc] at eq
  rw [eq] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.mul_pos
    (card_pos ⟨group.1,hom.one group⟩) (card_pos img.1))

/-- If a point stabilizer still surjects, pass to the strictly
smaller subgroup acting on the same set. This avoids a choice of a
minimal permutation realization of the section. -/
theorem through [DecidablePred H] (mu : Least T k) (live : ∃ t, t ≠ T.one)
    (bound : coreCard H ≤ b) (group : FiniteSubgroup G H) (faith : Faithful A H)
    (onto : Onto G H T π) : k ≤ d := by
  induction b generalizing H with
  | zero => exact (Nat.not_le_of_gt (card_pos group.1) bound).elim
  | succ b ih =>
    obtain ⟨t,ne⟩ := live
    obtain ⟨g,hg,eg⟩ := onto.surj t
    have hom : Hom G H T π := onto.mul
    have ng : g ≠ G.one := fun eq => ne (eg.symm.trans ((congrArg π eq).trans (hom.one group)))
    obtain ⟨x,mv⟩ := moved faith hg ng
    have sub := stabilizer A group x
    have res := hom.restrict (H:=Stab A H x) (fun _ h => h.1)
    rcases casesOf (fun i => ¬Image π (Stab A H x) i) with miss|full
    · exact Nat.le_trans (mu.2 _ ⟨res.group sub,miss⟩) (image_index group onto A x)
    · have lt := card_lt (P:=Stab A H x) (Q:=H) (fun _ h => h.1) hg
        (fun e => mv e.2)
      have next : Onto G (Stab A H x) T π :=
        ⟨res,fun t => show Image π (Stab A H x) t from Decidable.byContradiction (full t)⟩
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound)) sub
        (fun y hy => faith y hy.1) next

/-- Lemma 5.11, in the stronger form for any nontrivial quotient of
a subgroup acting faithfully in degree d. -/
theorem section_degree [DecidablePred H] (live : ∃ t, t ≠ T.one)
    (group : FiniteSubgroup G H) (faith : Faithful A H) (onto : Onto G H T π) :
    ∃ k, Least T k ∧ k ≤ d := by
  obtain ⟨k,mu⟩ := least live
  exact ⟨k,mu,through mu live (Nat.le_refl _) group faith onto⟩

section

/-! ## Exact rank and order inequalities from the Lie type inputs -/

/-- A family of numbered finite groups indexed by absolute rank r
and field parameter q. The family of Lie type groups is the intended
application, with the classification convention of A.6. -/
abbrev Family := ∀ {m : Nat}, FinGroup m → Nat → Nat → Prop

/-- A.8 with the positive exponent weakened to 1/K to clear fractions. -/
def DegreeInput (F : Family) (K : Nat) :=
  0 < K ∧ ∀ {m r q} {T : FinGroup m}, F T r q → ∀ k, FaithfulMinimum T k → q^r ≤ k^K

/-- A.7 with an integer upper coefficient. -/
def OrderInput (F : Family) (C : Nat) :=
  ∀ {m r q} {T : FinGroup m}, F T r q → m ≤ q^(C*r^2)

structure AtScale (T : FinGroup m) (g : Nat) : Prop where
  simple : Simple T
  live : ∃ x, x ≠ T.one
  scale : ∃ k, Least T k ∧ k ≤ 2^g

variable {F : Family} {K C g : Nat}

theorem AtScale.faithful (h : AtScale T g) : ∃ k, FaithfulMinimum T k ∧ k ≤ 2^g := by
  obtain ⟨k,least,cap⟩ := h.scale
  obtain ⟨j,best,faith⟩ := least_faithful h.simple h.live
  exact ⟨j,faith,Nat.le_trans (best.minimum.2 _ least.degree) cap⟩

/-- Lemma 5.12 in exact integer form, for any scale (including a
power of two). K is chosen before the group and the scale. -/
theorem rank (degree : DegreeInput F K) (lie : F T r q) (h : AtScale T g) :
    q^r ≤ 2^(K*g) := by
  obtain ⟨k,faith,cap⟩ := h.faithful
  have step := Nat.le_trans (degree.2 lie _ faith) (Nat.pow_le_pow_left cap K)
  rw [← Nat.pow_mul,Nat.mul_comm g K] at step
  exact step

end

end SWP.Degree
