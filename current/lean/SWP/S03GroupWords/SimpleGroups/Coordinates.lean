import SWP.S03GroupWords.Schreier.Quotients
import SWP.S03GroupWords.SimpleGroups.KernelWords
import SWP.S05SimpleGroups.SimpleQuotients

/-! # Distinct kernels and coordinate representatives -/

namespace SWP.Coord

open SWP.PositiveWalk

section

open SWP.SimpleQuotients (Kernel Epi NonabelianSimple)
variable {n m b r : Nat} {G : FinGroup n} {T : FinGroup m} {π : Fin b → Fin n → Fin m}

def Separates (G : FinGroup n) (T : FinGroup m) (π : Fin b → Fin n → Fin m) : Prop :=
  ∀ x, (∀ i, π i x = T.one) → x = G.one

def Minimal (G : FinGroup n) (T : FinGroup m) (π : Fin b → Fin n → Fin m) : Prop :=
  Separates G T π ∧ ∀ i : Fin b, ¬∀ x, (∀ j, j ≠ i → π j x = T.one) → x = G.one

def Same (T : FinGroup m) (p q : Fin n → Fin m) : Prop :=
  ∀ x, p x = T.one ↔ q x = T.one

def Distinct (T : FinGroup m) (π : Fin b → Fin n → Fin m) : Prop :=
  ∀ i j, i ≠ j → ¬Same T (π i) (π j)

theorem split (i : Fin (r+1)) : i = Fin.last r ∨ ∃ j : Fin r, i = j.castSucc := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with e | lt
  · exact .inl (Fin.ext e)
  · exact .inr ⟨⟨i.val,lt⟩,rfl⟩

theorem finite_cases (P : Fin b → Prop) (dec : ∀ i, P i ∨ ¬P i) :
    (∃ i, P i) ∨ ∀ i, ¬P i := by
  induction b with
  | zero => exact .inr (fun i => Fin.elim0 i)
  | succ b ih =>
    rcases dec (Fin.last b) with h | last
    · exact .inl ⟨_,h⟩
    rcases ih (fun i => P i.castSucc) (fun i => dec _) with ⟨i,hi⟩ | none
    · exact .inl ⟨i.castSucc,hi⟩
    right
    intro i
    rcases split i with e | ⟨j,e⟩
    · rw [e]; exact last
    · rw [e]; exact none j

theorem same_cases (T : FinGroup m) (p q : Fin n → Fin m) :
    Same T p q ∨ ¬ Same T p q := by
  let P := fun x => p x = T.one ↔ q x = T.one
  have h : ∀ x, P x ∨ ¬P x := fun x => by unfold P; exact Decidable.em _
  rcases finite_cases (fun x => ¬P x) (fun x =>
      (h x).elim (fun hp => .inr (fun ne => ne hp)) (fun ne => .inl ne)) with ⟨i,hi⟩ | all
  · exact .inr (fun e => hi (e i))
  · exact .inl (fun x => (h x).elim id (fun ne => (all x ne).elim))

def extend {X : Type} (f : Fin r → X) (x : X) (i : Fin (r+1)) : X :=
  if h : i.val < r then f ⟨i.val,h⟩ else x

theorem extend_old {X : Type} (f : Fin r → X) (x : X) (i : Fin r) :
    extend f x i.castSucc = f i := by
  rw [extend,dite_eq_left (show i.castSucc.val < r from i.isLt)]; rfl

theorem extend_last {X : Type} (f : Fin r → X) (x : X) :
    extend f x (Fin.last r) = x := by
  rw [extend,dite_eq_right (show ¬(Fin.last r).val < r from Nat.lt_irrefl r)]

theorem extend_distinct {f : Fin r → Fin b} {z : Fin b}
    (dis : Distinct T (fun i => π (f i))) (fresh : ∀ i, ¬Same T (π z) (π (f i))) :
    Distinct T (fun i => π (extend f z i)) := by
  intro i j ne eq
  change Same T (π (extend f z i)) (π (extend f z j)) at eq
  rcases split i with ei | ⟨i',ei⟩ <;> rcases split j with ej | ⟨j',ej⟩
  · exact ne (ei.trans ej.symm)
  · rw [ei,ej,extend_last,extend_old] at eq
    exact fresh _ eq
  · rw [ei,ej,extend_last,extend_old] at eq
    exact fresh _ (fun x => (eq x).symm)
  · rw [ei,ej,extend_old,extend_old] at eq
    exact dis _ _ (fun e => ne (ei.trans ((congrArg Fin.castSucc e).trans ej.symm))) eq

/-- A bounded selection with no prior assumption on the group or the maps. -/
theorem representatives (T : FinGroup m) (π : Fin b → Fin n → Fin m) :
    ∃ r, r ≤ b ∧ ∃ f : Fin r → Fin b, Distinct T (fun i => π (f i)) ∧
      ∀ j, ∃ i, Same T (π j) (π (f i)) := by
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,fun i => i,fun i => i.elim0,fun j => j.elim0⟩
  | succ b ih =>
    obtain ⟨r,le,f,dis,cover⟩ := ih (fun j => π j.castSucc)
    let g : Fin r → Fin (b+1) := fun i => (f i).castSucc
    let z := Fin.last b
    rcases finite_cases (fun i => Same T (π z) (π (g i)))
        (fun _ => same_cases _ _ _) with some | fresh
    · refine ⟨r,Nat.le_succ_of_le le,g,dis,?_⟩
      intro j
      rcases split j with e | ⟨i,e⟩
      · rw [e]; exact some
      · rw [e]; exact cover i
    · refine ⟨r+1,Nat.succ_le_succ le,extend g z,
        extend_distinct (π:=π) (f:=g) (z:=z) dis fresh,?_⟩
      intro j
      rcases split j with e | ⟨i,e⟩
      · exact ⟨Fin.last r,by rw [e,extend_last]; exact fun _ => Iff.rfl⟩
      · obtain ⟨t,ht⟩ := cover i
        exact ⟨t.castSucc,by rw [e,extend_old]; exact ht⟩

theorem select (T : FinGroup m) (π : Fin b → Fin n → Fin m) (sep : Separates G T π) :
    ∃ r, r ≤ b ∧ ∃ f : Fin r → Fin b,
      (∀ i j, f i = f j → i = j) ∧
      Distinct T (fun i => π (f i)) ∧ Separates G T (fun i => π (f i)) := by
  obtain ⟨r,le,f,dis,cover⟩ := representatives T π
  refine ⟨r,le,f,?_,dis,?_⟩
  · intro i j e
    by_cases eq : i = j
    · exact eq
    · exact (dis i j eq (by change Same T (π (f i)) (π (f j)); rw [e]; exact fun _ => Iff.rfl)).elim
  · intro x mem
    apply sep x
    intro j
    obtain ⟨i,hi⟩ := cover j
    exact (hi x).mpr (mem i)

theorem Minimal.distinct (h : Minimal G T π) : Distinct T π := by
  intro i j ne same
  apply h.2 i
  intro x rest
  apply h.1 x
  intro k
  by_cases e : k = i
  · rw [e]; exact (same x).mpr (rest j (Ne.symm ne))
  · exact rest _ e

theorem Separates.eq (sep : Separates G T π) (ep : ∀ i, Epi G T (π i)) {x y : Fin n}
    (e : ∀ i, π i x = π i y) : x = y := by
  apply (SimpleQuotients.ratio_one G x y).mp
  apply sep
  intro i
  rw [(ep i).map_mul,(ep i).inv,e i,T.mul_inv]

theorem nonidentity (hs : NonabelianSimple T) : ∃ t, t ≠ T.one := by
  obtain ⟨a,b,h⟩ := hs.1
  exact ⟨a,fun eq => h (by rw [eq,T.one_mul,T.mul_one])⟩

theorem Distinct.minimal (dis : Distinct T π) (hs : NonabelianSimple T)
    (ep : ∀ i, Epi G T (π i)) (sep : Separates G T π) : Minimal G T π := by
  refine ⟨sep,?_⟩
  intro i rest
  obtain ⟨t,ne⟩ := nonidentity hs
  obtain ⟨x,hx,iso⟩ := SimpleQuotients.isolated_preimage (d:=fun _ : Fin b => m) (T:=fun _ => T)
    (π:=π) (fun _ => hs) ep dis i t
  have e := rest x iso
  exact ne (hx.symm.trans ((congrArg (π i) e).trans (ep i).one))

theorem select_minimal (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (sep : Separates G T π) :
    ∃ r, r ≤ b ∧ ∃ f : Fin r → Fin b, (∀ i j, f i = f j → i = j) ∧
      Minimal G T (fun i => π (f i)) := by
  obtain ⟨r,le,f,inj,dis,h⟩ := select T π sep
  exact ⟨r,le,f,inj,dis.minimal hs (fun i => ep _) h⟩

end

section

open SWP.SimpleQuotients (Kernel Epi NonabelianSimple)
open SWP.CosetWords (diam SignedGenerates)
variable {n m a : Nat} {G : FinGroup n} {T : FinGroup m} {π σ : Fin n → Fin m} {S : Fin a → Fin n}

theorem target_generates (ep : Epi G T π) (gen : SignedGenerates G S) :
    SignedGenerates T (fun i => π (S i)) := by
  intro y
  obtain ⟨x,hx⟩ := ep.onto y
  obtain ⟨w,hw⟩ := gen x
  exact ⟨w,(CosetWords.map_eval G T π ep.map_mul S _ (fun _ => rfl) w).symm.trans
    ((congrArg π hw).trans hx)⟩

theorem short_lift (ep : Epi G T π) (gen : SignedGenerates G S) (y : Fin m) :
    ∃ w : SignedWord a, w.length ≤ diam T ∧ π (evalWord G S w) = y := by
  have h := (CosetWords.diam_spec T _).mp (Nat.le_refl _) _ (target_generates ep gen)
  obtain ⟨w,le,e⟩ := h y
  exact ⟨w,le,(CosetWords.map_eval G T π ep.map_mul S _ (fun _ => rfl) w).trans e⟩

theorem diameter_pos (hs : NonabelianSimple T) (ep : Epi G T π)
    (gen : SignedGenerates G S) : 0 < diam T := by
  obtain ⟨y,ne⟩ := nonidentity hs
  obtain ⟨w,h,e⟩ := short_lift ep gen y
  cases w with
  | nil => exact (ne (e.symm.trans ep.one)).elim
  | cons _ _ => exact Nat.lt_of_lt_of_le (Nat.succ_pos _) h

theorem kernel_generators (es : Epi G T σ) (gen : SignedGenerates G S) :
    CosetWords.GeneratorsAtCost G S (Kernel T σ) (fun _ => 1) (2*diam T+1) := by
  obtain ⟨U,hu⟩ := CosetWords.finite_selection
    (fun y w => List.length w ≤ diam T ∧ σ (evalWord G S w) = y) (short_lift es gen)
  let R := fun y => if y = T.one then [] else U y
  have cos : CosetWords.RightCosets G (Kernel T σ) σ := by
    intro x y
    unfold Kernel
    rw [es.map_mul,es.inv]
    exact (SimpleQuotients.ratio_one T _ _).symm
  have trans : CosetWords.Transversal G S σ R := by
    constructor
    · unfold R
      rw [es.one,ite_eq_left rfl]; rfl
    · intro x
      unfold R
      by_cases e : σ x = T.one
      · rw [ite_eq_left e]; exact es.one.trans e.symm
      · rw [ite_eq_right e]; exact (hu _).2
  apply CosetWords.schreier_at_cost G S gen cos trans _ (fun _ => Nat.le_refl _)
  intro y
  rw [CosetWords.cost_unit]
  unfold R
  by_cases e : y = T.one
  · rw [ite_eq_left e]; exact Nat.zero_le _
  · rw [ite_eq_right e]; exact (hu _).1

theorem survives {s : Nat} (ep : Epi G T π) (F : Fin s → Fin n) (w : PositiveWord s)
    (ne : π (evalPositive G F w) ≠ T.one) : ∃ j, π (F j) ≠ T.one := by
  induction w with
  | nil => exact (ne ep.one).elim
  | cons i w ih =>
    by_cases e : π (F i) = T.one
    · apply ih
      intro h
      apply ne
      change π (G.mul (F i) (evalPositive G F w)) = T.one
      rw [ep.map_mul,e,T.one_mul,h]
    · exact ⟨i,e⟩

theorem short_witness (hs : NonabelianSimple T) (ep : Epi G T π)
    (es : Epi G T σ) (gen : SignedGenerates G S) (diff : ¬Same T π σ) :
    ∃ x : SignedWord a, σ (evalWord G S x) = T.one ∧ π (evalWord G S x) ≠ T.one ∧
      x.length ≤ 2*diam T+1 := by
  obtain ⟨y,ne⟩ := nonidentity hs
  obtain ⟨z,hz,ez⟩ := SimpleQuotients.other_kernel_onto ep es hs hs diff y
  obtain ⟨s,D,hd,gens⟩ := kernel_generators es gen
  obtain ⟨w,ew⟩ := gens z hz
  obtain ⟨i,hi⟩ := survives ep _ w (fun eq => ne (ez.symm.trans ((congrArg π ew).symm.trans eq)))
  exact ⟨D i,(hd i).1,hi,by rw [← CosetWords.cost_unit]; exact (hd i).2⟩

end

section

open SWP.SimpleQuotients (Epi NonabelianSimple)
open SWP.CosetWords (diam SignedGenerates)
variable {n m a b : Nat} {G : FinGroup n} {T : FinGroup m} {π : Fin b → Fin n → Fin m}
  {S : Fin a → Fin n}

def Away (T : FinGroup m) (π : Fin b → Fin n → Fin m) (i j : Fin b) (x : Fin n) :=
  j ≠ i → π j x = T.one

def Supported (T : FinGroup m) (π : Fin b → Fin n → Fin m) (i : Fin b) (x : Fin n) :=
  ∀ j, Away T π i j x

theorem away_normal (ep : ∀ j, Epi G T (π j)) (i j : Fin b) :
    SimpleQuotients.Normal G (Away T π i j) := by
  have h := (ep j).ker
  exact SimpleQuotients.normal_of_closed G _
    ⟨fun _ => h.1.1,
      fun x y hx hy ne => h.1.2.1 _ _ (hx ne) (hy ne),
      fun x hx ne => h.1.2.2 _ (hx ne)⟩
    (fun g x hx ne => (h.2 g x).mpr (hx ne))

theorem supported_normal (ep : ∀ j, Epi G T (π j)) (i : Fin b) :
    SimpleQuotients.Normal G (Supported T π i) :=
  SimpleQuotients.normal_all (away_normal ep i)

theorem unit_cost (x : SignedWord a) : KernelTests.cost (fun _ => 1 : Fin a → Nat) x = x.length := by
  induction x with
  | nil => rfl
  | cons l w ih => rw [KernelTests.cost,ih,Nat.add_comm,List.length_cons]

theorem detected (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (dis : Distinct T π) (gen : SignedGenerates G S) (i : Fin b) :
    KernelTests.Detected G T (π i) (Away T π i) S (fun _ => 1) (2*diam T+1) := by
  have le : diam T ≤ 2*diam T+1 := by
    rw [Nat.two_mul]; exact Nat.le_succ_of_le (Nat.le_add_right _ _)
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt,(ep i).map_mul,hs,away_normal ep i,?_,?_⟩
  · intro j
    by_cases e : j = i
    · obtain ⟨t,ne⟩ := nonidentity hs
      obtain ⟨x,hx,eq⟩ := short_lift (ep i) gen t
      exact ⟨x,fun h => (h e).elim,fun h => ne (eq.symm.trans h),
        by rw [unit_cost]; exact Nat.le_trans hx le⟩
    · obtain ⟨x,mem,ne,hx⟩ := short_witness hs (ep i) (ep j) gen (dis i j (Ne.symm e))
      exact ⟨x,fun _ => mem,ne,by rw [unit_cost]; exact hx⟩
  · intro t
    obtain ⟨x,hx,eq⟩ := short_lift (ep i) gen t
    exact ⟨x,eq,by rw [unit_cost]; exact Nat.le_trans hx le⟩

theorem isolate_sharp (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (dis : Distinct T π) (gen : SignedGenerates G S) (i : Fin b) :
    ∃ x : SignedWord a, Supported T π i (evalWord G S x) ∧
      π i (evalWord G S x) ≠ T.one ∧ x.length ≤ 10*b^2*(2*diam T+1) := by
  obtain ⟨x,h,ne,le⟩ := KernelTests.kernel_tree_nat (detected hs ep dis gen i)
  rw [unit_cost] at le
  exact ⟨x,h,ne,le⟩

theorem isolate (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (dis : Distinct T π) (gen : SignedGenerates G S) (i : Fin b) :
    ∃ x : SignedWord a, Supported T π i (evalWord G S x) ∧
      π i (evalWord G S x) ≠ T.one ∧ x.length ≤ 30*b^2*diam T := by
  obtain ⟨x,h,ne,le⟩ := isolate_sharp hs ep dis gen i
  have pos := diameter_pos hs (ep i) gen
  have est : 2*diam T+1 ≤ 3*diam T := by
    rw [show 3 = 2+1 from rfl,Nat.succ_mul 2]
    exact Nat.add_le_add_left pos _
  have p := Nat.le_trans le (Nat.mul_le_mul_left _ est)
  rw [← Nat.mul_assoc, Nat.mul_right_comm 10] at p
  exact ⟨x,h,ne,p⟩

end

end SWP.Coord
