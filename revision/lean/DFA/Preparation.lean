import DFA.PrimitiveInput
import DFA.NaturalInverse
import DFA.Differences
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Preparing a new list of equal-length binary words
-/

/-! Common parameters at the dyadic degree 2^r. The number of
assignments is fixed by the original two letters. -/
namespace DFA.Assembly
noncomputable section
open Classical NormalWords Descent Bounds
variable {r : ℕ}

def points (r : ℕ) := 2^r
def periodLog (r : ℕ) := 2*r
def window (r : ℕ) := 2^periodLog r
def inputLog (r : ℕ) := window r + window r
def limit (r : ℕ) := 16*(r+1)
def wide (r : ℕ) := 32*(r+1)
def cut (r g : ℕ) := 128*(r+1+g^2)
def width (r : ℕ) := trials (window r) (inputLog r)
abbrev Next (r : ℕ) := Fin (width r+1)
abbrev Tests (r : ℕ) := Input (points r)

lemma pos (r : ℕ) : 0<window r := Nat.two_pow_pos _
lemma scale (r : ℕ) : window r≤2^periodLog r := le_rfl
lemma fit (r g : ℕ) : 64*(periodLog r+1)≤cut r g := by
  unfold periodLog cut
  nlinarith
lemma window_upper (r : ℕ) : Upper r 2 (window r) :=
  ⟨Nat.pow_le_pow_right (by decide) (by unfold periodLog; omega)⟩

lemma ambient (r : ℕ) : Fintype.card (Sym (points r))≤2^window r := by
  apply (perm_size _).trans
  unfold points window periodLog
  rw [← pow_mul,two_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

lemma population (r : ℕ) : Finset.univ.card (α:=Tests r)≤2^inputLog r := by
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,inputLog,pow_add,pow_two]
  exact Nat.mul_le_mul (ambient r) (ambient r)

lemma width_upper (r : ℕ) : Upper r 12 (width r) := by
  have p := window_upper r
  exact p.plus.mul ((p.plus.times 2).mul (p.add p).plus)

lemma width_pos (r : ℕ) : 0<width r := by unfold width trials batch; positivity

lemma next_size (r : ℕ) : Fintype.card (Next r)≤2^limit r := by
  rw [Fintype.card_fin]
  exact ((width_upper r).plus.mono (by decide : 13≤16)).out

def first (r : ℕ) : Next r := 0
def second (r : ℕ) : Next r := ⟨1,Nat.succ_lt_succ (width_pos r)⟩

lemma apart (r : ℕ) : first r≠second r :=
  fun e => absurd (congrArg Fin.val e) (by exact Nat.zero_ne_one)

end
end DFA.Assembly

/-! A short window of shifted differences generates every difference. -/
namespace DFA.NormalWords
noncomputable section
open Classical
variable {X G : Type} [Group G]

def entry (a : X → G) (x : X) (i : ℕ) (y : X) :=
  MulAut.conj (a x ^ i) (a y * (a x)⁻¹)

def window (a : X → G) (x : X) (n : ℕ) : Subgroup G :=
  Subgroup.closure {g | ∃ i < n, ∃ y, entry a x i y = g}

lemma entry_next (a : X → G) (x : X) (i : ℕ) (y : X) :
    MulAut.conj (a x) (entry a x i y) = entry a x (i+1) y := by
  unfold entry
  rw [pow_succ',map_mul MulAut.conj,MulAut.mul_apply]

lemma entry_mem (a : X → G) (x : X) {i n : ℕ} (hi : i < n) (y : X) :
    entry a x i y ∈ window a x n := by
  apply Subgroup.subset_closure
  exact ⟨i,hi,y,rfl⟩

lemma window_mono (a : X → G) (x : X) (n : ℕ) :
    window a x n ≤ window a x (n+1) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,hi,y,rfl⟩
  exact entry_mem _ _ (by omega) _

lemma window_sub (a : X → G) (x : X) (n : ℕ) :
    window a x n ≤ differences a x := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,_,y,rfl⟩
  exact normal_in_diff a x y (member ((group a).pow_mem (letter_mem _ _) i))

lemma shifted (a : X → G) (x : X) (n : ℕ) {g : G}
    (hg : g ∈ window a x n) : MulAut.conj (a x) g ∈ window a x (n+1) := by
  have incl : window a x n ≤ (window a x (n+1)).comap (MulAut.conj (a x)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,y,rfl⟩
    change MulAut.conj (a x) (entry a x i y) ∈ window a x (n+1)
    rw [entry_next]
    exact entry_mem _ _ (by omega) _
  exact incl hg

variable [Fintype G]

lemma window_complete (a : X → G) (x : X) (n : ℕ)
    (stop : window a x (n+1) ≤ window a x n) : differences a x ≤ window a x n := by
  have stable : a x ∈ (window a x n).normalizer :=
    forwards fun _ hg => stop (shifted a x n hg)
  have letters (y : X) : a y * (a x)⁻¹ ∈ window a x n := by
    apply stop
    simpa [entry] using entry_mem a x (Nat.zero_lt_succ n) y
  apply diff_min _ letters
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨y,rfl⟩
  have u := (window a x n).normalizer.mul_mem (Subgroup.le_normalizer (letters y)) stable
  simpa using u

lemma window_growth (a : X → G) (x : X) (n : ℕ) :
    differences a x ≤ window a x n ∨ 2^n ≤ size (window a x n) := by
  induction n with
  | zero => exact .inr (by rw [pow_zero]; exact size_pos _)
  | succ n ih =>
    by_cases done : window a x (n+1) ≤ window a x n
    · exact .inl ((window_complete _ _ _ done).trans (window_mono _ _ _))
    rcases ih with h|large
    · exact .inl (h.trans (window_mono _ _ _))
    have ex : ∃ g ∈ window a x (n+1), g ∉ window a x n := by
      by_contra! no
      exact done (fun g hg => no _ hg)
    obtain ⟨g,hg,no⟩ := ex
    right
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ large).trans (double (window_mono a x n) hg no)

/-- The length bound is uniform over all assignments. -/
theorem window_generates (a : X → G) (x : X) (R : ℕ) (hc : Fintype.card G ≤ 2^R) :
    window a x R = differences a x := by
  apply le_antisymm (window_sub _ _ _)
  rcases window_growth a x R with h|large
  · exact h
  intro g hg
  by_contra miss
  have h := (double (window_sub a x R) hg miss).trans ((size_le _).trans hc)
  have := size_pos (window a x R)
  omega

end
end DFA.NormalWords

/-! Power the first letter while preserving the group of differences.
The code contains every single replacement in the first R positions. -/
namespace DFA.NormalWords
noncomputable section
open Classical
variable {X G : Type} [Group G] {R n : ℕ}

def Label (x : X) (R : ℕ) := Option (Fin R × {y : X // y ≠ x})

def prepare (x : X) (R n : ℕ) : Label x R → List X
  | none => List.replicate n x
  | some (i,y) => List.replicate i.val x ++ y.val :: List.replicate (n-(i.val+1)) x

def first (x : X) (w : List X) := w.findIdx (fun y => !decide (y = x))

lemma first_const (x : X) (n : ℕ) : first x (List.replicate n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold first at *
    rw [List.replicate_succ,List.findIdx_cons]
    simp [ih]

lemma first_prepared (x : X) (n : ℕ) (i : Fin R) (y : {t : X // t ≠ x}) :
    first x (prepare x R n (some (i,y))) = i.val := by
  have h := first_const x i.val
  unfold first at *
  simp [prepare,List.findIdx_append,h,List.findIdx_cons,y.property]

lemma prepare_injective (x : X) (large : R ≤ n) : Function.Injective (prepare x R n) := by
  rintro (_|⟨i,y⟩) (_|⟨j,z⟩) eq
  · rfl
  · have he := congrArg (first x) eq
    rw [first_prepared] at he
    change first x (List.replicate n x) = j.val at he
    rw [first_const] at he
    omega
  · have he := congrArg (first x) eq
    rw [first_prepared] at he
    change i.val = first x (List.replicate n x) at he
    rw [first_const] at he
    omega
  · have he := congrArg (first x) eq
    rw [first_prepared,first_prepared] at he
    have ji : i = j := Fin.ext he
    subst j
    simp only [prepare] at eq
    have yz : y = z := Subtype.ext (List.cons.inj (List.append_cancel_left eq)).1
    rw [yz]

lemma prepare_length (x : X) (large : R ≤ n) (j : Label x R) :
    (prepare x R n j).length = n := by
  rcases j with _|⟨i,y⟩
  · simp [prepare]
  · simp only [prepare,List.length_append,List.length_replicate,List.length_cons]
    omega

lemma val_replicate (a : X → G) (x : X) (n : ℕ) :
    val a (List.replicate n x) = a x ^ n := by simp [val,List.prod_replicate]

lemma prepare_first (a : X → G) (x : X) (R n : ℕ) :
    val a (prepare x R n none) = a x ^ n := val_replicate _ _ _

lemma prepare_entry (a : X → G) (x : X) (large : R ≤ n) (i : Fin R)
    (y : {t : X // t ≠ x}) :
    val a (prepare x R n (some (i,y))) * (val a (prepare x R n none))⁻¹ =
      entry a x i.val y.val := by
  have he : (a x)^n = (a x)^i.val * a x * (a x)^(n-(i.val+1)) := by
    rw [← pow_succ, ← pow_add,Nat.add_sub_of_le (by omega : i.val+1 ≤ n)]
  rw [prepare_first, he]
  simp only [prepare,val_append,val_cons,val_replicate,entry,MulAut.conj_apply,
    mul_inv_rev,mul_assoc,mul_inv_cancel_left]

variable [Fintype G]

theorem prepare_preserves (a : X → G) (x : X) (hc : Fintype.card G ≤ 2^R)
    (large : R ≤ n) :
    differences (val a ∘ prepare x R n) none = differences a x := by
  refine le_antisymm (diff_shrinks _ _ _ _ ?_) ?_
  · exact fun j => (prepare_length x large j).trans (prepare_length _ large _).symm
  rw [← window_generates a x R hc]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,hi,y,rfl⟩
  by_cases he : y = x
  · rw [he,entry,mul_inv_cancel,map_one]
    exact (differences _ _).one_mem
  · let j : Fin R := ⟨i,hi⟩
    let v : {t : X // t ≠ x} := ⟨y,he⟩
    rw [← prepare_entry a x large j v]
    exact diff_letter _ _ (some (j,v))

end
end DFA.NormalWords

/-! Removing small primes. The same product works for every permutation
in every degree at most k. Its length is at most k^B. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical Equiv
variable {k p B R : ℕ}

def smallPrimes (B : ℕ) := ((range (B+1)).erase 0).filter Nat.Prime
def strip (k B : ℕ) := ∏ p ∈ smallPrimes B, p ^ Nat.log p k

lemma small_prime {p B : ℕ} : p ∈ smallPrimes B ↔ p.Prime ∧ p ≤ B := by
  simp only [smallPrimes,mem_filter,mem_erase,mem_range]
  exact ⟨fun h => ⟨h.2,by omega⟩, fun h => ⟨⟨h.1.ne_zero,by omega⟩,h.1⟩⟩

lemma strip_pos (k B : ℕ) : 0 < strip k B :=
  prod_pos fun _ h => pow_pos (small_prime.mp h).1.pos _

lemma strip_le (hk : 0 < k) (B : ℕ) : strip k B ≤ k^B := by
  have card : (smallPrimes B).card ≤ B := by
    apply (card_filter_le _ _).trans
    simp
  calc
    _ ≤ ∏ _i ∈ smallPrimes B, k :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.pow_log_le_self i hk.ne'
    _ = k^(smallPrimes B).card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hk card

lemma lcm_bound (s : Multiset ℕ) (hp : p.Prime) (hk : 0 < k)
    (h : ∀ x ∈ s, 0 < x ∧ x ≤ k) :
    s.lcm.factorization p ≤ Nat.log p k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    obtain ⟨pos,bound⟩ := h x (Multiset.mem_cons_self _ _)
    have prev (t : ℕ) (ht : t ∈ s) := h t (Multiset.mem_cons_of_mem ht)
    have hs : s.lcm ≠ 0 := by
      rw [Ne,Multiset.lcm_eq_zero_iff]
      intro hz
      exact (lt_irrefl _) (prev 0 hz).1
    have hx : x.factorization p ≤ Nat.log p k := by
      apply (Nat.pow_le_iff_le_log hp.one_lt hk.ne').mp
      exact (Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr le_rfl)).trans bound
    rw [Multiset.lcm_cons]
    change (x.lcm s.lcm).factorization p ≤ _
    rw [Nat.factorization_lcm pos.ne' hs,Finsupp.sup_apply]
    exact sup_le hx (ih prev)

variable {E X : Type} [Fintype E]

lemma permutation_bound (s : Equiv.Perm E) (hp : p.Prime) (hk : 0 < k)
    (he : Fintype.card E ≤ k) : (orderOf s).factorization p ≤ Nat.log p k := by
  rw [← Perm.lcm_cycleType s]
  apply lcm_bound _ hp hk
  intro x hx
  have lo := Perm.two_le_of_mem_cycleType hx
  exact ⟨by omega,(Perm.le_card_support_of_mem_cycleType hx).trans
    ((card_le_univ _).trans he)⟩

theorem strip_prime (s : Equiv.Perm E) (hp : p.Prime) (hB : p ≤ B)
    (hk : 0 < k) (he : Fintype.card E ≤ k) : ¬ p ∣ orderOf (s ^ strip k B) := by
  have hdiv : p^(Nat.log p k) ∣ strip k B :=
    dvd_prod_of_mem (fun q => q ^ Nat.log q k) (small_prime.mpr ⟨hp,hB⟩)
  have hn := (strip_pos k B).ne'
  have hv := (permutation_bound s hp hk he).trans ((hp.pow_dvd_iff_le_factorization hn).mp hdiv)
  rw [hp.dvd_iff_one_le_factorization (orderOf_pos _).ne',orderOf_pow,
    Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd (orderOf_pos s).ne' hn,
    Finsupp.tsub_apply,Finsupp.inf_apply,inf_eq_left.mpr hv]
  simp

theorem preparation (a : X → Equiv.Perm E) (x : X) (hk : 0 < k)
    (he : Fintype.card E ≤ k) (hc : Fintype.card (Equiv.Perm E) ≤ 2^R) (B : ℕ) :
    let C := prepare x R (R*strip k B)
    Function.Injective C ∧ (∀ j, (C j).length = R*strip k B) ∧
      R*strip k B ≤ R*k^B ∧ differences (val a ∘ C) none = differences a x ∧
      ∀ p ≤ B, Nat.Prime p → ¬ p ∣ orderOf (val a (C none)) := by
  have lr := Nat.le_mul_of_pos_right R (strip_pos k B)
  refine ⟨prepare_injective _ lr,prepare_length _ lr,
    Nat.mul_le_mul_left R (strip_le hk _), prepare_preserves _ _ hc lr,?_⟩
  intro p hB hp
  rw [prepare_first,Nat.mul_comm R,pow_mul]
  exact fun h => strip_prime (a x) hp hB hk he (h.trans (orderOf_pow_dvd R))

end
end DFA.NormalWords

/-! Cost of the walk and of stripping small primes. These bounds
are independent of the comparison used and of the current stage. -/
namespace DFA.Assembly
noncomputable section
open Bounds NormalWords
variable {r m n u : ℕ}

def walkFee (r u : ℕ) := 150*(r+1)+u
def prepFee (r g : ℕ) := 200*(r+1)*(r+1+g^2)
def surcharge (r g : ℕ) := 200*(r+1)*g^2
def fee (r u : ℕ) := 1000*(r+1)^2+u

lemma walk_upper (size : m≤2^wide r) : Upper r 112 (budget m (window r)) := by
  have d := ((window_upper r).plus.pow 2).times 16
  have a : Upper r 32 m := ⟨size⟩
  exact (((d.pow 2).times 32).mul a.plus).mul (window_upper r).plus

lemma walk_cost (size : m≤2^wide r) (pair : n≤2^u) :
    width r*(budget m (window r)+n) ≤ 2^walkFee r u := by
  have left := (walk_upper size).out.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ u))
  have right := pair.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left _ (112*(r+1))))
  apply (Nat.mul_le_mul (width_upper r).out (Nat.add_le_add left right)).trans
  rw [← mul_two,← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold walkFee; omega)

lemma prep_cost (r g : ℕ) : window r * strip (points r) (cut r g) ≤ 2^prepFee r g := by
  apply (Nat.mul_le_mul_left _ (strip_le (Nat.two_pow_pos r) (cut r g))).trans
  unfold window
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold periodLog cut prepFee
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (g^2),Nat.zero_le (r*g^2)]

lemma fee_sum (r g u : ℕ) : prepFee r g+walkFee r u ≤ fee r (u+surcharge r g) := by
  unfold prepFee walkFee fee surcharge
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (r^3)]

lemma ab_cost (r : ℕ) : (points r)^7+1 ≤ 2^(8*(r+1)) :=
  (((Upper.initial (le_refl (2^r))).pow 7).plus).out

lemma ab_fee (r : ℕ) : walkFee r (8*(r+1)) ≤ fee r 0 := by
  unfold walkFee fee
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (r^3)]

end
end DFA.Assembly

/-! Package a fixed cost and a promised effect on groups. Both
quantify over assignments after the choice of the new code. -/
namespace DFA.Assembly
noncomputable section
open Descent NormalWords
variable {r u v : ℕ}

abbrev State (r : ℕ) := Code (limit r)
abbrev Sub (r : ℕ) := Subgroup (Sym (points r))
abbrev Effect (r : ℕ) := Sub r → Sub r → Prop

def Achieve (C : State r) (u : ℕ) (Q : Effect r) :=
  ∃ D : State r, C.Within D u ∧
    ∀ z : Tests r, Below (C.diff z) (D.diff z) ∧ Q (C.diff z) (D.diff z)

variable {C : State r} {Q T V : Effect r}

lemma Achieve.weaken (h : Achieve C u Q) (le : u≤v) : Achieve C v Q := by
  obtain ⟨D,b,h⟩ := h
  exact ⟨D,b.mono le,h⟩

lemma Achieve.next (h : Achieve C u Q) (e : ∀ D, Achieve D v T)
    (combine : ∀ A B D : Sub r, Below A B → Below B D → Q A B → T B D → V A D) :
    Achieve C (u+v) V := by
  obtain ⟨B,size,ok⟩ := h
  obtain ⟨D,price,good⟩ := e B
  refine ⟨D,size.trans price,?_⟩
  intro z
  obtain ⟨s,p⟩ := ok z
  obtain ⟨t,q⟩ := good z
  exact ⟨s.trans t,combine _ _ _ s t p q⟩

lemma Achieve.implies (h : Achieve C u Q)
    (rel : ∀ A B, Below A B → Q A B → T A B) : Achieve C u T := by
  obtain ⟨D,b,h⟩ := h
  exact ⟨D,b,fun z => ⟨(h z).1,rel _ _ (h z).1 (h z).2⟩⟩

lemma Achieve.id (C : State r) (Q : Effect r) (h : ∀ A, Q A A) : Achieve C 0 Q :=
  ⟨C,C.within_self,fun _ => ⟨.same,h _⟩⟩

end
end DFA.Assembly

/-! Letter preparation on the whole binary input family, keeping
the current group of differences exactly. -/
namespace DFA.Assembly
noncomputable section
open Classical NormalWords Phases Descent Bounds
variable {X : Type} {r : ℕ}

local instance labelFinite [Fintype X] (x : X) (R : ℕ) : Fintype (Label x R) := by
  unfold Label
  infer_instance

lemma label_size [Fintype X] (x : X) (h : Fintype.card X≤2^limit r) :
    Fintype.card (Label x (window r)) ≤ 2^wide r := by
  have sub : Upper r 16 (Fintype.card {y : X // y≠x}) :=
    ⟨(Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h⟩
  unfold Label labelFinite
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact (((window_upper r).mul sub).plus.mono (by decide : 19≤32)).out

def Ready (r g : ℕ) (D : Code (wide r)) :=
  ∀ z : Tests r, Rough (cut r g) (orderOf (D.read z D.x))

lemma base_value {G : Type} [Group G] {l m : ℕ} (C : Code l) [Fintype X]
    (small : Fintype.card X≤2^m) (x y : X) (ne : x≠y) (w : X → List C.X) (inj : Function.Injective w)
    (same : ∀ j, (w j).length=(w x).length) (z : Bool → G) :
    let D := C.advance small x y ne w inj same
    D.read z D.x=val (C.read z) (w x) := C.written_value z (w x)

lemma same_card {Y : Type} (a b : Fintype Y) (n : ℕ) (h : @Fintype.card Y a ≤ n) :
    @Fintype.card Y b ≤ n := by rw [Subsingleton.elim b a]; exact h

lemma ambient_any (r : ℕ) (f : Fintype (Sym (points r))) :
    @Fintype.card (Sym (points r)) f ≤ 2^window r := by
  exact same_card _ f _ (ambient r)

theorem warm (g : ℕ) (C : Code (limit r)) :
    ∃ D : Code (wide r), C.Within D (prepFee r g) ∧ Ready r g D ∧
      ∀ z : Tests r, D.diff z=C.diff z := by
  let x : Label C.x (window r) := none
  let y : Label C.x (window r) := some (⟨0,pos r⟩,⟨C.y,C.ne.symm⟩)
  have ne : x≠y := by simp [x,y]
  let n := window r * strip (points r) (cut r g)
  have large : window r≤n := Nat.le_mul_of_pos_right _ (strip_pos _ _)
  let w := prepare C.x (window r) n
  have inj := prepare_injective C.x large
  have same (j) : (w j).length=(w x).length :=
    (prepare_length C.x large j).trans (prepare_length C.x large x).symm
  have size := label_size C.x C.small
  refine ⟨C.advance size x y ne w inj same,
    C.advance_fee size x y ne w inj same ((prepare_length C.x large x).trans_le (prep_cost r g)),?_,?_⟩
  · intro z
    rw [base_value]
    have prep := preparation (C.read z) C.x (Nat.two_pow_pos r)
      (by rw [Fintype.card_fin]; exact le_rfl) (ambient_any r _) (cut r g)
    exact prep.2.2.2.2
  intro z
  rw [Code.advance_diff]
  exact prepare_preserves (C.read z) C.x (ambient r) large

end
end DFA.Assembly
