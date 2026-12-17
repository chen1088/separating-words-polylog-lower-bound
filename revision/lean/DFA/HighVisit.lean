import DFA.RangePrices

/-!
# The last visits from single-group row bounds

Use one representative for each populated entry. In particular
attempts at inverting a letter are charged according to the field
and dimension ranges of this visit. The proof also handles an empty
list of models.
-/
namespace DFA.Revision
noncomputable section
open Classical Verification Sampling Assembly Bounds Phases

def RowEstimates (P : Feature) (c j : ℕ) :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T], Nonabelian T →
    ∀ q d, P T q d → ∀ a, rowAmount c j (weight q d) ≤ a → Nonempty (Deep.RowData T a)

def Seeded (P : Feature) :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T], ∀ q d, P T q d → Seeds T

namespace High
variable {P : Feature} {r g t c j : ℕ} (E : Registry P)

abbrev Address (g t : ℕ) := Σ q : Fin (2^(2048*t)+1), Fin (10*g+1) × Mark q.val

lemma count (a : Range r g t) : Fintype.card (Address g t) ≤ 2^typeCap r t := by
  have up : r+1≤2^gain r := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have h := a.high
  have i : 2^(2048*t)+1≤2*2^(2048*t) := by have := Nat.one_le_two_pow (n:=2048*t); omega
  have l : 10*g+1≤21*2^gain r := by omega
  let U := 2^(2048*t)
  rw [Fintype.card_sigma]
  apply le_trans (b:=∑ _ : Fin (2^(2048*t)+1), 21*2^gain r*(16*U^4))
  · apply Finset.sum_le_sum
    intro q _
    simp only [Mark,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul]
    apply Nat.mul_le_mul l
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_of_lt_succ q.isLt) 4)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    typeCap,pow_add,pow_add,show 10240*t=2048*t*5 by omega,pow_mul 2 (2048*t) 5]
  apply (Nat.mul_le_mul_right _ i).trans
  change 2*U*(21*2^gain r*(16*U^4))≤U^5*2^gain r*2^16
  have e (x y : ℕ) : 2*x*(21*y*(16*x^4))=x^5*y*(2*21*16) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (by decide)

structure Entry (r : ℕ) (s : Address g t) where
  T : Type
  [group : Group T]
  [finite : Fintype T]
  [simple : IsSimpleGroup T]
  na : Nonabelian T
  cap : Fintype.card T≤2^groupBits r g
  small : weight s.1.val s.2.1.val ≤ 48*g
  profile : P T s.1.val s.2.1.val
  stamp : E.tag T s.1.val s.2.1.val s.2.2

attribute [instance] Entry.group Entry.finite Entry.simple

abbrev Valid (r g t : ℕ) := {s : Address g t // Nonempty (Entry E r s)}
def pick (i : Valid E r g t) := choice i.property
abbrev model (i : Valid E r g t) := (pick E i).T

theorem cover (a : Range r g t) (T : Type) [Group T] [Fintype T] [IsSimpleGroup T]
    (na : Nonabelian T) (h : Hard r g t T) :
    ∃ i : Valid E r g t, Nonempty (model E i ≃* T) := by
  obtain ⟨cap,q,d,k,l,m,u,p,y⟩ := qualifying E a na h
  let s : Address g t := ⟨⟨q,Nat.lt_succ_of_le l⟩,⟨d,Nat.lt_succ_of_le m⟩,k⟩
  let i : Valid E r g t := ⟨s,⟨⟨T,na,cap,u,p,y⟩⟩⟩
  exact ⟨i,E.unique _ T q d k (pick E i).stamp y⟩

include E in
lemma visit (seed : Seeded P) (out : OuterBound)
    (rows : RowEstimates P c j) (a : Range r g t) (C : State r) :
    Achieve C ((51200+150+compareRate c j)*price r g t) (Last r g t) := by
  let I := Valid E r g t
  let F := fun i : I => model E i
  have few : Fintype.card I≤2^typeCap r t :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans (count a)
  have na (i : I) : Nonabelian (F i) := (pick E i).na
  have size (i : I) : Fintype.card (F i)≤2^groupBits r g := (pick E i).cap
  have data (i : I) : Nonempty (Deep.RowData (F i) (rowCap c j r g t)) :=
    rows _ (na i) _ _ (pick E i).profile _ (row_bound a (pick E i).small _ _)
  have outer (i : I) : SmallOuter (F i) (Assembly.cut r (8*g)) := by
    obtain ⟨O,_,_,l,p,h⟩ := out _ (na i) _ (size i)
    exact small_outer p (l.trans (cut_low _ _)) h
  have cap := group_low r g
  have le : periodLog r ≤ wide r := by unfold periodLog wide; omega
  have mask : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (Assembly.window r) (Assembly.cut r (8*g))
        (Reading.cost (periodLog r) (rowCap c j r g t) (groupBits r g) (typeCap r t)) :=
    fun _ _ letters => Reading.mask (fun i => seed _ _ _ (pick E i).profile) few data na size
      (letters.trans (Nat.pow_le_pow_right (by decide) cap)) (type_low a) (row_low _ _ _ _ _)
      (le.trans cap) (pos r) (Assembly.scale r) (fit r _)
  have l := simple_round (8*g) C na outer mask
  apply Achieve.weaken (l.implies (T:=Last r g t) ?_)
  · unfold walkFee
    rw [Nat.add_mul,Nat.add_mul]
    have base := prepare_high a
    have m := Nat.mul_le_mul_left 150 (round_price r g t)
    have := mask_bound a c j
    omega
  intro A B _ all T _ _ _ ne hard
  obtain ⟨i,⟨e⟩⟩ := cover E a T ne hard
  exact (all i).copy e

include E in
theorem comparison (seed : Seeded P) (out : OuterBound)
    (rows : RowEstimates P c j) : HighComparison :=
  ⟨51200+150+compareRate c j,512,128,le_rfl,le_rfl,
    fun _ _ _ _ _ a C => visit E seed out rows a C⟩

include E in
theorem shorter (seed : Seeded P)
    (length : Descent.CoarseLength) (rows : RowEstimates P c j) : Short hS := by
  exact from_high E.tables length (comparison E seed (Reference.outer_of_kohl
    (Cubic.kohl E.tables.blocks)) rows)

end High
end
end DFA.Revision
