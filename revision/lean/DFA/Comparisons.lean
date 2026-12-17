import DFA.SimpleRounds
import DFA.GroupInputs
import DFA.Recognition
import DFA.Phases

/-!
# Natural and bounded comparisons at one scale
-/

/-! Bit length used at a single scale. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent Phases

def modelLog (r g : ℕ) := orderLimit r g

end
end DFA.Assembly

/-! An arbitrary automorphism transports all valid names and their
images, with no use of the classification of automorphism groups. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} [Fintype E] [DecidableEq E]
  (π : MulAut ↥(alternatingGroup E))

lemma all_entries (π : MulAut ↥(alternatingGroup E)) :
    cycles E ⊆ Set.range π := fun z _ => π.surjective z

lemma all_original : cycles E ⊆ Set.range (id : ↥(alternatingGroup E) → _) :=
  fun z _ => ⟨z,rfl⟩

lemma triples_preserved (large : 9≤Fintype.card E) (t : alternatingGroup E) :
    π t∈cycles E ↔ t∈cycles E := by
  have big : 8≤Fintype.card E := by omega
  rw [recognize big (all_entries π),recognize big all_original]
  simp only [Test,ne_eq,Short,probe,id_eq,← map_inv,← map_mul,← map_pow,
    map_eq_one_iff _ π.injective]

lemma apart_preserved (x y : alternatingGroup E) :
    Apart (π x) (π y) ↔ Apart x y := by
  simp only [Apart,← map_mul,← map_inv,ne_eq,π.injective.eq_iff]

lemma touch_preserved (large : 9≤Fintype.card E) (p : (alternatingGroup E) × (alternatingGroup E))
    (t : alternatingGroup E) : Touch π p t ↔ Touch id p t := by
  simp only [Touch,triples_preserved π large,apart_preserved,id_eq]

lemma acts_preserved (large : 9≤Fintype.card E) (g : alternatingGroup E)
    (p q : (alternatingGroup E) × (alternatingGroup E)) :
    Acts π (π g) p q ↔ Acts id g p q := by
  simp only [Acts,← map_inv,← map_mul,touch_preserved π large,apart_preserved,id_eq]

lemma valid_preserved (large : 9≤Fintype.card E) (p : (alternatingGroup E) × (alternatingGroup E)) :
    Valid π p ↔ Valid id p := by
  have e := acts_preserved π large 1 p p
  rw [map_one] at e
  simp only [Valid,Wide,triples_preserved π large,touch_preserved π large,e,id_eq]

end
end DFA.Recognition

/-! Reconstruct an implementing permutation and discharge the
outer condition in natural degree. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Alt Phases
variable {E : Type} [Fintype E] [DecidableEq E]

theorem implementation (large : 9≤Fintype.card E) (π : MulAut ↥(alternatingGroup E)) :
    ∃ b : Perm E, ∀ g, (π g).val = b*g.val*b⁻¹ := by
  choose p hp using any_point large all_original
  have ok (x) : Valid π (p x) :=
    (valid_preserved π large _).mpr ((valid_iff large all_original).mpr ⟨x,hp x⟩)
  choose b hb using fun x => (valid_iff large (all_entries π)).mp (ok x)
  have line (g : alternatingGroup E) (x y : E) :
      (π g).val (b x)=b y ↔ g.val x=y :=
    ((action large (all_entries π) (hb x) (hb y)).symm.trans
      (acts_preserved π large g (p x) (p y))).trans (action large all_original (hp x) (hp y))
  have inj : Function.Injective b := by
    intro x y h
    exact (line 1 x y).mp (by rw [map_one]; exact h)
  let τ : Perm E := Equiv.ofBijective b (Finite.injective_iff_bijective.mp inj)
  refine ⟨τ,?_⟩
  intro g
  apply Perm.ext
  intro z
  obtain ⟨x,rfl⟩ := τ.surjective z
  rw [mul_apply,mul_apply,inv_apply_self]
  exact (line g x _).mpr rfl

theorem square_inner (large : 9≤Fintype.card E) (π : MulAut ↥(alternatingGroup E)) :
    π^2 ∈ MulAut.conj.range := by
  obtain ⟨b,h⟩ := implementation large π
  let t : alternatingGroup E := ⟨b*b,mem_alternatingGroup.mpr (by rw [map_mul,Int.units_mul_self])⟩
  refine ⟨t,?_⟩
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [MulAut.conj_apply,pow_two,MulAut.mul_apply,h,h]
  change b*b*g.val*(b*b)⁻¹=_
  simp only [mul_inv_rev,mul_assoc]

theorem natural_outer (large : 9≤Fintype.card E) {B : ℕ} (cut : 2≤B) :
    SmallOuter ↥(alternatingGroup E) B := by
  constructor
  intro π rough
  have odd := Nat.two_dvd_ne_zero.mp (rough 2 cut Nat.prime_two)
  have h := MulAut.conj.range.pow_mem (square_inner large π) (orderOf π/2+1)
  rw [← pow_mul,show 2*(orderOf π/2+1)=orderOf π+1 by omega,
    pow_succ,pow_orderOf_eq_one,one_mul] at h
  exact h

end
end DFA.Recognition

/-! The natural comparison. The extra four bits of degree merely
ensure a nonempty model list even at the smallest scale. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent Phases Alt Bounds
variable {c r g : ℕ}

def CubeBound (c : ℕ) := ∀ a : ℕ, Stream.Diameters (2^a) (c*(a+1)^3)
def startLog (c g : ℕ) := c*(g+4+1)^3
def naturalFee (c r g : ℕ) := fee r (Stream.altCost (wide r) (startLog c g))

theorem natural_step (diam : CubeBound c) (cap : g≤2*(r+1)) (C : State r) :
    Achieve C (naturalFee c r g) (fun A B => Descent.Natural A B g) := by
  let k := 2^(g+4)
  have low : 10≤k := (by decide : 10≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have high : k≤2^wide r := Nat.pow_le_pow_right (by decide) (by unfold wide; omega)
  have enoughPoints (i : Degree k) : 10≤Fintype.card (Fin i.val.val) := by
    rw [Fintype.card_fin]; exact i.property
  letI simple (i : Degree k) : IsSimpleGroup (Stream.Natural k i) :=
    alt_simple ((by decide : 8≤10).trans (enoughPoints i))
  have nonab (i : Degree k) : Sampling.Nonabelian (Stream.Natural k i) :=
    alt_nonab ((by decide : 4≤10).trans (enoughPoints i))
  have outer (i : Degree k) : SmallOuter (Stream.Natural k i) (cut r 0) :=
    Recognition.natural_outer ((by decide : 9≤10).trans (enoughPoints i))
      (by have := fit r 0; omega)
  have p : periodLog r≤wide r := by unfold periodLog wide; omega
  have masks : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X (Stream.Natural k) (window r) (cut r 0)
        (Stream.altCost (wide r) (startLog c g)) :=
    fun _ _ letters => Stream.natural_mask (pos r) (scale r) (fit r 0) p letters low high (diam (g+4))
  have step := simple_round 0 C nonab outer masks
  simp only [surcharge,zero_pow (by decide : 2≠0),mul_zero,add_zero] at step
  apply step.implies
  intro A B _ all d lo up
  have hd : d≤k := up.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact all ⟨⟨d,Nat.lt_succ_of_le hd⟩,lo⟩

def levelFee (a r g : ℕ) := naturalFee a r g + fee r 0

end
end DFA.Assembly

/-! The abelian step is followed by the two comparisons at each
eligible scale. Their costs add in the logarithm. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent Finset
variable {c a r t n i : ℕ}

lemma height_le (r : ℕ) : height r ≤ Nat.log 2 (r+1)+1 :=
  (Nat.le_pow_iff_clog_le (by decide)).mp (Nat.lt_pow_succ_log_self (by decide) _).le

lemma eligible (h : i≤height r) : 2^i ≤ 2*(r+1) := by
  apply (Nat.pow_le_pow_right (by decide : 0<2) (h.trans (height_le _))).trans
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))

structure Through (r t n : ℕ) (A B : Sub r) : Prop where
  ab : Abelian A B
  level : ∀ i<n, 2^i ∣ (t+1) → Level A B r (2^i)

end
end DFA.Assembly

/-! One comparison at each level. The bounded-order comparison
uses only an upper bound on the size of an outer group. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent Phases
variable {r g a : ℕ}

/-- The nonabelian simple groups that occur have few different orders.
The proof from the order formulas is downstream of the classification tables. -/
def OrderList : Prop :=
  ∀ r b, b≤68*(r+1)^2 →
    ∃ S : Finset ℕ, S.card ≤ 2^Uniform.orderBits (periodLog r) ∧
      ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T], Sampling.Nonabelian T →
        Fintype.card T≤2^b → Fintype.card T ∣ Nat.factorial (points r) →
          Fintype.card T ∈ S

abbrev Eligible (r b : ℕ) := {i : Uniform.Index b //
  Fintype.card (Uniform.GroupAt i) ∣ Nat.factorial (points r)}
abbrev Model {b : ℕ} (i : Eligible r b) := Uniform.GroupAt i.val

lemma captured {b : ℕ} {A B : Sub r} (ok : ∀ i : Eligible r b, Peels A B (Model i)) :
    Bounded A B b := by
  intro T _ fin _ ha sz f chain
  rcases chain.dichotomy with triv|onto
  · exact fun x _ => triv x
  obtain ⟨i,⟨e⟩⟩ := Uniform.capture ha sz
  have dvd := A.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,
    Fintype.card_fin,factor_size f onto] at dvd
  have small : Fintype.card (Uniform.GroupAt i) ∣ Nat.factorial (points r) := by
    rw [Fintype.card_congr e.toEquiv]
    exact dvd_trans (dvd_mul_right _ _) dvd
  exact (ok ⟨i,small⟩).copy e f chain

def listPrice (r g : ℕ) := Uniform.maskPrice (periodLog r) (modelLog r g) + surcharge r g

theorem uniform_step [Fact Linear.TwoClasses] [Fact OrderList] (out : OuterBound)
    (cap : g≤2*(r+1)) (C : State r) :
    Achieve C (fee r (listPrice r g)) (fun A B => Bounded A B (modelLog r g)) := by
  have b : modelLog r g ≤ 68*(r+1)^2 := by
    unfold modelLog orderLimit
    nlinarith [Nat.pow_le_pow_left cap 2]
  have w : wide r ≤ modelLog r g := by unfold modelLog orderLimit wide; omega
  have p : periodLog r≤wide r := by unfold periodLog wide; omega
  let I := Eligible r (modelLog r g)
  let F := fun i : I => Model i
  have outer (i : I) : SmallOuter (F i) (cut r g) := by
    obtain ⟨O,_,_,size,π,h⟩ := out _ i.val.nonab _ i.val.size
    refine small_outer π (size.trans ?_) h
    unfold cut modelLog orderLimit
    omega
  have few : Uniform.FewOrders F (Uniform.orderBits (periodLog r)) := by
    obtain ⟨S,h,ok⟩ := (Fact.out : OrderList) r _ b
    exact ⟨S,h,fun i => ok _ i.val.nonab i.val.size i.property⟩
  have masks : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (window r) (cut r g)
        (Uniform.maskPrice (periodLog r) (modelLog r g)) :=
    fun _ _ letters => Uniform.comparison (G:=F) (pos r) (scale r) (fit r g) (p.trans w)
      (letters.trans (Nat.pow_le_pow_right (by decide) w))
      (fun i => i.val.size) (fun i => i.val.nonab) few
  apply (simple_round (F:=F) g C (fun i => i.val.nonab) outer masks).implies
  exact fun _ _ _ h => captured h

theorem uniform_both [Fact Linear.TwoClasses] [Fact OrderList]
    (out : OuterBound) (diam : CubeBound a) (cap : g≤2*(r+1)) (C : State r) :
    Achieve C (levelFee a r g + listPrice r g) (fun A B => Level A B r g) := by
  unfold levelFee
  rw [Nat.add_assoc]
  have step (D : State r) : Achieve D (fee r 0+listPrice r g)
      (fun A B => Bounded A B (modelLog r g)) := by
    apply (uniform_step out cap D).weaken
    unfold fee
    omega
  apply (natural_step diam cap C).next step
  intro H U V first last nat bound
  constructor
  · exact fun d lo up => (nat d lo up).later last.le
  exact fun S _ _ _ ha h => (bound S ha h).earlier first last.le

end
end DFA.Assembly
