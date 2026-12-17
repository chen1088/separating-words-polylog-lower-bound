import DFA.WindowLabels
import DFA.ResilientTree

/-!
# The family carried by a node of the period tree

The representative of a group and the period specify a case. A tree
key only records the period and order rank, and can represent many
cases. In particular a section of strictly smaller order always goes
to a strictly smaller rank, even if its period is unchanged.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient Finset Phases

structure Config (D r E : ℕ) : Prop where
  cap : D.factorial ≤ 2^E
  degree : D≤r
  exponent : E≤r
  outer : Assembly.OuterBound

def cutoff (r : ℕ) := 64*(r+1)
abbrev Period (r : ℕ) := ↥(candidates (2^r) (cutoff r))
abbrev Case (D r : ℕ) := Index D × Period r

variable {D r E : ℕ}

lemma Config.rigid (c : Config D r E) {i : Index D} (a : Active (Model i)) :
    Rigid (cutoff r) (Model i) :=
  Deep.rigid c.outer a ((model_section i).size c.cap) (model_section i).dvd
    (by unfold cutoff; have := c.exponent; omega)
    (by unfold cutoff; have := c.degree; omega)

lemma period_count (r : ℕ) : Fintype.card (Period r) ≤ 2^r := by
  rw [Fintype.card_coe]
  exact (all_valid (Nat.two_pow_pos _) le_rfl (le_refl (cutoff r))).card

lemma case_count (c : Config D r E) : Fintype.card (Case D r) ≤ 2^(E*E+E*E+r) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (model_count c.cap) (period_count r)

namespace Case
variable (t : Case D r)
abbrev G := Model t.1
abbrev N := monolith t.G
abbrev h := t.2.val
abbrev Vector := Fin t.h → t.N
def key : Key := (t.h,rank t.G)
def maximal (P : Finset Key) := t.key∈P ∧ ¬stays P t.key
def selected (P : Finset Key) := t.maximal P ∧ Active t.G

lemma pos : 0<t.h := (candidate.mp t.2.property).1
lemma small : t.h≤2^r := (candidate.mp t.2.property).2.1
lemma rough : Rough (cutoff r) t.h := (candidate.mp t.2.property).2.2
lemma section_of : Section D t.G := model_section _

structure Shows (a : ℕ → t.G) : Prop where
  exact_period : Exact a t.h
  full : Stream.Full a
  canonical : Active t.G → Canon a t.h

lemma same {s : Case D r} (m : s.1=t.1) (n : s.h=t.h) : s=t := Prod.ext m (Subtype.ext n)

end Case

abbrev Task (D r : ℕ) := ∀ t : Case D r, t.Vector
def Legal (P : Finset Key) (W : Task D r) :=
  ∀ t, ¬ t.selected P → W t=1

variable {P : Finset Key} {t s : Case D r}

lemma cross_rank (m : t.maximal P) (hs : s.key∈P)
    (b : rank t.G < rank s.G) : ¬t.h∣s.h :=
  fun d => m.2 ⟨_,hs,d,b⟩

def Closed (P : Finset Key) :=
  ∀ x∈P, ∀ y : Key, below y x → y∈P

lemma Closed.go {S : Finset ℕ} (cl : Closed P) : Closed (Resilient.go P S) := by
  intro x hx y hy
  have a := inside hx
  exact goes.mpr ⟨cl _ a _ hy,.inr ⟨_,a,hy⟩⟩

lemma retained {S : Finset ℕ} (m : t.maximal P) (h : t.h∈S) :
    t.maximal (go P S) := by
  refine ⟨goes.mpr ⟨m.1,.inl h⟩,?_⟩
  rintro ⟨x,hx,e⟩
  exact m.2 ⟨x,inside hx,e⟩

def root (r E : ℕ) :=
  candidates (2^r) (cutoff r) ×ˢ range (E+1)

lemma root_valid (r E : ℕ) : Valid r E (root r E) := by
  refine ⟨fun _ a => Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp a).2),
    fun _ a => (candidate.mp (mem_product.mp a).1).1,
    fun _ a => (candidate.mp (mem_product.mp a).1).2.1,
    fun _ a => (candidate.mp (mem_product.mp a).1).2.2⟩

lemma root_closed (r E : ℕ) : Closed (root r E) := by
  intro x hx y hy
  obtain ⟨p,h⟩ := mem_product.mp hx
  obtain ⟨lo,hi,rough⟩ := candidate.mp p
  exact mem_product.mpr ⟨candidate.mpr ⟨Nat.pos_of_dvd_of_pos hy.1 lo,
    (Nat.le_of_dvd lo hy.1).trans hi,rough.of_dvd hy.1⟩,mem_range.mpr (hy.2.trans (mem_range.mp h))⟩

lemma all_keys (c : Config D r E) (s : Case D r) : s.key ∈ root r E :=
  mem_product.mpr ⟨s.2.property,mem_range.mpr (Nat.lt_succ_of_le (rank_le (s.section_of.size c.cap)))⟩

end
end DFA.Deep
