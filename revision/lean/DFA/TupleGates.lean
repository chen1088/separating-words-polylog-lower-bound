import DFA.TupleSeparation

/-!
# Reading the letters once a generating subtuple is fixed

A candidate consists of positions and a proposed list of labels.
The first attached candidate is selected *in the winning labels*.
Consequently the first-candidate test needs equality gates only.
-/
namespace DFA.Deep
noncomputable section
open Classical Function NormalWords Inverting Selector Finset

variable {X G : Type} [Group G] {D E d b : ℕ} {i j : Index D}

abbrev Candidate (i : Index D) (X : Type) (E : ℕ) :=
  (Fin E → X) × {z : Fin E → Model i // Stream.Full z}

def Letter (P : (X → G) → Prop) := ∃ x z, P=(fun a => a x=z)
omit [Group G] in
lemma letter (x : X) (z : G) : Depth Letter 0 (fun a : X → G => a x=z) :=
  .atom ⟨x,z,rfl⟩

lemma free_labels {z : X → G} (h : Stream.Full z) {e : MulAut G} (k : e ∘ z=z) :
    e=1 := by
  apply MulEquiv.toMonoidHom_injective
  exact same_on_full h fun x => congrFun k x

namespace Candidate
variable (c : Candidate i X E)

def attached (a : X → Model i) := a ∘ c.1 = c.2.val
def ban : Ban D X := fun j a => fails i c.2.val j (a ∘ c.1)
def first [Fintype X] (a : X → Model i) :=
  c.attached a ∧ ∀ v∈Stream.earlier c, ¬attached v a

lemma full {a : X → Model i} (h : c.attached a) : Stream.Full a := by
  apply top_unique
  apply c.2.property.ge.trans
  rw [← show a ∘ c.1=c.2.val from h]
  exact Subgroup.closure_mono (by rintro _ ⟨k,rfl⟩; exact ⟨c.1 k,rfl⟩)

lemma constant (active : Active (Model i)) (cap : D.factorial≤2^E) :
    Gate i c.attached (fun _ => True) c.ban (tupleBits E) := by
  intro n
  obtain ⟨w,l,g,h⟩ := recognize active c.2.val c.2.property cap (by simp) n
  refine ⟨relabel c.1 w,(name_len _ _).trans_le l,?_,?_⟩
  · intro a t
    rw [eval_name,g _ t]
  intro j a t
  rw [eval_name,h _ _ t]

lemma atom (active : Active (Model i)) (cap : D.factorial≤2^E)
    (x : X) (z : Model i) :
    Gate i c.attached (fun a => a x=z) c.ban (tupleBits E) := by
  let t := fun r : Option (Fin E) => r.elim z c.2.val
  let v := fun r : Option (Fin E) => r.elim x c.1
  have gen : Stream.Full t := top_unique (c.2.property.ge.trans (Subgroup.closure_mono
    (by rintro _ ⟨k,rfl⟩; exact ⟨some k,rfl⟩)))
  intro n
  obtain ⟨w,l,g,h⟩ := recognize active t gen cap (by simp) n
  refine ⟨relabel v w,(name_len _ _).trans_le l,?_,?_⟩
  · intro a ha
    rw [eval_name]
    by_cases eq : a x=z
    · have match' : a ∘ v=t := by
        funext r
        cases r with
        | none => exact eq
        | some k => exact congrFun ha k
      rw [g _ match',if_pos eq,if_pos trivial]
    rw [if_neg eq]
    apply h i
    refine ⟨le_rfl,?_⟩
    rintro ⟨e,he⟩
    have fixed : e ∘ c.2.val=c.2.val :=
      funext fun k => (congrFun he (some k)).trans (congrFun ha k)
    have e1 := free_labels c.2.property fixed
    subst e
    exact eq (congrFun he none).symm
  intro j a ha
  rw [eval_name]
  apply h j
  refine ⟨ha.1,?_⟩
  rintro ⟨e,he⟩
  exact ha.2 ⟨e,funext fun k => congrFun he (some k)⟩

lemma compile (active : Active (Model i)) (cap : D.factorial≤2^E)
    {P : (X → Model i) → Prop} (dP : Depth Letter d P) :
    Gate i c.attached P c.ban (tupleBits E+7*d+E) := by
  apply gates active cap (c.constant active cap) _ dP
  rintro _ ⟨x,z,rfl⟩
  exact c.atom active cap x z

lemma count [Fintype X] (cap : D.factorial ≤ 2^E) (size : Fintype.card X ≤ 2^b) :
    Fintype.card (Candidate i X E) ≤ 2^(b*E+E*E) := by
  rw [Fintype.card_prod,pow_add,Fintype.card_fun,Fintype.card_fin,pow_mul,pow_mul 2 E]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left size _)
  apply (Fintype.card_subtype_le _).trans
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left ((model_section i).size cap) _

lemma check : Depth Letter E c.attached := by
  have k : Fintype.card (Fin E) ≤ 2^E := by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le
  have g := Depth.every k (fun u => letter (c.1 u) (c.2.val u))
  rw [zero_add] at g
  exact g.iff_at fun _ => ⟨fun h _ => congrFun h _,fun h => funext h⟩

lemma first_test [Fintype X] (cap : D.factorial ≤ 2^E) (size : Fintype.card X ≤ 2^b) :
    Depth Letter (E+1+(b*E+E*E)+1) c.first := by
  have le := (card_le_univ (Stream.earlier c)).trans (count cap size)
  exact (c.check.weaken (by omega)).both (Depth.all_on _ le (fun v _ => (check v).neg))

lemma first_unique [Fintype X] {a : X → Model i} {c v : Candidate i X E}
    (h : c.first a) (k : v.first a) : c=v := by
  rcases lt_trichotomy (Stream.idx c) (Stream.idx v) with l|l|l
  · exact (k.2 c (Stream.early.mpr l) h.1).elim
  · exact (Fintype.equivFin _).injective l
  exact (h.2 v (Stream.early.mpr l) k.1).elim

lemma first_exists [Fintype X] [Nonempty X] {a : X → Model i}
    (gen : Stream.Full a) (cap : D.factorial ≤ 2^E) :
    ∃ c : Candidate i X E, c.first a := by
  obtain ⟨u,g⟩ := tuple a gen ((model_section i).size cap)
  let s := univ.filter fun c : Candidate i X E => attached c a
  let t : Candidate i X E := ⟨u,_,g⟩
  obtain ⟨c,h,m⟩ := exists_min_image s Stream.idx ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact ⟨c,(mem_filter.mp h).2,fun v e k =>
    (not_le.mpr (Stream.early.mp e)) (m v (mem_filter.mpr ⟨mem_univ _,k⟩))⟩

end Candidate

end
end DFA.Deep
