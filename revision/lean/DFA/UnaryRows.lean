import DFA.BinaryRows
import DFA.CrossTape

/-!
# Removing the abelian cases after a binary join

A request is thin if each case has mutually commuting coordinates.
It can be repeated under the universal mask. Crossing two such masks
then realizes their commutator, and clears every unselected case.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient Rows

variable {D r M n : ℕ} {P : Finset Key} {W X Y : Task D r} {A B : Tape}
    {t : Case D r} {w : List Bool}

def Thin (W : Task D r) : Prop :=
  ∀ t i j, Commute (W t i) (W t j)

def retime (n : ℕ) (W : Task D r) : Task D r :=
  fun t j => W t (advance j (t.h-n%t.h))

lemma retime_at (n : ℕ) (W : Task D r) (t : Case D r) (j : Fin t.h) :
    retime n W t (advance j n)=W t j := by
  unfold retime
  apply congrArg
  apply Fin.ext
  change ((j.val+n)%t.h+(t.h-n%t.h))%t.h=j.val
  rw [Nat.add_mod j.val n,
    Nat.mod_add_mod,Nat.mod_eq_of_lt j.isLt,add_assoc,
    Nat.add_sub_of_le (Nat.mod_lt n t.pos).le,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

lemma Thin.retime (e : Thin W) (n : ℕ) : Thin (Deep.retime n W) :=
  fun t _ _ => e t _ _

lemma Thin.inv (e : Thin W) : Thin W⁻¹ :=
  fun t i j => (e t i j).inv_left.inv_right

lemma Legal.retime (e : Legal P W) (n : ℕ) : Legal P (Deep.retime n W) := by
  intro t no
  funext j
  rw [Deep.retime,e t no]
  rfl

lemma inactive (cl : Closed P) (mem : t.key∈P) (ns : ¬ t.selected P)
    {a : ℕ → t.G} (ok : t.Shows a) (p : Clean D r P A) (q : Clean D r P B) (i j : ℕ) :
    Commute (play (turn i a) A) (play (turn j a) B) := by
  by_cases k : stays P t.key
  · rw [p.at mem k ok]
    exact Commute.one_left _
  have com : Commute (⟨_,p.turns cl mem ok i⟩ : t.N) (⟨_,q.turns cl mem ok j⟩ : t.N) :=
    of_not_not fun ne => ns ⟨⟨mem,k⟩,_,_,ne⟩
  exact com.map t.N.subtype

lemma repeat_ok (z : Zero D.factorial (2^r) w) (cl : Closed P) (mem : t.key∈P)
    {a : ℕ → t.G} (ok : t.Shows a) (p : Clean D r P A)
    (x : Controls P X A) (thin : Thin X) (len : A.length=M) (s : ℕ) :
    play (turn s a) (spread M M A (true::(w++[true])))=1 := by
  apply z.periodic _ (ok.exact_period.rep.turn _) t.pos
    (t.small.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) t.section_of.pow len
  intro i j
  rw [turn_add,turn_add]
  by_cases sel : t.selected P
  · rw [x.at sel ok,x.at sel ok]
    exact (thin t _ _).map t.N.subtype
  exact inactive cl mem sel ok p p _ _

def pairing (X Y : Task D r) : Task D r := fun t j => ⁅X t j,Y t j⁆

lemma pairing_legal (x : Legal P X) (Y : Task D r) : Legal P (pairing X Y) := by
  intro t no
  funext j
  rw [pairing,x t no]
  simp [commutatorElement_def]

def PartialControl (D r : ℕ) (P : Finset Key) (M : ℕ) :=
  ∀ W : Task D r, ∃ w : Tape, w.length=M ∧ Live w ∧ Clean D r P w ∧ Controls P W w

def Made (P : Finset Key) (W : Task D r) (n : ℕ) :=
  ∃ w : Tape, w.length=n ∧ Live w ∧ Delivers P W w

theorem crossed (z : Zero D.factorial (2^r) w) (cl : Closed P)
    (prev : PartialControl D r P M) (tx : Thin X) (ty : Thin Y) (x : Legal P X) :
    Made P (pairing X Y) (duration M w) := by
  obtain ⟨A,la,va,pa,xa⟩ := prev (retime (delay M w) X⁻¹)
  obtain ⟨B,lb,_,pb,yb⟩ := prev (retime (lag M w) Y)
  refine ⟨_,cross_length la lb w,cross_live va _ _ _,?_⟩
  intro t mem a ok j
  have ex := repeat_ok z cl mem ok pa xa (tx.inv.retime _) la j.val
  have ey := repeat_ok z cl mem ok pb yb (ty.retime _) lb (j.val+lag M w)
  rw [← turn_add] at ey
  rw [cross_value _ la lb ex ey,turn_add,turn_add]
  by_cases sel : t.selected P
  · rw [xa.at sel ok,yb.at sel ok]
    change ⁅(retime _ X⁻¹ t (advance j (delay M w))).val⁻¹,
      (retime _ Y t (advance j (lag M w))).val⁆=_
    rw [retime_at,retime_at,Pi.inv_apply,Pi.inv_apply,Subgroup.coe_inv,inv_inv]
    exact (map_commutatorElement t.N.subtype _ _).symm
  rw [pairing_legal x Y t sel]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (inactive cl mem sel ok pa pb _ _).inv_left.eq

end
end DFA.Deep
