import DFA.ColorMotion
import DFA.Grid

/-!
# Placing the primary progression and the auxiliary progressions

Index zero is the primary segment. An avoiding period h uses segment h
for its three-color trials. Spare indices may repeat the primary list.
The common time allowed for a segment depends only on the two child
lengths and the available price of a gap.
-/
namespace DFA.Splitting
noncomputable section
open Classical
variable {r h : ℕ} {S T H : Finset ℕ} {F : ℕ → ℕ}

structure Layout (r : ℕ) (S T : Finset ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  good : ∀ j, Short r (D j)
  recurs : ∀ h∈S, ∀ j, Returns (D j) h (2^r*h)
  avoids : ∀ h∈T, ∀ i, ¬h ∣ D 0 i
  extra : ∀ h∈T, 0<h → FlatFor h (D h)

lemma Fork.layout (f : Fork r H S T F) : ∃ D, Layout r S T D := by
  have ex (j : ℕ) : ∃ A, Short r A ∧ (∀ k∈S, Returns A k (2^r*k)) ∧
      (j=0 → A=F) ∧ (j∈T → 0<j → FlatFor j A) := by
    by_cases active : j∈T ∧ 0<j
    · obtain ⟨A,a,b,c⟩ := f.aux _ active.1
      exact ⟨A,a,b,fun h => (active.2.ne' h).elim,fun _ _ => c⟩
    exact ⟨F,f.good,f.recurs,fun _ => rfl,fun h p => (active ⟨h,p⟩).elim⟩
  choose D d v x y using ex
  refine ⟨D,d,fun k hk j => v j k hk,?_,y⟩
  rw [x 0 rfl]
  exact f.avoids

end
end DFA.Splitting

namespace DFA.Physical
noncomputable section
open Classical Rows Schedule Splitting
variable {X G : Type} [Group G] {h r p M l k N P : ℕ}
  {F : ℕ → ℕ} {D : ℕ → ℕ → ℕ} {A : ℕ → Tape X} {B Q : ℕ → ℕ → Tape X}

def unitTape (p N l : ℕ) (D : ℕ → ℕ → ℕ)
    (A : ℕ → Tape X) (B Q : ℕ → ℕ → Tape X) (t j : ℕ) :=
  padTo l (place p (D j) (Q t j) (A j) (B j) N)

def many (p N l k P : ℕ) (D : ℕ → ℕ → ℕ) (A : ℕ → Tape X)
    (B Q : ℕ → ℕ → Tape X) := copies (fun t => copies (unitTape p N l D A B Q t) k) P

structure Aligned (D : ℕ → ℕ → ℕ) (A : ℕ → Tape X) (B Q : ℕ → ℕ → Tape X)
    (r p M l N : ℕ) : Prop where
  good : ∀ j, Short r (D j)
  big : 8*M<p
  room : ∀ j, span M p (D j) N ≤ l
  front : ∀ j, (A j).length=M
  tail : ∀ j i, (B j i).length=M
  next : ∀ t j, (Q t j).length=M

lemma Aligned.len (a : Aligned D A B Q r p M l N) (t j : ℕ) :
    (unitTape p N l D A B Q t j).length=l := by
  apply pad_length
  rw [place_length (a.good j) a.big (a.next t j) (a.front j) (a.tail j)]
  exact a.room j

lemma Aligned.length (a : Aligned D A B Q r p M l N) (k P : ℕ) :
    (many p N l k P D A B Q).length = l*k*P := by
  apply copies_length
  exact fun t => copies_length (a.len t) k

def measure (s : MulAut (Space G h)) (p N l k P : ℕ) (D : ℕ → ℕ → ℕ)
    (a : ℕ → Space G h) (b q : ℕ → ℕ → Space G h) :=
  timed (s^(l*k)) (fun t => timed (s^l) (fun j =>
    Color.segmentMap s p N D a b j (q t j)) k) P

lemma Aligned.value (w : Aligned D A B Q r p M l N) (s : MulAut (Space G h))
    (x : X → Space G h) (k P : ℕ) :
    run s x (many p N l k P D A B Q) =
    measure s p N l k P D (fun j => (s^M) (run s x (A j)))
      (fun j i => (s^(p*D j i+M)) (run s x (B j i))) (fun t j => run s x (Q t j)) := by
  have len (t) := copies_length (w.len t) k
  rw [many,repeat_run s x len]
  apply timed_congr
  intro t _
  rw [repeat_run s x (w.len t)]
  apply timed_congr
  intro j _
  rw [unitTape,padded,place_value s x (w.good j) w.big (w.next t j) (w.front j) (w.tail j)]
  rfl

def reserved (r M b : ℕ) := M*2^(width r b+2*r+10)

lemma room (good : Short r F) (big : 8*M<p) (le : p≤M*2^(2*r+8))
    {b : ℕ} (few : N≤2^b) : span M p F N ≤ reserved r M b :=
  (fits good big N).trans ((Nat.le_add_right _ _).trans (row_width le good few))

end
end DFA.Physical
