import DFA.Comparison

/-!
# One row plan viewed on many input streams

Several streams may use the same row plan. Given the plan, the
stream supplies the values of the letters. The two-child control
theorem tolerates any values from the other child. Each actual
stream therefore sees the prescribed value for its own period.
-/
namespace DFA.Revision
noncomputable section
open Physical Schedule Splitting Rows Control Finset

variable {X T Y : Type} {x : X} {w : Tape X}

def Starts (x : X) (w : Tape X) := ∃ v, w=some x::v

lemma Starts.append (h : Starts x w) (v : Tape X) : Starts x (w++v) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u++v,rfl⟩

lemma Starts.pad (h : Starts x w) (n : ℕ) : Starts x (padTo n w) := h.append _

lemma Starts.repeat {f : ℕ → Tape X} (h : Starts x (f 0)) {n : ℕ} (pos : 0<n) :
    Starts x (copies f n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ n => exact (ih (Nat.succ_pos _)).append _

lemma Starts.place {p : ℕ} {f : ℕ → ℕ} {a : Tape X} {b : ℕ → Tape X} (h : Starts x w)
    (n : ℕ) : Starts x (Physical.place p f w a b n) := by
  induction n with
  | zero => exact h.append _
  | succ n ih => exact (ih.pad _).append _

lemma Starts.many {p N l k P : ℕ} {J : ℕ → ℕ → ℕ} {a : ℕ → Tape X}
    {b z : ℕ → ℕ → Tape X} (h : Starts x (z 0 0)) (hk : 0<k) (hp : 0<P) :
    Starts x (Physical.many p N l k P J a b z) := by
  unfold Physical.many
  apply Starts.repeat _ hp
  apply Starts.repeat _ hk
  exact (h.place N).pad l

structure View (X Y : Type) (D : T → Grid Unit) where
  t : Y → T
  y : ∀ z, (D (t z)).Y
  a : ∀ z, X → (D (t z)).GroupOf

namespace View
variable {D : T → Grid Unit} (E : View X Y D)
  {r N P M k u p l e : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ}

def Output (H : Finset ℕ) (V : Task D) (w : Tape X) :=
  ∀ z, (D (E.t z)).h ∈ H →
    Physical.run ((D (E.t z)).s (E.y z)) (E.a z) w = V (E.t z) (E.y z)

def Can (x : X) (H : Finset ℕ) (M : ℕ) (V : Task D) :=
  ∃ w, Starts x w ∧ w.length=M ∧ E.Output H V w

variable {E} {V : Task D}

lemma extend (h : Starts x w) (cap : w.length≤M) (good : E.Output H V w) :
    E.Can x H M V := by
  refine ⟨padTo M w,h.pad M,pad_length cap,fun z hz => ?_⟩
  rw [padded]
  exact good z hz

theorem merge (ok : Ready D r N P) (f : Fork r H S L F)
    (few : N≤2^k) (small : P≤2^u) (pos : 0<M) (rows : 0<P)
    (first : ∀ A, E.Can x S M A) (second : ∀ Q, E.Can x L M Q) (V : Task D) :
    E.Can x H (M*2^Physical.charge r k u) V := by
  obtain ⟨p,big,_,cop,le⟩ := spacing r pos
  obtain ⟨J,d⟩ := f.layout
  let l := reserved r M k
  have path : Within D V V 0 := fun _ => .seed
  obtain ⟨A,B,_,_,left⟩ := left_tasks ok d path p M l
  obtain ⟨Q,_,right⟩ := right_tasks ok d path cop l
  choose a _ la ha using fun j => first (A j)
  choose b _ lb hb using fun j n => first (B j n)
  choose z mark lz hz using fun j n => second (Q j n)
  have fit : Aligned J a b z r p M l N :=
    ⟨d.good,big,fun j => room (d.good j) big le few,la,lb,lz⟩
  apply extend ((mark 0 0).many (Nat.succ_pos (2^r)) rows (p:=p) (N:=N) (l:=l)
    (J:=J) (a:=a) (b:=b))
  · rw [fit.length,Physical.charge,pow_add 2 _ u,pow_add 2 _ (r+1),← Nat.mul_assoc,← Nat.mul_assoc]
    have bound : 2^r+1≤2^(r+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=r); omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ bound) small
  intro i hi
  rw [← f.cover,mem_union] at hi
  rw [fit.value]
  rcases hi with h|h
  · simp only [fun j => ha j i h,fun j n => hb j n i h]
    exact left (E.t i) h (E.y i)
      (fun j n => Physical.run ((D (E.t i)).s (E.y i)) (E.a i) (z j n))
  simp only [fun j n => hz j n i h]
  exact right (E.t i) h (E.y i) _ _

theorem assemble (tree : Tree r H e) (ok : Ready D r N P) (few : N≤2^k)
    (pos : 0<P) (small : P≤2^u) (leaves : ∀ S, Leaf r S → ∀ V, E.Can x S (2^l) V) :
    ∀ V, E.Can x H (2^(l+Physical.charge r k u*e)) V := by
  induction tree with
  | @leaf S d h =>
    intro V
    obtain ⟨w,mark,len,good⟩ := leaves S h V
    exact extend mark (len.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) good
  | @fork H S L F d f _ _ left right =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add 2 _ (Physical.charge r k u)]
    exact merge ok f few small (by positivity) pos left right

end View
end
end DFA.Revision
