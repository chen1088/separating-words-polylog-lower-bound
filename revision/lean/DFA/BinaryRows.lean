import DFA.ProjectRows

/-!
# Binary step for section schedules

An output obtained at a selected case is a vector in the monolith,
including for the branch on which this period was not requested.
This permits applying the row equations in that subgroup and then
including the result back into the ambient group.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient

variable {D r E M p N l L : ℕ} {P : Finset Key} {S T H : Finset ℕ}
    {J : ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    {A : ℕ → Task D r} {B Q : ℕ → ℕ → Task D r} {W : Task D r}
    {a : ℕ → Tape} {b z : ℕ → ℕ → Tape} {w : Tape} {t : Case D r}

def lift (c : Clean D r P w) (cl : Closed P) (mem : t.key∈P)
    {u : ℕ → t.G} (ok : t.Shows u) : t.Vector :=
  fun j => ⟨_,c.turns cl mem ok j.val⟩

theorem control_rows (cl : Closed P) (fit : Physical.Aligned J a b z r p M l N)
    (ha : ∀ j, Branch P S (A j) (a j)) (hb : ∀ j i, Branch P S (B j i) (b j i))
    (hz : ∀ j i, Branch P T (Q j i) (z j i)) (prog : Plan P S T W J p M N l L A B Q) :
    Controls P W (Physical.many p N l (2^r+1) L J a b z) := by
  intro t sel u ok j
  have h := prog t sel (fun i => lift (ha i).1 cl sel.1.1 ok)
    (fun i k => lift (hb i k).1 cl sel.1.1 ok) (fun i k => lift (hz i k).1 cl sel.1.1 ok)
    (fun ht => ⟨fun i => funext fun x => Subtype.ext ((ha i).2 t sel ht u ok x),
      fun i k => funext fun x => Subtype.ext ((hb i k).2 t sel ht u ok x)⟩)
    (fun ht i k => funext fun x => Subtype.ext ((hz i k).2 t sel ht u ok x))
  have eq := congrArg (columns t.h t.N.subtype) h
  rw [columns_mix] at eq
  exact congrFun ((tape_mix fit ok.exact_period _ _).trans eq) j

theorem clean_rows (fit : Physical.Aligned J a b z r p M l N)
    (ha : ∀ j, Clean D r P (a j)) (hb : ∀ j i, Clean D r P (b j i))
    (hz : ∀ j i, Clean D r P (z j i)) :
    Clean D r P (Physical.many p N l (2^r+1) L J a b z) := by
  intro t ht k u per full
  have clear (v : Tape) (c : Clean D r P v) : allStarts t.h u v=1 := by
    funext j
    apply c t ht k _ (per.turn j.val)
    unfold Stream.Full
    rw [per.range]
    exact full
  have eq := tape_mix fit per (2^r+1) L
  simp only [fun i => clear _ (ha i),fun i j => clear _ (hb i j),
    fun i j => clear _ (hz i j)] at eq
  have e := congrFun (eq.trans (mix_one _ _ _ _ _ _ _ _)) ⟨0,t.pos⟩
  simpa only [allStarts,turn_zero,Pi.one_apply] using e

def binaryBits (r : ℕ) := Physical.charge r (Physical.gapBits r) (Physical.rowBits r)

theorem binary (c : Config D r E) (cl : Closed P) (sub : P.image Prod.fst ⊆ H)
    (f : Fork r H S T F) (pos : 0<M) (left : Solves D r (go P S) M)
    (right : Solves D r (go P T) M) (W : Task D r) :
    ∃ w : Tape, w.length=M*2^binaryBits r ∧ Live w ∧ Clean D r P w ∧ Controls P W w := by
  obtain ⟨p,big,_,cop,le⟩ := spacing r pos
  obtain ⟨J,d⟩ := f.layout
  let l := Physical.reserved r M (Physical.gapBits r)
  obtain ⟨L,pl,small,ok⟩ := ready c P
  obtain ⟨A,B,Q,prog⟩ := plan c ok d cop (f.cover.symm ▸ sub) W M l
  choose a la va ha using fun j => child left (A j)
  choose b lb vb hb using fun j n => child left (B j n)
  choose z lz vz hz using fun j n => child right (Q j n)
  have fit : Physical.Aligned J a b z r p M l (2^Physical.gapBits r) :=
    ⟨d.good,big,fun j => Physical.room (d.good j) big le le_rfl,la,lb,lz⟩
  have clear := clean_rows (L:=L) fit (fun j => (ha j).1)
    (fun j n => (hb j n).1) (fun j n => (hz j n).1)
  have use := control_rows cl fit ha hb hz prog
  have live := many_live (A:=a) (B:=b) (p:=p) (N:=2^Physical.gapBits r)
    (l:=l) (J:=J) vz (Nat.succ_pos (2^r)) pl
  refine ⟨Physical.padTo _ _,Physical.pad_length ?_,live.pad _,?_,?_⟩
  · rw [fit.length,binaryBits,Physical.charge,pow_add 2 _ (Physical.rowBits r),
      pow_add 2 _ (r+1),← Nat.mul_assoc,← Nat.mul_assoc]
    have bound : 2^r+1≤2^(r+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=r); omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ bound) small
  · intro t ht k u per gen
    rw [play_pad,clear t ht k u per gen]
  intro t sel u show' j
  rw [play_pad,use t sel u show' j]

end
end DFA.Deep
