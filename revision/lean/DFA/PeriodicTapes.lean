import DFA.SignedRequests

/-!
# Literal tapes in a periodic family

We evaluate a tape at the beginning of a stream. Turning the stream
changes the start. The vector of evaluations at all possible starts
agrees with the existing cyclic schedule interpreter.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Physical Rows

abbrev Tape := Physical.Tape Unit
def Live (w : Tape) := some () ∈ w
def play {G : Type} [Group G] (a : ℕ → G) : Tape → G
  | [] => 1
  | x::w => slot (fun _ => a 0) x * play (turn 1 a) w

variable {G H : Type} [Group G] [Group H] {a : ℕ → G} {w v : Tape} {t s h n : ℕ}

@[simp] lemma play_nil (a : ℕ → G) : play a []=1 := rfl
lemma play_append (a : ℕ → G) (w v : Tape) :
    play a (w++v)=play a w * play (turn w.length a) v := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    rw [List.cons_append,play,play,ih,turn_add,List.length_cons,add_comm 1,mul_assoc]

lemma play_rest (a : ℕ → G) (n : ℕ) : play a (rest n)=1 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change play a (none::rest n)=1
    rw [play,slot,one_mul,ih]

lemma play_pad (a : ℕ → G) (w : Tape) (n : ℕ) : play a (padTo n w)=play a w := by
  rw [padTo,play_append,play_rest,mul_one]

lemma play_map (f : G →* H) (a : ℕ → G) (w : Tape) :
    play (f ∘ a) w=f (play a w) := by
  induction w generalizing a with
  | nil => exact (map_one _).symm
  | cons x w ih =>
    rw [play,play,turn_map,ih,map_mul]
    cases x <;> simp [slot]

lemma Live.left (p : Live w) (v : Tape) : Live (w++v) := List.mem_append_left v p
lemma Live.right (p : Live w) (v : Tape) : Live (v++w) := List.mem_append_right v p
lemma Live.pad (p : Live w) (n : ℕ) : Live (padTo n w) := p.left _
lemma Live.len (p : Live w) : 0<w.length := List.length_pos_of_mem p

variable [Fintype G]

abbrev spin (G : Type) [Group G] [Fintype G] (pos : 0<h) :=
  Stream.rotate pos (1 : G)
abbrev allStarts (h : ℕ) (a : ℕ → G) (w : Tape) :=
  fun j : Fin h => play (turn j.val a) w

lemma spin_apply (pos : 0<h) (t : ℕ) (v : Space G h) (j : Fin h) :
    (spin G pos ^ t) v j=v (advance j t) := by
  rw [spin,Stream.rotate_pow]
  simp [Stream.stepBy]

lemma spin_period (pos : 0<h) : spin G pos ^ h=1 := by
  rw [spin,Stream.rotate_period]
  exact (map_one (MulAut.conj (G:=Space G h)))

lemma play_run (p : Exact a h) (w : Tape) :
    Physical.run (spin G p.pos) (fun _ : Unit => fun j : Fin h => a j.val) w = allStarts h a w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    funext j
    rw [Physical.run,ih,Pi.mul_apply]
    have e : spin G p.pos _ j = allStarts h a w (advance j 1) :=
      (congrArg (fun f : MulAut (Space G h) => f (allStarts h a w) j)
        (pow_one (spin G p.pos)).symm).trans (spin_apply _ 1 _ j)
    rw [e]
    unfold allStarts
    rw [play,turn_add,p.rep.turn_same (show (advance j 1).val ≡ j.val+1 [MOD h]
      from Nat.mod_modEq _ _)]
    cases x <;> simp [slot,turn]

variable {D r M : ℕ} {P : Finset Splitting.Resilient.Key} {W : Task D r}

def Delivers (P : Finset Splitting.Resilient.Key) (W : Task D r) (w : Tape) :=
  ∀ t : Case D r, t.key∈P → ∀ a, t.Shows a → ∀ j : Fin t.h,
    play (turn j.val a) w=(W t j).val

def Solves (D r : ℕ) (P : Finset Splitting.Resilient.Key) (M : ℕ) :=
  ∀ W : Task D r, Legal P W → ∃ w : Tape, w.length=M ∧ Live w ∧ Delivers P W w

theorem Solves.weaken (p : Solves D r P n) (le : n≤M) : Solves D r P M := by
  intro W legal
  obtain ⟨w,len,live,good⟩ := p W legal
  exact ⟨padTo M w,pad_length (len.le.trans le),live.pad _,fun t ht a ha j => by
    rw [play_pad,good t ht a ha]⟩

/-- An identity request at the selected label holds on the full orbit. -/
theorem Delivers.trivial {t : Case D r} (works : Delivers P W w)
    (mem : t.key∈P) (z : W t=1) {a : ℕ → t.G} (p : Exact a t.h)
    (gen : Stream.Full a) : play a w=1 := by
  obtain ⟨e,j,m⟩ := canon_exists p
  have full : Stream.Full (turn j.val a) := by unfold Stream.Full; rw [p.range]; exact gen
  have show' : t.Shows (e ∘ turn j.val a) :=
    ⟨(p.turn j.val).map e.injective,Stream.full_image full e,fun _ => m⟩
  let k := (t.h-j.val)%t.h
  have g := works t mem _ show' ⟨k,Nat.mod_lt _ p.pos⟩
  have back : turn k (e ∘ turn j.val a)=e ∘ a := by
    rw [turn_map,(p.rep.turn j.val).turn_same (Nat.mod_modEq (t.h-j.val) t.h),p.restore j]
  change play (turn k (e ∘ turn j.val a)) w=_ at g
  rw [back,z] at g
  apply e.injective
  rw [map_one]
  exact (play_map e.toMonoidHom a w).symm.trans g

end
end DFA.Deep
