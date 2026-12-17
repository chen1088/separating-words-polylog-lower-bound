import DFA.FiniteControls

/-!
# Evaluation of the combined tape commutes with homomorphisms

The individual marks may lie outside a subgroup. We apply the maps
only after computing the output of each child. At that point the two
row constructions involve just products and cyclic shifts.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Physical Rows Schedule

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] {h : ℕ}

def columns (h : ℕ) (f : G →* H) : Space G h →* Space H h where
  toFun v i := f (v i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma columns_spin (f : G →* H) (pos : 0<h) (i : ℕ) (x : Space G h) :
    columns h f ((spin G pos ^ i) x) = (spin H pos ^ i) (columns h f x) := by
  funext j
  rw [spin_apply]
  exact congrArg f (spin_apply pos i x j)

lemma columns_timed (f : G →* H) (pos : 0<h) (m : ℕ)
    (v : ℕ → Space G h) (n : ℕ) :
    columns h f (timed (spin G pos ^ m) v n) =
      timed (spin H pos ^ m) (fun i => columns h f (v i)) n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [timed,timed,map_mul,ih,← pow_mul,← pow_mul,columns_spin]

lemma columns_row (f : G →* H) (pos : 0<h) (p N : ℕ) (F : ℕ → ℕ)
    (a : Space G h) (b : ℕ → Space G h) (q : Space G h) :
    columns h f (row (spin G pos) p a (layout F N b) q) =
      row (spin H pos) p (columns h f a) (layout F N (fun i => columns h f (b i))) (columns h f q) := by
  simp only [row,tail,layout,map_mul,MonoidHom.map_list_prod,List.map_map,
    comp_def,columns_spin]

def mix (pos : 0<h) (p M N l k P : ℕ) (J : ℕ → ℕ → ℕ)
    (a : ℕ → Space G h) (b q : ℕ → ℕ → Space G h) :=
  Physical.measure (spin G pos) p N l k P J (fun j => (spin G pos ^ M) (a j))
    (fun j i => (spin G pos ^ (p*J j i+M)) (b j i)) q

lemma columns_mix (f : G →* H) (pos : 0<h) (p M N l k P : ℕ) (J : ℕ → ℕ → ℕ)
    (a : ℕ → Space G h) (b q : ℕ → ℕ → Space G h) :
    columns h f (mix pos p M N l k P J a b q) =
      mix pos p M N l k P J (fun j => columns h f (a j))
        (fun j i => columns h f (b j i)) (fun j i => columns h f (q j i)) := by
  simp only [mix,Physical.measure,Color.segmentMap,columns_timed,columns_row,columns_spin]

lemma mix_one (pos : 0<h) (p M N l k P : ℕ) (J : ℕ → ℕ → ℕ) :
    mix (G:=G) pos p M N l k P J 1 1 1=1 := by
  have e (t : Space G h) : columns h (1 : G →* G) t=1 := rfl
  exact (columns_mix (1 : G →* G) pos p M N l k P J 1 1 1).symm.trans (e _)

variable {r p M N l k P : ℕ} {J : ℕ → ℕ → ℕ}
    {A : ℕ → Tape} {B Q : ℕ → ℕ → Tape}

lemma tape_mix (fit : Aligned J A B Q r p M l N) {a : ℕ → G}
    (per : Exact a h) (k P : ℕ) :
    allStarts h a (many p N l k P J A B Q) =
      mix per.pos p M N l k P J (fun j => allStarts h a (A j))
        (fun j i => allStarts h a (B j i)) (fun j i => allStarts h a (Q j i)) := by
  simp only [← play_run per,mix,fit.value]

lemma place_live {F : ℕ → ℕ} {u : Tape} (v : Tape) (b : ℕ → Tape)
    (hu : Live u) (p N : ℕ) : Live (place p F u v b N) := by
  cases N with
  | zero => exact hu.left _
  | succ i => exact (hu.left _).right _

lemma copies_live {u : ℕ → Tape} (ok : ∀ i, Live (u i)) (pos : 0<k) :
    Live (Physical.copies u k) := by
  cases k with
  | zero => omega
  | succ k => exact (ok k).right _

theorem many_live (ok : ∀ i j, Live (Q i j)) (kp : 0<k) (pp : 0<P) :
    Live (many p N l k P J A B Q) :=
  copies_live (fun i => copies_live (fun j => (place_live _ _ (ok i j) _ _).pad _) kp) pp

end
end DFA.Deep
