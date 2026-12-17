import DFA.StoppedWalk
import DFA.Averages

/-!
# Alphabet replacement and entry into closed components
-/

/-! Finish the substitutions. Add one idle action at the very end. -/
namespace DFA
open Finset
open Classical

def capacity (k : ℕ) := 3+(listSize k+1)*listSize k*k
def level (k : ℕ) := 1 + (2*k+1)*(listSize k * depth k (capacity k)) + depth k (capacity k)
def capacityPlus (k : ℕ) := capacity k + 1

variable {E : Type} [Fintype E] [Nonempty E] {k r l : ℕ}

theorem contract (hk : 0 < k) (he : Fintype.card E ≤ k) (r : ℕ)
    {R : Word} {A : Finset Word} (marksA : Marks (acts A) R)
    (size : A.card ≤ capacity k) (short : Short A l)
    (width : ∀ t : Table E, Width (Graph t A) (2^r)) :
    ∃ (T : Word) (D : Finset Word), Marks (acts D) T ∧
      D.card ≤ capacity k ∧ Short D (level k ^ r * l) ∧
      ∀ t : Table E, Complete (Graph t D) := by
  induction r generalizing R A l with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨R,A,marksA,size,short,?_⟩
    intro t
    exact Width.complete (by simpa using width t)
  | succ r ih =>
    have ne : A.Nonempty := ⟨R,marksA.1⟩
    obtain ⟨V,len,ok,good⟩ := local_lists hk he ne size short
    let B := replace R V k
    have cost : B.card ≤ capacity k := by
      have h := replace_card R V k
      rw [len] at h
      exact h
    have bound : Short B (level k * l) := by
      have h := replace_short marksA short (fun v hv => (ok v hv).2) k
      rw [len] at h
      unfold level
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2*k+1),
        Nat.mul_assoc (listSize k)]
      exact h
    have hw (t : Table E) : Width (Graph t B) (2^r) := by
      obtain ⟨H,h⟩ := good t
      obtain ⟨u,b⟩ := insert_bridge (repeats_of_card he)
        (replace_inserts marksA (fun v hv => (ok v hv).1) k) h
      have old := width t
      rw [pow_succ'] at old
      exact old.half (Nat.pow_pos (by decide)) b
    rw [pow_succ,mul_assoc]
    exact ih (marks_replace R V k) cost bound hw

def Full (t : Table E) (A : Finset Word) : Prop :=
  ∀ x y, Path (Graph t A) x y → Path (Graph t A) y x → Graph t A x y

omit [Fintype E] [Nonempty E] in
lemma idle_full {t : Table E} {A : Finset Word} (h : Complete (Graph t A)) :
    Full t (insert [] A) := by
  have trim {x y : E} (e : Path (Graph t (insert [] A)) x y) :
      Path (Graph t A) x y := by
    induction e with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨w,hw,rfl⟩ := e
      rcases mem_insert.mp hw with rfl|ha
      · exact ih
      · exact ih.tail ⟨w,ha,rfl⟩
  intro x y e f
  rcases h x y (trim e) (trim f) with rfl|⟨a,ha,rfl⟩
  · exact ⟨[],mem_insert_self _ _,rfl⟩
  · exact ⟨a,mem_insert_of_mem ha,rfl⟩

theorem alphabet (hk : 0 < k) (he : Fintype.card E ≤ k) (hr : k ≤ 2^r) :
    ∃ (R : Word) (A : Finset Word), Marks (acts A) R ∧ [] ∈ A ∧
      A.card ≤ capacityPlus k ∧ Short A (level k ^ r) ∧
      ∀ t : Table E, Full t A := by
  have start : Short (marks []) 1 := by
    intro w hw
    rcases mem_marks.mp hw with rfl|⟨b,rfl⟩ <;> simp
  have size : (marks []).card ≤ capacity k :=
    (card_marks _).trans (Nat.le_add_right _ _)
  obtain ⟨R,A,ma,sz,sh,h⟩ := contract hk he r (has_marks []) size start
    (fun t => initial_width (he.trans hr) _)
  rw [mul_one] at sh
  refine ⟨R,insert [] A,⟨mem_insert_of_mem ma.1,fun b => mem_insert_of_mem (ma.2 b)⟩,
    mem_insert_self _ _,(card_insert_le _ _).trans (Nat.add_le_add_right sz 1),?_,
    fun t => idle_full (h t)⟩
  intro w hw
  rcases mem_insert.mp hw with rfl|ha
  · exact Nat.zero_le _
  · exact sh w ha

end DFA

/-!
A common string with a successful prefix for every task. Use only a
polynomial multiplicative overhead in the number of actions. The prefix
and its observed state may depend on the task. Every history in this
lemma is a string in the allowed alphabet.
-/
namespace DFA
noncomputable section
open Finset
open Classical
variable {I X : Type} {k q m : ℕ}

def Over (A : Finset X) (u : List X) : Prop := ∀ a ∈ u, a ∈ A

lemma over_append {A : Finset X} {u v : List X} :
    Over A (u++v) ↔ Over A u ∧ Over A v := by
  simp only [Over,List.mem_append]
  constructor
  · exact fun h => ⟨fun a ha => h _ (.inl ha),fun a ha => h _ (.inr ha)⟩
  · exact fun h a ha => ha.elim (h.1 a) (h.2 a)

lemma Over.left {A : Finset X} {u v : List X} (h : Over A (u++v)) : Over A u :=
  (over_append.mp h).1

lemma Over.right {A : Finset X} {u v : List X} (h : Over A (u++v)) : Over A v :=
  (over_append.mp h).2

lemma over_cons {A : Finset X} {a : X} {u : List X} :
    Over A (a::u) ↔ a ∈ A ∧ Over A u := by simp [Over]

def Succeeds (ok : I → List X → Prop) (i : I) (w : List X) : Prop :=
  ∃ u v, w = u ++ v ∧ ok i u

lemma Succeeds.append {ok : I → List X → Prop} {i : I} {w : List X}
    (h : Succeeds ok i w) (v : List X) : Succeeds ok i (w ++ v) := by
  obtain ⟨s,r,rfl,h⟩ := h
  exact ⟨s,r++v,List.append_assoc _ _ _,h⟩

theorem descent (A : Finset X) (ne : A.Nonempty) (am : A.card ≤ m)
    (t : Finset I) (ht : t.card ≤ 2^q)
    (v : I → List X → ℕ) (ok : I → List X → Prop)
    (start : ∀ i ∈ t, v i [] ≤ k)
    (down : ∀ i ∈ t, ∀ u w, Over A u → Over A w → v i (u++w) ≤ v i u)
    (good : ∀ i ∈ t, ∀ u, Over A u → ¬ ok i u → ∃ a ∈ A, v i (u++[a]) < v i u) :
    ∃ w, w.length = (k+1)*(m*(q+1)) ∧ Over A w ∧ ∀ i ∈ t, Succeeds ok i w := by
  have hm := ne.card_pos.trans_le am
  have steps (n : ℕ) :
      ∃ w, w.length = n*(m*(q+1)) ∧ Over A w ∧
        ∀ i ∈ t, Succeeds ok i w ∨ v i w + n ≤ k := by
    induction n with
    | zero =>
      exact ⟨[],by simp,by simp [Over],fun i hi => .inr (start i hi)⟩
    | succ n ih =>
      obtain ⟨w,len,hw,prev⟩ := ih
      let test := fun i u a =>
        Over A (w++u) → ok i (w++u) ∨ v i ((w++u)++[a]) < v i (w++u)
      have prob (i : I) (it : i ∈ t) (u : List X) :
          (1:ℚ)/m ≤ (Law.uniform A ne).avg (fun a => bit (test i u a)) := by
        apply le_trans (b := (1:ℚ)/A.card)
        · exact one_div_le_one_div_of_le (by exact_mod_cast ne.card_pos)
            (by exact_mod_cast am)
        apply Law.atom ne
        by_cases h : Over A (w++u) ∧ ¬ok i (w++u)
        · obtain ⟨a,ha,hv⟩ := good i it _ h.1 h.2
          exact ⟨a,ha,fun _ => .inr hv⟩
        · obtain ⟨a,ha⟩ := ne
          exact ⟨a,ha,fun hu => .inl (by by_contra hn; exact h ⟨hu,hn⟩)⟩
      obtain ⟨b,bl,hb,hit⟩ := covers (Law.uniform A ne) t test hm ht prob
      change Over A b at hb
      refine ⟨w++b, by rw [List.length_append,len,bl,Nat.succ_mul],
        over_append.mpr ⟨hw,hb⟩,?_⟩
      intro i it
      rcases prev i it with pr|pr
      · exact .inl (pr.append b)
      obtain ⟨u,a,r,rfl,suc⟩ := hit i it
      have hu := hb.left
      obtain ⟨ha,hr⟩ := over_cons.mp hb.right
      have hwu := over_append.mpr ⟨hw,hu⟩
      rw [← List.append_assoc]
      rcases suc hwu with h|h
      · exact .inl ⟨_,_,rfl,h⟩
      right
      have hwa : Over A ((w++u)++[a]) := over_append.mpr ⟨hwu,by simp [Over,ha]⟩
      have h₁ := down i it w u hw hu
      have h₂ := down i it _ r hwa hr
      rw [List.append_assoc,List.singleton_append] at h₂
      omega
  obtain ⟨w,len,hw,all⟩ := steps (k+1)
  refine ⟨w,len,hw,?_⟩
  intro i it
  exact (all i it).resolve_right (by omega)

end
end DFA

/-!
Enter the union of closed components. The potential of a state is the
number of states accessible from it, which drops under a move without
a return. No components are identified across different tables.
-/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {A : Finset Word} {C : Finset E} {u : Word}

structure Core (t : Table E) (A : Finset Word) (C : Finset E) : Prop where
  ne : C.Nonempty
  stay : ∀ x ∈ C, ∀ a ∈ A, run t x a ∈ C
  edge : ∀ x ∈ C, ∀ y ∈ C, Graph t A x y

lemma Core.keep (h : Core t A C) (w : Built (acts A) u) {x : E} (hx : x ∈ C) :
    run t x u ∈ C := by
  induction w generalizing x with
  | nil => exact hx
  | letter ha => exact h.stay _ hx _ ha
  | cat _ _ ih₁ ih₂ => rw [run_append]; exact ih₂ (ih₁ hx)

def Inside (t : Table E) (A : Finset Word) (x : E) :=
  ∃ C : Finset E, Core t A C ∧ x ∈ C

lemma Inside.keep {x : E} (h : Inside t A x) (w : Built (acts A) u) :
    Inside t A (run t x u) := by
  obtain ⟨C,hC,hx⟩ := h
  exact ⟨C,hC,hC.keep w hx⟩

def pairs (A : Finset Word) := (A ×ˢ A).image fun p => p.1 ++ p.2

lemma pairs_mem {w : Word} : w ∈ pairs A ↔ ∃ a ∈ A, ∃ b ∈ A, a++b = w := by
  simp [pairs, and_assoc]

lemma pairs_built {w : Word} (h : w ∈ pairs A) : Built (acts A) w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := pairs_mem.mp h
  exact .cat (.letter ha) (.letter hb)

lemma pairs_all {w : List Word} (h : Over (pairs A) w) : Built (acts A) w.flatten :=
  .flatten (fun _ ha => pairs_built (h _ ha))

variable [Fintype E] {x y : E}

def forward (t : Table E) (A : Finset Word) (x : E) :=
  univ.filter fun y => Path (Graph t A) x y

@[simp] lemma mem_forward : y ∈ forward t A x ↔ Path (Graph t A) x y := by
  simp [forward]

lemma forward_mono (e : Path (Graph t A) x y) :
    forward t A y ⊆ forward t A x := by
  intro z hz
  exact mem_forward.mpr (e.trans (mem_forward.mp hz))

lemma forward_strict (e : Path (Graph t A) x y) (f : ¬ Path (Graph t A) y x) :
    (forward t A y).card < (forward t A x).card :=
  card_lt_card ⟨forward_mono e,fun h => f (mem_forward.mp (h (mem_forward.mpr .refl)))⟩

lemma forward_closed (full : Full t A) (h : ∀ y, Path (Graph t A) x y → Path (Graph t A) y x) :
    Inside t A x := by
  have hx : x ∈ forward t A x := mem_forward.mpr .refl
  refine ⟨forward t A x,⟨⟨x,hx⟩,?_,?_⟩,hx⟩
  · intro y hy a ha
    exact mem_forward.mpr ((mem_forward.mp hy).tail ⟨a,ha,rfl⟩)
  · intro y hy z hz
    have ey := mem_forward.mp hy
    have ez := mem_forward.mp hz
    exact full _ _ ((h _ ey).trans ez) ((h _ ez).trans ey)

lemma exiting (full : Full t A) (h : ¬ Inside t A x) :
    ∃ w ∈ pairs A, (forward t A (run t x w)).card < (forward t A x).card := by
  by_contra no
  apply h
  apply forward_closed full
  intro y p
  induction p with
  | refl => exact .refl
  | @tail y z xy yz yx =>
    by_contra zx
    obtain ⟨a,ha,e⟩ := full x y xy yx
    obtain ⟨b,hb,rfl⟩ := yz
    apply no
    refine ⟨a++b,pairs_mem.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩
    rw [run_append,e]
    exact forward_strict (xy.tail ⟨b,hb,rfl⟩) zx

def exitCost (k m : ℕ) := (k+1)*(m*m*(k*k*2+k+1))*2+1

theorem enter_all {k m l : ℕ} {R : Word} (he : Fintype.card E ≤ k)
    (ma : Marks (acts A) R) (sz : A.card ≤ m) (sh : Short A l) (full : ∀ t : Table E, Full t A) :
    ∃ B : Word, B ≠ [] ∧ Built (acts A) B ∧ B.length ≤ exitCost k m * l ∧
      ∀ (t : Table E) x, Inside t A (run t x B) := by
  have ne : (pairs A).Nonempty := ⟨R++R,pairs_mem.mpr ⟨R,ma.1,R,ma.1,rfl⟩⟩
  have pc : (pairs A).card ≤ m*m := by
    apply le_trans card_image_le
    rw [card_product]
    exact Nat.mul_le_mul sz sz
  let pos := fun (i : Table E × E) (w : List Word) => run i.1 i.2 w.flatten
  let v := fun i u => (forward i.1 A (pos i u)).card
  let ok := fun i u => Inside i.1 A (pos i u)
  have fit := (Fits.tables he).prod (Fits.state he)
  have dec (i : Table E × E) (_ : i ∈ (univ : Finset _)) (u w : List Word)
      (_ : Over (pairs A) u) (hw : Over (pairs A) w) : v i (u++w) ≤ v i u := by
    dsimp only [v,pos]
    rw [List.flatten_append,run_append]
    exact Finset.card_le_card (forward_mono ((pairs_all hw).path i.1 _))
  have prog (i : Table E × E) (_ : i ∈ (univ : Finset _)) (u : List Word)
      (_ : Over (pairs A) u) (no : ¬ok i u) :
      ∃ a ∈ pairs A, v i (u++[a]) < v i u := by
    obtain ⟨a,ha,e⟩ := exiting (full i.1) no
    refine ⟨a,ha,?_⟩
    simp only [v,pos,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,run_append]
    exact e
  obtain ⟨w,len,hw,hit⟩ := descent (pairs A) ne pc _ fit.all v ok
    (fun i _ => upper_card he _) dec prog
  let a := false :: R
  have ha : a ∈ A := ma.2 false
  refine ⟨w.flatten++a,by simp [a],.cat (pairs_all hw) (.letter ha),?_,?_⟩
  · have bound : w.flatten.length ≤ w.length * (2*l) := by
      apply flatten_length_le
      intro z hz
      obtain ⟨f,hf,g,hg,rfl⟩ := pairs_mem.mp (hw _ hz)
      rw [List.length_append, two_mul]
      exact Nat.add_le_add (sh _ hf) (sh _ hg)
    rw [List.length_append,exitCost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc _ 2,← len]
    exact Nat.add_le_add bound (sh _ ha)
  · intro t x
    obtain ⟨u,r,rfl,h⟩ := hit (t,x) (mem_univ _)
    rw [List.flatten_append,List.append_assoc,run_append]
    exact Inside.keep h (.cat (pairs_all hw.right) (.letter ha))

end
end DFA
