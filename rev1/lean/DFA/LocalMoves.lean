import DFA.StoppedWalk
import DFA.Averages

/-!
# Alphabet replacement and tests on closed components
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

/-! Finite mixing within a closed component. Choose the point where the
    next column is smallest. From every other point some letter hits it. -/
namespace DFA
noncomputable section
open Finset
open Classical

def walk (L : Law Word) : ℕ → Law Word
  | 0 => .point []
  | n+1 => L.bind fun a => (walk L n).map (fun v => a++v)

variable {E : Type} {t : Table E} {A : Finset Word} {C : Finset E} {l k m n : ℕ}

lemma walk_ok (ne : A.Nonempty) (sh : Short A l) {v : Word}
    (h : (walk (Law.uniform A ne) n).ok v) :
    Built (acts A) v ∧ v.length ≤ n*l := by
  induction n generalizing v with
  | zero =>
    change v=[] at h
    subst v
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,w,hw,rfl⟩ := h
    obtain ⟨bw,sw⟩ := ih hw
    have sa := sh a ha
    refine ⟨.cat (.letter ha) bw,?_⟩
    rw [List.length_append,Nat.succ_mul]
    omega

def Osc (C : Finset E) (f : E → ℚ) (d : ℚ) :=
  ∀ x ∈ C, ∀ y ∈ C, f x - f y ≤ d

lemma Core.contract (h : Core t A C) (ne : A.Nonempty) (hm : A.card ≤ m)
    {f : E → ℚ} {d : ℚ} (osc : Osc C f d) :
    Osc C (fun x => (Law.uniform A ne).avg (fun a => f (run t x a))) ((1-(1:ℚ)/m)*d) := by
  intro x hx y hy
  let U := Law.uniform A ne
  obtain ⟨z,hz,min⟩ := C.exists_min_image f h.ne
  have nn : 0 ≤ d := by simpa using osc z hz z hz
  have low : f z ≤ U.avg (fun a => f (run t y a)) :=
    U.lower fun a ha => min _ (h.stay _ hy a ha)
  let g := fun a => f z + d - f (run t x a)
  have gn (a : Word) (ha : a ∈ A) : 0 ≤ g a := by
    unfold g
    linarith [osc _ (h.stay _ hx a ha) _ hz]
  obtain ⟨a,ha,e⟩ := h.edge _ hx _ hz
  have s : d ≤ A.card * U.avg g := by
    have dga : d = g a := by unfold g; rw [e]; ring
    rw [dga]
    exact Law.summand_le ne gn ha
  have mpos : (0:ℚ) < m := by exact_mod_cast ne.card_pos.trans_le hm
  have gpos : 0 ≤ U.avg g := U.lower gn
  have lo : (1:ℚ)/m*d ≤ U.avg g := by
    have b := s.trans (mul_le_mul_of_nonneg_right
      (show (A.card:ℚ) ≤ m by exact_mod_cast hm) gpos)
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ mpos).mpr (by rwa [mul_comm])
  have eavg : U.avg g = f z + d - U.avg (fun b => f (run t x b)) := by
    unfold g
    rw [U.sub,U.fixed]
  change U.avg (fun a => f (run t x a)) - U.avg (fun a => f (run t y a)) ≤ _
  rw [sub_mul,one_mul]
  linarith only [eavg,lo,low]

def column (t : Table E) (L : Law Word) (P : E → Prop) (x : E) :=
  L.avg (fun v => bit (P (run t x v)))

lemma column_succ (t : Table E) (L : Law Word) (P : E → Prop) (n : ℕ) :
    column t (walk L (n+1)) P =
      fun x => L.avg (fun a => column t (walk L n) P (run t x a)) := by
  funext x
  change L.avg (fun a => (walk L n).avg (fun v => bit (P (run t x (a++v))))) = _
  simp only [run_append,column]

lemma Core.osc_walk (h : Core t A C) (ne : A.Nonempty) (hm : A.card ≤ m)
    (P : E → Prop) (n : ℕ) :
    Osc C (column t (walk (Law.uniform A ne) n) P) ((1-(1:ℚ)/m)^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro x _ y _
    change bit (P x) - bit (P y) ≤ 1
    linarith [bit_le (P x),bit_nonneg (P y)]
  | succ n ih =>
    rw [column_succ,pow_succ']
    exact h.contract ne hm ih

def mixLaw {A : Finset Word} (ne : A.Nonempty) (k m : ℕ) :=
  walk (Law.uniform A ne) (m*diagonal k)

lemma Core.mixes (h : Core t A C) (ne : A.Nonempty) (hm : A.card ≤ m) (hk : 0 < k)
    (P : E → Prop) : Osc C (column t (mixLaw ne k m) P) ((1:ℚ)/diagonal k) := by
  intro x hx y hy
  exact (h.osc_walk ne hm P _ x hx y hy).trans
    (sample_decay (ne.card_pos.trans_le hm) (diagonal_pos hk))

end
end DFA

/-! An exact one-count on each sampled word determines an integer size.
    We use oscillation and a bad-event bound, without stationarity. -/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {I J C : Finset E} {k m : ℕ}
  {A : Finset Word} {P : E → Prop} {L : Law Word}

def hits (t : Table E) (I : Finset E) (P : E → Prop) (v : Word) :=
  ∑ x ∈ I, bit (P (run t x v))

lemma hits_le (t : Table E) (I : Finset E) (P : E → Prop) (v : Word) :
    hits t I P v ≤ I.card := by
  calc
    _ ≤ ∑ _x ∈ I, (1:ℚ) := sum_le_sum fun x _ => bit_le _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

lemma hits_nonneg (t : Table E) (I : Finset E) (P : E → Prop) (v : Word) :
    0 ≤ hits t I P v := sum_nonneg fun _ _ => bit_nonneg _

lemma avg_hits (t : Table E) (I : Finset E) (P : E → Prop) (L : Law Word) :
    L.avg (hits t I P) = ∑ x ∈ I, column t L P x :=
  L.sum I (fun x v => bit (P (run t x v)))

lemma avg_count {bad : Word → Prop} {δ : ℚ}
    (hi : I.card ≤ k) (h : ∀ v, hits t I P v ≠ 1 → bad v)
    (small : L.avg (fun v => bit (bad v)) ≤ δ) :
    1-δ ≤ L.avg (hits t I P) ∧ L.avg (hits t I P) ≤ 1 + k*δ := by
  have hk : (I.card:ℚ) ≤ k := by exact_mod_cast hi
  have hk' : (0:ℚ) ≤ k := by positivity
  constructor
  · have key := L.mono (f := fun v => 1 - bit (bad v)) (g := hits t I P) (by
      intro v _
      dsimp only
      by_cases hb : bad v
      · rw [bit_true hb,sub_self]
        exact hits_nonneg _ _ _ _
      · rw [bit_false hb,sub_zero]
        exact (of_not_not (fun hn => hb (h v hn))).ge)
    rw [L.sub,L.fixed] at key
    exact (sub_le_sub_left small 1).trans key
  · have key := L.mono (f := hits t I P) (g := fun v => 1 + k*bit (bad v)) (by
      intro v _
      dsimp only
      by_cases hb : bad v
      · rw [bit_true hb,mul_one]
        exact (hits_le _ _ _ _).trans (hk.trans (le_add_of_nonneg_left (by norm_num)))
      · rw [bit_false hb,mul_zero,add_zero]
        exact (of_not_not (fun hn => hb (h v hn))).le)
    rw [L.add,L.scale,L.fixed] at key
    exact key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left small hk'))

lemma count_interval {bad : Word → Prop} {δ a : ℚ}
    (hi : I.card ≤ k) (sub : I ⊆ C) (h : ∀ v, hits t I P v ≠ 1 → bad v)
    (small : L.avg (fun v => bit (bad v)) ≤ δ) (nn : 0 ≤ δ)
    (bounds : ∀ x ∈ C, a ≤ column t L P x ∧ column t L P x ≤ a + δ) :
    1-(I.card:ℚ)*a ≤ ((k:ℚ)+1)*δ ∧ (I.card:ℚ)*a-1 ≤ k*δ := by
  obtain ⟨lo,up⟩ := avg_count hi h small
  rw [avg_hits] at lo up
  have h₁ : ∑ _x ∈ I, a ≤ ∑ x ∈ I, column t L P x :=
    sum_le_sum fun x hx => (bounds x (sub hx)).1
  have h₂ : ∑ x ∈ I, column t L P x ≤ ∑ _x ∈ I, (a+δ) :=
    sum_le_sum fun x hx => (bounds x (sub hx)).2
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (show (I.card:ℚ) ≤ k by exact_mod_cast hi) nn
  constructor <;> linarith

lemma close_sizes {r s : ℕ} {a : ℚ} (hk : 0 < k) (hr : r ≤ k) (hs : s ≤ k)
    (h : 1-(r:ℚ)*a ≤ ((k:ℚ)+1)*(1/diagonal k))
    (g : (s:ℚ)*a-1 ≤ k*((1:ℚ)/diagonal k)) : s ≤ r := by
  let δ := (1:ℚ)/diagonal k
  have hd := diagonal_pos hk
  have nn : 0 ≤ δ := by unfold δ; positivity
  have k1 : (1:ℚ) ≤ k := by exact_mod_cast hk
  have K : (s:ℚ) - r ≤ (k:ℚ)*(((k:ℚ)+1)*δ) + k*(k*δ) := by
    have u : s * (1-(r:ℚ)*a) ≤ k*(((k:ℚ)+1)*δ) :=
      (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ s)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
    have v : r * ((s:ℚ)*a-1) ≤ k*(k*δ) :=
      (mul_le_mul_of_nonneg_left g (by positivity : (0:ℚ) ≤ r)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity))
    nlinarith only [u,v]
  have ident : (k:ℚ)*k*δ = 1/8 := by
    unfold δ diagonal
    push_cast
    field_simp
    ring
  have kp : (0:ℚ) ≤ k*δ := by positivity
  have less : (s:ℚ) < r + 1 := by
    nlinarith only [K,ident,mul_le_mul_of_nonneg_left k1 kp]
  have hn : s < r+1 := by exact_mod_cast less
  omega

variable [Fintype E]

lemma same_size (hk : 0 < k) (he : Fintype.card E ≤ k) (ne : A.Nonempty)
    (hm : A.card ≤ m) (hc : Core t A C) (hi : I ⊆ C) (hj : J ⊆ C) (P : E → Prop)
    (small : (mixLaw ne k m).avg (fun v =>
      bit (¬(hits t I P v = 1 ∧ hits t J P v = 1))) ≤ 1/diagonal k) :
    I.card = J.card := by
  let δ := (1:ℚ)/diagonal k
  let f := column t (mixLaw ne k m) P
  obtain ⟨z,hz,min⟩ := C.exists_min_image f hc.ne
  have bounds (x : E) (hx : x ∈ C) : f z ≤ f x ∧ f x ≤ f z + δ :=
    ⟨min _ hx,by
      have d : f x - f z ≤ δ := hc.mixes ne hm hk P x hx z hz
      linarith⟩
  have hd := diagonal_pos hk
  have nn : 0 ≤ δ := by unfold δ; positivity
  let bad := fun v => ¬(hits t I P v = 1 ∧ hits t J P v = 1)
  have a := count_interval (bad:=bad) (upper_card he I) hi
    (t:=t) (P:=P) (fun _ no h => no h.1) small nn bounds
  have b := count_interval (bad:=bad) (upper_card he J) hj
    (t:=t) (P:=P) (fun _ no h => no h.2) small nn bounds
  exact Nat.le_antisymm (close_sizes hk (upper_card he J) (upper_card he I) b.1 a.2)
    (close_sizes hk (upper_card he I) (upper_card he J) a.1 b.2)

end
end DFA

/-! A polynomial menu of tests on every closed component. Three extra
    tests ensure that the final binary prefix has the required form. -/
namespace DFA
noncomputable section
open Finset
open Classical

def sampleSize (k : ℕ) := diagonal k * (k*k*2 + (k+(k+(k+k))) + 1)
def testSize (k : ℕ) := 3 + sampleSize k
def testCost (k m : ℕ) := 1 + exitCost k m + m*diagonal k

variable {E : Type} {A F : Finset Word} {k m l : ℕ}

structure Tests (E : Type) (A F : Finset Word) : Prop where
  ne : F.Nonempty
  built : ∀ v ∈ F, Built (acts A) v
  compare : ∀ (t : Table E) (C : Finset E), Core t A C →
    ∀ I J : Finset E, I ⊆ C → J ⊆ C → ∀ P : E → Prop,
    (∀ f ∈ F, hits t I P f = 1 ∧ hits t J P f = 1) → I.card = J.card

variable [Fintype E]

/-- We may request every subset as the target of a count. -/
lemma Fits.pred (he : Fintype.card E ≤ k) : Fits (Set E) k := by
  unfold Fits
  rw [Fintype.card_set]
  exact Nat.pow_le_pow_right (by decide) he

abbrev MixTask (E : Type) := Table E × Finset E × Finset E × Finset E × Set E

def compareTest (A : Finset Word) (i : MixTask E) (v : Word) : Prop :=
  let (t,C,I,J,P) := i
  Core t A C → I ⊆ C → J ⊆ C → I.card ≠ J.card →
    ¬ (hits t I P v = 1 ∧ hits t J P v = 1)

lemma compare_prob (hk : 0 < k) (he : Fintype.card E ≤ k) (ne : A.Nonempty)
    (hm : A.card ≤ m) (i : MixTask E) :
    (1:ℚ)/diagonal k ≤ (mixLaw ne k m).avg (fun v => bit (compareTest A i v)) := by
  obtain ⟨t,C,I,J,P⟩ := i
  by_cases h : Core t A C ∧ I ⊆ C ∧ J ⊆ C ∧ I.card ≠ J.card
  · by_contra! lt
    have lower : (mixLaw ne k m).avg (fun v =>
        bit (¬(hits t I P v = 1 ∧ hits t J P v = 1))) ≤ (1:ℚ)/diagonal k :=
      le_trans ((mixLaw ne k m).mono fun _ _ => bit_mono fun hn _ _ _ _ => hn) lt.le
    exact h.2.2.2 (same_size hk he ne hm h.1 h.2.1 h.2.2.1 P lower)
  · apply Law.lower
    intro w _
    have hit : compareTest A (t,C,I,J,P) w :=
      fun hc hi hj hd => (h ⟨hc,hi,hj,hd⟩).elim
    rw [bit_true hit]
    exact inverse_le_one (diagonal_pos hk)

theorem test_menu {R : Word} (hk : 0 < k) (he : Fintype.card E ≤ k)
    (ma : Marks (acts A) R) (sz : A.card ≤ m) (sh : Short A l) (full : ∀ t : Table E, Full t A) :
    ∃ (T : Word) (F : Finset Word), T ≠ [] ∧ Marks (acts F) T ∧
      (∀ (t : Table E) x, Inside t A (run t x T)) ∧
      F.card ≤ testSize k ∧ Short F (testCost k m * l) ∧ Tests E A F := by
  have ne : A.Nonempty := ⟨R,ma.1⟩
  obtain ⟨B,nb,bb,bl,bh⟩ := enter_all he ma sz sh full
  have s := Fits.set he
  have fit : Fits (MixTask E) (k*k*2+(k+(k+(k+k)))) :=
    (Fits.tables he).prod (s.prod (s.prod (s.prod (Fits.pred he))))
  obtain ⟨w,len,ok,hit⟩ := covers_static (mixLaw ne k m) _ (compareTest A)
    (diagonal_pos hk) fit.all (fun i _ => compare_prob hk he ne sz i)
  let T := R++B
  let F := marks T ∪ w.toFinset
  have tm : Marks (acts F) T :=
    ⟨mem_union.mpr (.inl (has_marks T).1),fun a => mem_union.mpr (.inl ((has_marks T).2 a))⟩
  have letters (f : Word) (hf : f ∈ F) :
      Built (acts A) f ∧ f.length ≤ testCost k m * l := by
    rw [testCost,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    rcases mem_union.mp hf with hf|hf
    · have form : ∃ u ∈ A, f = u++B := by
        rcases mem_marks.mp hf with rfl|⟨a,rfl⟩
        · exact ⟨R,ma.1,rfl⟩
        · exact ⟨a::R,ma.2 a,rfl⟩
      obtain ⟨u,hu,rfl⟩ := form
      refine ⟨.cat (.letter hu) bb,?_⟩
      rw [List.length_append]
      exact (Nat.add_le_add (sh _ hu) bl).trans (Nat.le_add_right _ _)
    · obtain ⟨built,le⟩ := walk_ok ne sh (ok f (List.mem_toFinset.mp hf))
      exact ⟨built,le.trans (Nat.le_add_left _ _)⟩
  refine ⟨T,F,by simp [T,nb],tm,?_,?_,fun f hf => (letters _ hf).2,
    ⟨⟨T,tm.1⟩,fun f hf => (letters _ hf).1,?_⟩⟩
  · intro t x
    rw [show T = R++B from rfl,run_append]
    exact bh t _
  · apply le_trans (card_union_le _ _)
    apply Nat.add_le_add (card_marks _)
    exact (List.toFinset_card_le _).trans len.le
  · intro t C hc I J hi hj P hall
    by_contra bad
    obtain ⟨v,hv,test⟩ := hit (t,C,I,J,P) (mem_univ _)
    exact test hc hi hj bad (hall v (mem_union.mpr (.inr (List.mem_toFinset.mpr hv))))

end
end DFA
