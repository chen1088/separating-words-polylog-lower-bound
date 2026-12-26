import SWP.S08OrbitComparisons.Branches.TwoEnds

/-! # All intermediate comparisons on the actual right action -/

namespace SWP.Trials
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target target_one target_mul target_perm)
open SWP.Affine (gp gp_add)
open SWP.TwoEnds (Scene)
open SWP.CosetReader (Wire)
open SWP.WordMerge (copies)
variable {a b c d e f h k l m n p r s t u C Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω : Type}
  {I : Ω → ι → Bool} {i j y : Fin d} {W : Fin c → PositiveWord b} {P V Z : PositiveWord b}

def pos (A : Action G d) (g : Fin n) (i : Fin d) (t : Nat) :=
  target A (gp G g t) i

theorem start (A : Action G d) (g i) : pos A g i 0 = i := target_one A i

theorem step (A : Action G d) (g i t) : pos A g i (t+1) = target A g (pos A g i t) :=
  target_mul A _ _ _

theorem advance (A : Action G d) (g i t u) :
    pos A g (pos A g i t) u = pos A g i (t+u) := by
  unfold pos
  rw [gp_add,target_mul]

theorem permute (A : Action G d) (g i t u) :
    pos A g (pos A g i t) u = pos A g (pos A g i u) t := by
  rw [advance,advance,Nat.add_comm]

theorem inject (h : pos A g i t = pos A g j t) : i = j :=
  target_perm A (gp G g t) i j h

def Period (A : Action G d) (g : Fin n) (i : Fin d) (p : Nat) :=
  0 < p ∧ pos A g i p = i ∧ ∀ t, 0 < t → t < p → pos A g i t ≠ i

def Checks (A : Action G d) (z g : Fin n) (i : Fin d) (p : Nat) :=
  ∀ t, t ≤ p → pos A (G.mul z g) i t = pos A g i t

def Fixed (A : Action G d) (z g : Fin n) (i : Fin d) (p : Nat) :=
  ∀ t, t < p → target A z (pos A g i t) = pos A g i t

def Accept (A : Action G d) (z g : Fin n) (i y : Fin d) (p : Nat) :=
  Period A g i p ∧ (∃ j : Fin p, pos A g i j.val = y) ∧ Checks A z g i p

theorem compare (prev : pos A (G.mul z g) i t = pos A g i t) :
    pos A (G.mul z g) i (t+1) = pos A g i (t+1) ↔
      target A z (pos A g i t) = pos A g i t := by
  rw [step,step,prev,target_mul]
  exact ⟨fun h => target_perm A g _ _ h,congrArg (target A g)⟩

theorem matches_iff : Checks A z g i p ↔ Fixed A z g i p := by
  constructor
  · intro h t lt
    exact (compare (h t (Nat.le_of_lt lt))).mp (h _ lt)
  intro h t le
  induction t with
  | zero => rw [start,start]
  | succ t ih =>
    exact (compare (ih (Nat.le_trans (Nat.le_succ _) le))).mpr (h _ le)

theorem complete_iff :
    Accept A z g i y p ↔
      Period A g i p ∧ (∃ j : Fin p, pos A g i j.val = y) ∧ Fixed A z g i p :=
  ⟨fun a => ⟨a.1,a.2.1,matches_iff.mp a.2.2⟩,
   fun a => ⟨a.1,a.2.1,matches_iff.mpr a.2.2⟩⟩

theorem Accept.trial (a : Accept A z g i y p) :
    target A (G.mul (gp G (G.mul z g) p) z) i = i := by
  rw [target_mul]
  have e := (matches_iff.mp a.2.2) 0 a.1.1
  rw [start] at e
  change target A z (pos A (G.mul z g) i p) = i
  rw [a.2.2 p (Nat.le_refl _),a.1.2.1,e]

/-! ## A unique successor index anchored at the named point -/

theorem Period.shift (h : Period A g i p) (m) : Period A g (pos A g i m) p := by
  refine ⟨h.1,?_,?_⟩
  · rw [permute,h.2.1]
  intro t pos lt e
  rw [permute] at e
  exact h.2.2 t pos lt (inject e)

theorem Fixed.next (h : Fixed A z g i p) (e : Period A g i p) :
    Fixed A z g (target A g i) p := by
  intro t lt
  have a : target A g i = pos A g i 1 := by rw [step,start]
  rw [a,advance,Nat.add_comm 1]
  rcases Nat.eq_or_lt_of_le lt with eq|b
  · rw [show t+1 = p from eq,e.2.1]
    have f := h 0 e.1
    rw [start] at f
    exact f
  exact h _ b

theorem Fixed.shift (h : Fixed A z g i p) (e : Period A g i p) (m) :
    Fixed A z g (pos A g i m) p := by
  induction m with
  | zero => rw [start]; exact h
  | succ m ih => rw [step]; exact ih.next (e.shift m)

theorem Period.return_to (h : Period A g i p) (s : Fin p) :
    ∃ t : Fin p, pos A g (pos A g i s.val) t.val = i := by
  by_cases e : s.val = 0
  · refine ⟨s,?_⟩
    rw [e,start,start]
  obtain ⟨t,eq⟩ := SWP.gap (Nat.le_of_lt s.isLt)
  have lt : t < p := by
    rw [← eq,Nat.add_comm]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero e)
  exact ⟨⟨t,lt⟩,by rw [advance,eq,h.2.1]⟩

theorem Period.distinct (h : Period A g i p) (s t : Fin p)
    (lt : s.val < t.val) : pos A g i s.val ≠ pos A g i t.val := by
  obtain ⟨r,eq⟩ := SWP.gap (Nat.le_of_lt lt)
  have posr : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.add_zero] at eq
    exact Nat.ne_of_lt lt eq
  have small : r < p := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)) t.isLt
  intro same
  rw [← eq,← advance] at same
  exact (h.shift _).2.2 r posr small same.symm

theorem Period.unique (h : Period A g i p) {s t : Fin p}
    (eq : pos A g i s.val = pos A g i t.val) : s = t := by
  rcases Nat.lt_trichotomy s.val t.val with l|e|l
  · exact (h.distinct _ _ l eq).elim
  · exact Fin.ext e
  exact (h.distinct _ _ l eq.symm).elim

theorem simultaneous :
    Accept A z g i y p ↔
      Period A g y p ∧ Fixed A z g y p ∧ ∃ j : Fin p, pos A g y j.val = i := by
  constructor
  · intro e
    obtain ⟨per,⟨j,rfl⟩,h⟩ := complete_iff.mp e
    exact ⟨per.shift _,h.shift per _,per.return_to j⟩
  rintro ⟨per,h,j,rfl⟩
  exact complete_iff.mpr ⟨per.shift _,per.return_to j,h.shift per _⟩

def At (A : Action G d) (z g : Fin n) (i y : Fin d) (t : Fin p) :=
  Accept A z g i y p ∧ pos A g y t.val = i

theorem unique {s t : Fin p} (a : At A z g i y s) (b : At A z g i y t) : s = t :=
  (simultaneous.mp a.1).1.unique (a.2.trans b.2.symm)

theorem locate (h : Accept A z g i y p) : ∃ t : Fin p, At A z g i y t := by
  obtain ⟨j,e⟩ := (simultaneous.mp h).2.2
  exact ⟨j,h,e⟩

/-! ## All starts and the last right slot in the actual trial unit -/

def part (P V : PositiveWord b) (l) := copies P l ++ V

def unit (P V : PositiveWord b) (l p) := copies (part P V l) p ++ copies P l

def trial (P V : PositiveWord b) (l p t) := copies (unit P V l p) (2*t)

def boundary (P V : PositiveWord b) (l j) := copies (part P V l) j

theorem part_value (G : FinGroup n) (S : Fin b → Fin n) (P V l) :
    evalPositive G S (part P V l) =
      G.mul (gp G (evalPositive G S P) l) (evalPositive G S V) := by
  rw [part,word_eval_append,Prepare.value]

theorem unit_value (G : FinGroup n) (S : Fin b → Fin n) (P V l p) :
    evalPositive G S (unit P V l p) =
    G.mul (gp G (G.mul (gp G (evalPositive G S P) l) (evalPositive G S V)) p)
      (gp G (evalPositive G S P) l) := by
  rw [unit,word_eval_append,Prepare.value,Prepare.value,part_value]

theorem boundary_value (G : FinGroup n) (S : Fin b → Fin n) (P V l j) :
    evalPositive G S (boundary P V l j) =
      gp G (G.mul (gp G (evalPositive G S P) l) (evalPositive G S V)) j := by
  rw [boundary,Prepare.value,part_value]

theorem head (Z : PositiveWord b) (t) : copies Z (t+1) = Z ++ copies Z t := by
  rw [Nat.add_comm,Prepare.block]
  rfl

theorem slot (P V : PositiveWord b) (pl : 0 < l) (le : t ≤ p) :
    TwoEnds.Slot true (unit P V l p) P (boundary P V l t) := by
  obtain ⟨j,rfl⟩ := SWP.gap le
  change ∃ z, _ = _ ++ (P++z)
  rw [unit,Prepare.block,Transport.assoc,boundary]
  cases l with
  | zero => exact (Nat.lt_irrefl _ pl).elim
  | succ l =>
    cases j with
    | zero =>
      rw [copies,head P]
      exact ⟨_,rfl⟩
    | succ j =>
      rw [head,part,head P,Transport.assoc P,Transport.assoc P,Transport.assoc P]
      exact ⟨_,rfl⟩

theorem last (P V : PositiveWord b) (pl : 0 < l) (p) :
    TwoEnds.Slot false (unit P V l p) P [] := by
  cases l with
  | zero => exact (Nat.lt_irrefl _ pl).elim
  | succ l =>
    change ∃ z, _ = (z++P)++[]
    refine ⟨copies (part P V (l+1)) p ++ copies P l,?_⟩
    rw [unit,copies,Transport.tail,Transport.assoc]

theorem repeat_fix (e : target A g i = i) (m) : target A (gp G g m) i = i := by
  induction m with
  | zero => exact target_one _ _
  | succ m ih => rw [gp,target_mul,ih,e]

theorem Accept.fixed (h : Accept A (gp G (evalPositive G S P) l)
    (evalPositive G S V) i y p) (t) : target A (evalPositive G S (Trials.trial P V l p t)) i = i := by
  rw [Trials.trial,Prepare.value]
  apply repeat_fix
  rw [unit_value]
  exact h.trial

theorem halves (P V : PositiveWord b) (l p t) :
    trial P V l p t = copies (unit P V l p) t ++ copies (unit P V l p) t := by
  rw [trial,Nat.succ_mul 1,Nat.one_mul,Prepare.block]

theorem size (P V : PositiveWord b) (l p t) :
    (trial P V l p t).length = 2*t*(p*(l*P.length + V.length)+l*P.length) := by
  rw [trial,WordMerge.copies_length,unit,List.length_append,WordMerge.copies_length,
    WordMerge.copies_length,part,List.length_append,WordMerge.copies_length]

section
open CosetReader (Value)
variable {X : Ω → Scene W d T Y} {f₀ f₁ : Ω → Fin d} {R₀ : Ω → Fin d → Fin d}

/-! ## Recovering the unknown origin and comparing the power tables to the boundaries -/

def power (X : Scene W d T Y) (V t i) := pos X.act (X.val V) i t

def reset (X : Scene W d T Y) (P l) := gp X.G (X.val P) l

def clock (X : Scene W d T Y) (P V l t) :=
  pos X.act (X.G.mul (reset X P l) (X.val V)) X.origin t

def route (X : Scene W d T Y) (V t) := power X V t X.origin

def tested (X : Scene W d T Y) (P V l y p) :=
  Accept X.act (reset X P l) (X.val V) X.origin y p

def tagged (X : Scene W d T Y) (P V l y) (t : Fin p) :=
  At X.act (reset X P l) (X.val V) X.origin y t

theorem same (a : Value I h f₀) (b : Value I h f₁) (le : d ≤ 2^k) :
    Wire I (h+1+k) (fun x => f₀ x = f₁ x) := by
  have t := CosetReader.any (F:=fun i x => f₀ x = i ∧ f₁ x = i)
    le (fun i => (a i).both (b i))
  apply t.congr
  intro x
  exact ⟨fun ⟨_,e,f⟩ => e.trans f.symm,fun e => ⟨_,e,rfl⟩⟩

theorem lookup (a : Value I h f₀) (b : ∀ i, Value I h (fun x => R₀ x i))
    (le : d ≤ 2^k) : Value I (h+1+k) (fun x => R₀ x (f₀ x)) := by
  intro j
  have t := CosetReader.any (F:=fun i x => f₀ x = i ∧ R₀ x i = j)
    le (fun i => (a i).both (b i j))
  apply t.congr
  intro x
  exact ⟨fun ⟨i,e,f⟩ => (congrArg (R₀ x) e).trans f,fun e => ⟨_,rfl,e⟩⟩

structure Watch (I : Ω → ι → Bool) (h : Nat) (X : Ω → Scene W d T Y)
    (P V : PositiveWord b) (l p : Nat) : Prop where
  table : ∀ t, t ≤ p → ∀ i, Value I h (fun x => power (X x) V t i)
  visits : ∀ t, t ≤ p → Value I h (fun x => clock (X x) P V l t)

theorem Watch.home (obs : Watch I h X P V l p) : Value I h (fun x => (X x).origin) :=
  (obs.visits 0 (Nat.zero_le _)).congr (fun _ => start _ _ _)

theorem Watch.road (obs : Watch I h X P V l p) (le : d ≤ 2^k) (t) (ht : t ≤ p) :
    Value I (h+1+k) (fun x => route (X x) V t) :=
  lookup (R₀:=fun x => power (X x) V t) obs.home (obs.table _ ht) le

def checkDepth (h k : Nat) := h+1+k+1+k

theorem Watch.back (obs : Watch I h X P V l p) (le : d ≤ 2^k) (t) (ht : t ≤ p) :
    Wire I (checkDepth h k) (fun x => route (X x) V t = (X x).origin) :=
  same (obs.road le t ht) (obs.home.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))) le

theorem Watch.equal (obs : Watch I h X P V l p) (le : d ≤ 2^k) (t) (ht : t ≤ p) :
    Wire I (checkDepth h k) (fun x => clock (X x) P V l t = route (X x) V t) :=
  same ((obs.visits t ht).mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
    (obs.road le t ht) le

/-! ## A logarithmic-depth test with no early return and every boundary compared -/

def row (h k : Nat) := checkDepth h k+1+1+k

def levels (h k : Nat) := row h k+1+1+1

theorem pad (h k) : checkDepth h k ≤ row h k :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))

theorem Watch.test (obs : Watch I h X P V l p) (posp : 0 < p) (le : d ≤ 2^k)
    (fit : p+1 ≤ 2^k) (y) : Wire I (row h k+1+1)
      (fun x => tested (X x) P V l y p) := by
  have count := Nat.le_trans (Nat.le_succ p) fit
  have no := CosetReader.all (F:=fun t : Fin p => fun x =>
    t.val = 0 ∨ ¬route (X x) V t.val = (X x).origin) count
    (fun t => (Wire.constant I _ (t.val = 0)).either
      (obs.back le _ (Nat.le_of_lt t.isLt)).neg)
  have full := (obs.back le _ (Nat.le_refl p)).mono (pad h k)
  have at_y := CosetReader.any (F:=fun t : Fin p => fun x =>
    route (X x) V t.val = y) count
    (fun t => (obs.road le _ (Nat.le_of_lt t.isLt) y).mono
      (show h+1+k ≤ checkDepth h k+1+1 from Nat.le_trans
        (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ k))
        (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
  have checks := CosetReader.all (F:=fun t : Fin (p+1) => fun x =>
    clock (X x) P V l t.val = route (X x) V t.val) fit
    (fun t => (obs.equal le _ (Nat.le_of_lt_succ t.isLt)).mono
      (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
  apply ((full.both no).both (at_y.both checks)).congr
  intro x
  constructor
  · rintro ⟨⟨back,e⟩,hit,ok⟩
    refine ⟨⟨posp,back,?_⟩,hit,fun t le => ok ⟨t,Nat.succ_le_succ le⟩⟩
    intro t h l
    exact (e ⟨t,l⟩).elim (fun a => (Nat.ne_of_gt h a).elim) id
  rintro ⟨⟨_,back,e⟩,hit,ok⟩
  refine ⟨⟨back,?_⟩,hit,fun t => ok _ (Nat.le_of_lt_succ t.isLt)⟩
  intro t
  by_cases a : t.val = 0
  · exact .inl a
  exact .inr (e _ (Nat.pos_of_ne_zero a) t.isLt)

theorem Watch.at_index (obs : Watch I h X P V l p) (le : d ≤ 2^k)
    (fit : p+1 ≤ 2^k) (y) (t : Fin p) :
    Wire I (levels h k) (fun x => tagged (X x) P V l y t) := by
  have bit := same (obs.table t.val (Nat.le_of_lt t.isLt) y) obs.home le
  have step : h+1+k ≤ checkDepth h k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  exact (obs.test (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt) le fit y).both
    (bit.mono (Nat.le_trans (Nat.le_trans step (pad h k))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))

/-! ## The stored power bits and the actual readings at all starts -/

set_option genInjectivity false in
inductive Pin (d a p : Nat) where
  | table (t : Fin (p+1)) (i j : Fin d)
  | visit (t : Fin (p+1)) (i : Fin d) (x y : Fin a)

def mapped (X : Scene W d T Y) (V : PositiveWord b) (t : Fin (p+1)) (i j : Fin d) :=
  decide (power X V t.val i = j)

def seen (X : Scene W d T Y) (P V : PositiveWord b) (l) (t : Fin (p+1)) :=
  X.view true (boundary P V l t.val)

def bits (X : Ω → Scene W d T Y) (P V : PositiveWord b) (l p : Nat)
    (x : Ω) : Pin d a p → Bool
  | .table t i j => mapped (X x) V t i j
  | .visit t i y z => decide ((seen (X x) P V l t).read T Y i y = Y z)

theorem before (X : Scene W d T Y) (P V l) (t : Fin (p+1)) :
    (seen X P V l t).point = clock X P V l t.val := by
  change target X.act (evalPositive X.G X.S (boundary P V l t.val)) X.origin = _
  rw [boundary_value]
  rfl

theorem watch (X : Ω → Scene W d T Y) (P V : PositiveWord b) (l p)
    (small : a ≤ 2^k) {z} (live : Y z ≠ T.one) :
    Watch (bits X P V l p) k X P V l p := by
  constructor
  · intro t le i j
    have h := Wire.bit (bits X P V l p) (.table ⟨t,Nat.succ_le_succ le⟩ i j)
    exact (h.congr (Q:=fun x => power (X x) V t i = j)
      (fun _ => ⟨fun e => of_decide_eq_true e,fun e => decide_eq_true e⟩)).mono (Nat.zero_le _)
  intro t le i
  let u : Fin (p+1) := ⟨t,Nat.succ_le_succ le⟩
  have h (j) : Wire (bits X P V l p) 0
      (fun x => (seen (X x) P V l u).read T Y i j = Y z) :=
    (Wire.bit (bits X P V l p) (.visit u i j z)).congr
      (fun _ => ⟨fun e => of_decide_eq_true e,fun e => decide_eq_true e⟩)
  have bit := CosetReader.any (F:=fun j x => (seen (X x) P V l u).read T Y i j = Y z) small h
  rw [Nat.zero_add] at bit
  apply bit.congr
  intro x
  have e := ((seen (X x) P V l u).detect T live i).symm
  rw [before] at e
  exact e

theorem index (X : Ω → Scene W d T Y) (P V : PositiveWord b) (l)
    (small : a ≤ 2^k) (le : d ≤ 2^k) (fit : p+1 ≤ 2^k)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) (y) (t : Fin p) :
    Wire (bits X P V l p) (levels k k) (fun x => tagged (X x) P V l y t) := by
  obtain ⟨_,live⟩ := Boundary.live simple data
  exact (watch X P V l p small live).at_index le fit y t

end

end SWP.Trials
