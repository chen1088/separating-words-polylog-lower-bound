import DFA.Rows
import DFA.Avoidance
import DFA.Periods
import DFA.Costs
import DFA.Windows

/-!
# Combining schedules and bounding the common length
-/

/-! Compile a collection of phase and exponent classes with one
literal tape over a common original alphabet. -/
namespace DFA.Uniform
noncomputable section
open Classical Schedule Rows Control Splitting Physical Finset Band

structure Sheet (X T : Type) (b c : ℕ) where
  h : T → ℕ
  m : T → ℕ
  band : ∀ t, Band b c (h t) (m t)
  input : ∀ t, ∀ i : (band t).I, X → Space ((band t).G i) (h t)

namespace Sheet
variable {X T : Type} {b c : ℕ} (D : Sheet X T b c)

abbrev Goal := ∀ t, (D.band t).Result

def Known (a : ℕ) (V : D.Goal) := ∀ t, (D.band t).See a (V t)

def output (w : Tape X) : D.Goal :=
  fun t i => run ((D.band t).spin i) (D.input t i) w

def Delivers (H : Finset ℕ) (V : D.Goal) (w : Tape X) :=
  ∀ t, D.h t ∈ H → D.output w t = V t

def Solves (H : Finset ℕ) (V : D.Goal) (M : ℕ) :=
  ∃ w : Tape X, w.length=M ∧ D.Delivers H V w

structure Ready (r N P : ℕ) : Prop where
  small : ∀ t, D.h t ≤ 2^r
  period : ∀ t, (D.h t).Coprime P
  exponent : ∀ t, (D.m t).Coprime P
  gaps : ∀ t, pulseCount b c*(D.h t*D.m t)≤N
  rows : ∀ t, D.h t*reserve (D.h t) (D.m t) b c≤P

variable {D} {r N M P p a d : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ} {V : D.Goal}

theorem Known.mono (path : D.Known a V) (le : a≤d) : D.Known d V :=
  fun t => (path t).mono le

theorem left_tasks (ok : D.Ready r N P) (f : Fork r H S L F)
    (path : D.Known a V) (p M l : ℕ) :
    ∃ (A : D.Goal) (B : ℕ → D.Goal), D.Known (a+12) A ∧ (∀ j, D.Known (a+12) (B j)) ∧
      ∀ t, D.h t ∈ S → (D.band t).Left (V t) (A t) (fun j => B j t) F p M N l P := by
  have each (t) : ∃ (A : (D.band t).Result) (B : ℕ → (D.band t).Result),
      (D.band t).See (a+12) A ∧ (∀ j, (D.band t).See (a+12) (B j)) ∧
      (D.h t ∈ S → (D.band t).Left (V t) A B F p M N l P) := by
    by_cases h : D.h t ∈ S
    · obtain ⟨A,B,hA,hB,e⟩ := (path t).left (f.recurs _ h)
        (ok.period t) (ok.exponent t) (ok.gaps t) p M l
      exact ⟨A,B,hA,hB,fun _ => e⟩
    exact ⟨1,fun _ => 1,.one,fun _ => .one,fun a => (h a).elim⟩
  choose A B x y u using each
  exact ⟨A,fun j t => B t j,x,fun j t => y t j,u⟩

theorem right_tasks (ok : D.Ready r N P) (f : Fork r H S L F)
    (path : D.Known a V) (cop : ∀ h, 0<h → h≤2^r → h.Coprime p) (l : ℕ) :
    ∃ Q : ℕ → D.Goal, (∀ j, D.Known (a+12) (Q j)) ∧
      ∀ t, D.h t ∈ L → (D.band t).Right (V t) (fun j => Q j t) F p N l P := by
  have each (t) : ∃ Q : ℕ → (D.band t).Result,
      (∀ j, (D.band t).See (a+12) (Q j)) ∧
      (D.h t ∈ L → (D.band t).Right (V t) Q F p N l P) := by
    by_cases h : D.h t ∈ L
    · obtain ⟨Q,hQ,e⟩ := (path t).right (ok.rows t) (fun j _ => f.avoids _ h j)
        (cop _ (D.band t).pos (ok.small t)) l
      exact ⟨Q,hQ,fun _ => e⟩
    exact ⟨fun _ => 1,fun _ => .one,fun a => (h a).elim⟩
  choose Q q e using each
  exact ⟨fun j t => Q t j,fun j t => q t j,e⟩

end Sheet
end
end DFA.Uniform

/-! A tape solving all merge requests, with a uniform length cap. -/
namespace DFA.Uniform.Sheet
noncomputable section
open Classical Schedule Rows Control Splitting Physical Finset Band
variable {X T : Type} {b c r k u N M P p a d : ℕ} {D : Sheet X T b c}
  {H S L : Finset ℕ} {F : ℕ → ℕ} {V W : D.Goal}
variable {A : D.Goal} {B Q : ℕ → D.Goal} {x : Tape X} {y z : ℕ → Tape X}

theorem combine (f : Fork r H S L F) (big : 8*M<p)
    (lx : x.length=M) (ly : ∀ j, (y j).length=M) (lz : ∀ j, (z j).length=M)
    (ha : D.Delivers S A x) (hb : ∀ j, D.Delivers S (B j) (y j))
    (hz : ∀ j, D.Delivers L (Q j) (z j))
    (left : ∀ t, D.h t∈S →
      (D.band t).Left (V t) (A t) (fun j => B j t) F p M N (span M p F N) P)
    (right : ∀ t, D.h t∈L →
      (D.band t).Right (V t) (fun j => Q j t) F p N (span M p F N) P) :
    D.Delivers H V (pack p F N P z x y) := by
  intro t ht
  rw [← f.cover,mem_union] at ht
  funext i
  rw [output,pack_value _ _ f.good big lz lx ly]
  rcases ht with v|v
  · have w := congrFun (ha t v) i
    have e (j) := congrFun (hb j t v) i
    unfold output at w e
    simp only [w,e]
    exact left t v i (fun j => D.output (z j) t i)
  have w (j) := congrFun (hz j t v) i
  unfold output at w
  simp only [w]
  exact right t v i _ _

theorem solves_le {w : Tape X} (fit : w.length≤M) (hw : D.Delivers H V w) : D.Solves H V M := by
  refine ⟨padTo M w,pad_length fit,fun t h => ?_⟩
  funext i
  rw [output,padded]
  exact congrFun (hw t h) i

def charge (r k u : ℕ) := narrowWidth r k+2*r+10+u

theorem merge (ok : D.Ready r N P) (f : Fork r H S L F) (n : Narrow r F)
    (few : N≤2^k) (small : P≤2^u) (pos : 0<M) (path : D.Known a V)
    (first : ∀ A, D.Known (a+12) A → D.Solves S A M)
    (second : ∀ Q, D.Known (a+12) Q → D.Solves L Q M) :
    D.Solves H V (M*2^charge r k u) := by
  obtain ⟨p,big,_,cop,le⟩ := spacing r pos
  obtain ⟨A,B,pa,pb,left⟩ := left_tasks ok f path p M (span M p F N)
  obtain ⟨Q,pq,right⟩ := right_tasks ok f path cop (span M p F N)
  obtain ⟨x,lx,ha⟩ := first A pa
  choose y ly hb using fun j => first (B j) (pb j)
  choose z lz hz using fun j => second (Q j) (pq j)
  exact solves_le (narrow_bound f.good n big le few small lz lx ly)
    (combine f big lx ly lz ha hb hz left right)

end
end DFA.Uniform.Sheet

/-! A bounded-depth tree reduces all controls to leaf programs.
Both the row prime and the final length are independent of the input. -/
namespace DFA.Uniform.Sheet
noncomputable section
open Classical Schedule Rows Control Splitting Physical Finset Band
variable {X T : Type} {b c r k u N M P p a d : ℕ} {D : Sheet X T b c}
  {H S L : Finset ℕ} {F : ℕ → ℕ} {V W : D.Goal}
variable {l R B : ℕ}

def Leaves (D : Sheet X T b c) (r a l : ℕ) :=
  ∀ S, Leaf r S → ∀ V, D.Known a V → D.Solves S V (2^l)

theorem assemble (tree : NarrowTree r H d) (ok : D.Ready r N P)
    (few : N≤2^k) (small : P≤2^u) (leaves : D.Leaves r a l) :
    ∀ i, i+12*d≤a → ∀ V, D.Known i V → D.Solves H V (2^(l+charge r k u*d)) := by
  induction tree with
  | @leaf S d h =>
    intro i le V path
    obtain ⟨w,len,tape⟩ := leaves S h V (path.mono (by omega))
    exact solves_le (len.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right l _))) tape
  | @fork H S L F d f n _ _ left right =>
    intro i le V path
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add 2 _ (charge r k u)]
    exact merge ok f n few small (by positivity) path (left _ (by omega)) (right _ (by omega))

def budgets (r a : ℕ) := a+12*(512*(r+1))
def splitCost (r b c : ℕ) :=
  charge r (pulseRate c*(scale b+1)) (rowCap b c)*(512*(r+1))

lemma ready_prime (D : Sheet X T b c) (small : ∀ t, D.h t ≤ 2^r) :
    ∃ P, P≤2^rowCap b c ∧ D.Ready r (allowance b (pulseRate c)) P := by
  obtain ⟨P,cap,room,cop⟩ := row_prime b c
  exact ⟨P,cap,small,fun t => cop _ (D.band t).pos (D.band t).per,
    fun t => cop _ (D.band t).live (D.band t).small,
    fun t => pulse_price (D.band t).per (D.band t).small _,
    fun t => (row_price (D.band t).per (D.band t).small _).trans room⟩

theorem one_mask (pos : 0<R) (upper : R≤2^r) (cut : 64*(r+1)≤B)
    (valid : ∀ t, D.h t ∈ candidates R B) (request : D.Known a W)
    (leaves : D.Leaves r (budgets r a) l) :
    ∃ w : Tape X, w.length=2^(l+splitCost r b c) ∧ D.output w=W := by
  obtain ⟨P,cap,ok⟩ := D.ready_prime (r:=r) fun t =>
    (candidate.mp (valid t)).2.1.trans upper
  have tree := narrow_tree (all_valid pos upper cut)
  obtain ⟨w,len,e⟩ := assemble tree ok (le_refl (2^(pulseRate c*(scale b+1))))
    cap leaves a le_rfl W request
  exact ⟨w,len,funext fun t => e t (valid t)⟩

end
end DFA.Uniform.Sheet

/-! Uniform in the ratio of period bit length to order bit length.
The product of the two logarithms from the offsets and gates fits
into a sum of the quadratic and mixed costs. -/
namespace DFA.Uniform

lemma fourth_two (n : ℕ) : (n+1)^4 ≤ 64*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases small : n≤4
    · interval_cases n <;> decide
    have h : (n+1+1)^4 ≤ 2*(n+1)^4 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤n by omega)
      nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4)]
    rw [pow_succ 2]
    omega

lemma fourth_log (b : ℕ) : (Nat.log 2 (b+1)+1)^4≤64*(b+1) :=
  (fourth_two _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)))

lemma log_pair {r b : ℕ} (le : r≤b) :
    (r+1)*(Nat.log 2 (r+1)+5)*(Nat.log 2 (b+1)+1) ≤
      5*((r+1)^2+64*(b+1)) := by
  let t := Nat.log 2 (b+1)+1
  have h : Nat.log 2 (r+1)+5 ≤ 5*t := by
    have e : Nat.log 2 (r+1)≤Nat.log 2 (b+1) := Nat.log_mono_right (Nat.succ_le_succ le)
    unfold t
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans
  have e : t^4≤64*(b+1) := fourth_log b
  change (r+1)*(5*t)*t≤_
  nlinarith [sq_nonneg ((r+1:ℤ)-(t:ℤ)^2)]

end DFA.Uniform

/-! After summing over the full height, there is no
logarithmic loss from the more general merge operations. -/
namespace DFA.Uniform.Sheet
open Band Splitting
variable {r b c : ℕ}

def volume (r b : ℕ) := (r+1)^2*(b+1)+(b+1)^2

lemma mixed (le : r≤b) :
    (r+1)*(Nat.log 2 (r+1)+5)*(scale b+1) ≤ 320*volume r b := by
  rw [scale_eq,← Nat.mul_assoc _ (b+1),mul_right_comm _ (b+1)]
  apply (Nat.mul_le_mul_right _ (log_pair le)).trans
  unfold volume
  nlinarith [Nat.zero_le ((r+1)^2*(b+1))]

lemma overhead (le : r≤b) :
    (512*(r+1)^2+2*r+15)*(r+1) ≤ 600*volume r b := by
  have h : 512*(r+1)^2+2*r+15 ≤ 600*(r+1)^2 := by
    nlinarith [Nat.zero_le (r*r)]
  apply (Nat.mul_le_mul h (Nat.succ_le_succ le)).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

def splitFee (c : ℕ) := (600+640*(pulseRate c+rowRate c))*512

lemma split_bound (le : r≤b) (c : ℕ) : splitCost r b c ≤ splitFee c*volume r b := by
  let s := Nat.log 2 (r+1)+5
  have cover : (r+1)*(scale b+1)≤(r+1)*s*(scale b+1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by unfold s; omega))
  suffices h : splitCost r b c ≤ ((512*(r+1)^2+2*r+15)*(r+1) +
      (2*pulseRate c)*((r+1)*s*(scale b+1))+
      (2*rowRate c)*((r+1)*(scale b+1)))*512 by
    apply h.trans
    apply (Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add (overhead le) (Nat.mul_le_mul_left _ (mixed le)))
      (Nat.mul_le_mul_left _ (cover.trans (mixed le))))).trans
    exact le_of_eq (by unfold splitFee; ring)
  exact le_of_eq (by unfold splitCost charge narrowWidth rowCap s; ring)

end DFA.Uniform.Sheet

/-! Public information at a fixed period and exponent consists
of the last window list, the return element and the letters
through one period. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
open Rows Control
variable {m : Guess b}

abbrev Label (R b c : ℕ) := Phase R c × Guess b
abbrev Public (h : ℕ) := D.Y ⊕ Option (Pulse X h)

def data (h : ℕ) (m : Guess b) (x : D.Public h) (y : D.Normalized h m) : G y.i :=
  match x with
  | .inl j => expand D.words (see y.a R (h-1)) j
  | .inr none => y.v
  | .inr (some p) => y.a p.1.val p.2

lemma context (cap : h≤2^b) (m : Guess b) : Context (D.data h m) b 101 := by
  constructor
  · unfold Public Pulse
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    exact (D.width.add ((Upper.initial cap).mul (Upper.initial D.small)).plus).mono (by decide)
  · exact fun y => D.size y.i
  · exact fun y => D.nonab y.i
  intro y z _
  obtain ⟨j,hj⟩ := D.cover y.i _ (y.strong (h-1)) z
  exact ⟨.inl j,hj⟩

variable [∀ i, IsSimpleGroup (G i)]

def band (t : Label R b c) : Band b 101 t.1.val (multiple t.2) where
  I := D.Normalized t.1.val t.2
  G y := G y.i
  X := D.Public t.1.val
  A := D.data t.1.val t.2
  ctx := D.context ((candidate.mp t.1.property).2.1.trans D.span) _
  pos := (candidate.mp t.1.property).1
  per := (candidate.mp t.1.property).2.1.trans D.span
  live := Nat.succ_pos _
  small := t.2.isLt
  kills y := y.leastPower.1
  v y := y.v
  known := Cheap.letter (A:=D.data t.1.val t.2) (.inr none)

def sheet (c : ℕ) : Sheet X (Label R b c) b 101 where
  h t := t.1.val
  m t := multiple t.2
  band := D.band
  input t y := start y.a t.1.val

def removeMark (c : ℕ) (x : X) : (D.sheet c).Goal :=
  fun t => (D.band t).undo 1 (fun y => (start y.a t.1.val x)⁻¹)

lemma mark_known (c : ℕ) (x : X) : (D.sheet c).Known 3 (D.removeMark c x) := by
  intro t
  have k : (D.band t).See 0 (fun y => start y.a t.1.val x) := by
    intro j
    exact Cheap.letter (A:=D.data t.1.val t.2) (.inr (some (j,x)))
  exact k.inv.undo 1

theorem mark_done (x : X) {w : Tape X} (ok : (D.sheet c).output w=D.removeMark c x) :
    (D.sheet c).output (some x::w)=1 := by
  funext t y
  have z := congrFun (congrFun ok t) y
  rw [Sheet.output,removeMark] at z
  rw [Sheet.output,run,slot,z]
  let a : (D.band t).Result := fun y => start y.a t.1.val x
  change a y * (D.band t).spin y ((D.band t).undo 1 a⁻¹ y) = 1
  rw [← pow_one ((D.band t).spin y),Band.undo_at,Pi.inv_apply,mul_inv_cancel]

theorem covers {w : Tape X} (ok : (D.sheet c).output w=1)
    (i : I) (a : Series X (G i)) (h : ℕ) (v : G i) (hh : h∈candidates R c)
    (tr : Travels a h v) (full : Strong a R) (diff : Distinct a R h) :
    observed a 0 w=1 := by
  obtain ⟨m,y,j,pass⟩ := D.normalize (candidate.mp hh).1 tr full diff
  have e := congrFun (congrFun (congrFun ok (⟨h,hh⟩,m)) y) j
  apply pass
  rw [← read_at (candidate.mp hh).1 y.tr]
  exact e

end
end DFA.Uniform.Dictionary
