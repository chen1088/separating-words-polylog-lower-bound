import DFA.SegmentControl

/-!
# Requests down a binary tree of positions
-/

/-! A constant number of layers per child position, including
the root of the affine row map and all inverse shifts. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule
variable {X : Type} {g : Grid X} {d : ℕ} {W : g.Want}

lemma Form.root (c : Form g d W) (s : Straight g) (m P e : ℕ) :
    Form g (d+8) (g.root W m P e) := by
  have eq : g.root W m P e =
      (Physical.running g (m*P) W g.h * (g.v^m)^P)^(e/g.h) *
        Physical.running g (m*P) W (e%g.h) * ((g.v^m)^(P*(e/g.h)))⁻¹ := by
    funext y
    simp only [Grid.root,shortRoot,Physical.running,pow_mul,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply]
  rw [eq]
  have lhs := c.running s (m*P) le_rfl
  have rhs := c.running s (m*P) (Nat.mod_lt e g.pos).le
  have turn := (Form.turn g).pow m
  have part := (lhs.mul ((turn.pow P).weaken (by omega))).pow (e/g.h)
  exact (part.mul (rhs.weaken (by omega))).mul (((turn.pow _).inv).weaken (by omega))

lemma Form.flank (c : Form g d W) (s : Straight g) (m P e : ℕ)
    (F : ℕ → ℕ) (p N i : ℕ) : Form g (d+9) (g.flankAt W m P e F p N i) := by
  by_cases eq : i=N
  · have h : g.flankAt W m P e F p N i = (g.root W m P e)⁻¹ := by
      funext y
      simp only [Grid.flankAt,Rows.flank,if_pos eq,Pi.inv_apply]
    rw [h]
    exact (c.root s _ _ _).inv
  have h : g.flankAt W m P e F p N i = g.v^(p*(F i/g.h)) := by
    funext y
    simp only [Grid.flankAt,Rows.flank,if_neg eq,Pi.pow_apply]
  rw [h]
  exact ((Form.turn g).pow _).weaken (by omega)

lemma Form.front (c : Form g d W) (s : Straight g) (m P e : ℕ)
    (F : ℕ → ℕ) (p N M : ℕ) (A : g.GroupOf) :
    Form g (d+14) (g.front W m P e F p N M A) := by
  have c' := (c.flank s m P e F p N 0).inv
  exact (((Form.constant g A).weaken (by omega : 0≤d+10)).mul c').undo s M

lemma Form.behind (c : Form g d W) (s : Straight g) (m P e : ℕ)
    (F : ℕ → ℕ) (p N M i : ℕ) (B : g.GroupOf) :
    Form g (d+14) (g.behind W m P e F p N M i B) := by
  have a := c.flank s m P e F p N i
  have b := (c.flank s m P e F p N (i+1)).inv
  exact ((a.mul ((Form.constant g B).weaken (Nat.zero_le _))).mul b).undo s _

end
end DFA.Physical

/-! Requests along an actual branch. There is no requirement on
the output of a child outside its set of periods. -/
namespace DFA.Physical
noncomputable section
open Schedule Rows Control Splitting
variable {X T : Type} (D : T → Grid X)

abbrev Task := ∀ t, (D t).Want

def Delivers (H : Finset ℕ) (W : Task D) (w : Tape X) :=
  ∀ t, (D t).h ∈ H → (D t).output w = W t

inductive Path (g : Grid X) (W : g.Want) : ℕ → g.Want → Prop
  | seed : Path g W 0 W
  | same {i V} (p : Path g W i V) : Path g W (i+1) V
  | further {i V U} (p : Path g W i V) (s : g.Next V U) : Path g W (i+1) U

lemma Path.up {g : Grid X} {W V : g.Want} {i j : ℕ}
    (p : Path g W i V) (le : i≤j) : Path g W j V := by
  induction le with
  | refl => exact p
  | step _ ih => exact ih.same

def Within (W V : Task D) (i : ℕ) := ∀ t, Path (D t) (W t) i (V t)

/-- Uniform numerical hypotheses for a tree. The number of tables
of any one type and the number of types play no role at this step. -/
structure Ready (r N P : ℕ) : Prop where
  small : ∀ t, (D t).h≤2^r
  period : ∀ t, (D t).h.Coprime P
  card : ∀ t, (Fintype.card (D t).G).Coprime P
  gaps : ∀ t, minimumGaps (2^r*(D t).h) (D t).n (D t).e≤N
  rows : ∀ t, Color.minimum (D t).h (D t).n (D t).d (D t).e≤P

variable {D} {i r N M P p : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ → ℕ}
    {W V : Task D}

theorem left_tasks (ok : Ready D r N P) (f : Layout r S L F)
    (path : Within D W V i) (p M l : ℕ) :
    ∃ (A : ℕ → Task D) (B : ℕ → ℕ → Task D), (∀ j, Within D W (A j) (i+1)) ∧
      (∀ j n, Within D W (B j n) (i+1)) ∧
      ∀ t, (D t).h∈S → (D t).Left (V t) (fun j => A j t) (fun j n => B j n t)
        F p M N l (2^r+1) P := by
  have each (t) : ∃ (A : ℕ → (D t).Want) (B : ℕ → ℕ → (D t).Want),
      (∀ j, Path (D t) (W t) (i+1) (A j)) ∧ (∀ j n, Path (D t) (W t) (i+1) (B j n)) ∧
      ((D t).h∈S → (D t).Left (V t) A B F p M N l (2^r+1) P) := by
    by_cases h : (D t).h∈S
    · obtain ⟨A,B,hA,hB,e⟩ := (D t).left_child (f.recurs _ h)
        (ok.period t) (ok.card t) (ok.gaps t) (Nat.succ_pos (2^r)) p M l (V t)
      exact ⟨A,B,fun j => (path t).further (hA j),fun j n => (path t).further (hB j n),
        fun _ => e⟩
    exact ⟨fun _ => V t,fun _ _ => V t,fun _ => (path t).same,fun _ _ => (path t).same,
      fun a => (h a).elim⟩
  choose A B a b control using each
  exact ⟨fun j t => A t j,fun j n t => B t j n,fun j t => a t j,fun j n t => b t j n,control⟩

theorem right_tasks (ok : Ready D r N P) (f : Layout r S L F)
    (path : Within D W V i) (cop : ∀ h, 0<h → h≤2^r → h.Coprime p) (l : ℕ) :
    ∃ Q : ℕ → ℕ → Task D, (∀ j n, Within D W (Q j n) (i+1)) ∧
      ∀ t, (D t).h∈L → (D t).Right (V t) (fun j n => Q j n t) F p N l (2^r+1) P := by
  have each (t) : ∃ Q : ℕ → ℕ → (D t).Want,
      (∀ j n, Path (D t) (W t) (i+1) (Q j n)) ∧
      ((D t).h∈L → (D t).Right (V t) Q F p N l (2^r+1) P) := by
    by_cases h : (D t).h∈L
    · obtain ⟨Q,hQ,e⟩ := (D t).right_child (N:=N) (f.avoids _ h)
        (cop _ (D t).pos (ok.small t)) (f.extra _ h (D t).pos) (ok.rows t)
        (Nat.lt_succ_of_le (ok.small t)) l (V t)
      exact ⟨Q,fun j n => (path t).further (hQ j n),fun _ => e⟩
    exact ⟨fun _ _ => V t,fun _ _ => (path t).same,fun a => (h a).elim⟩
  choose Q q e using each
  exact ⟨fun j n t => Q t j n,fun j n t => q t j n,e⟩

end
end DFA.Physical


/-! Each row request uses at most one public slot, a transported
singleton or fixed constants. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule
variable {X : Type} {g : Grid X} {d m l t : ℕ} {W : g.Want}
  {z : g.Y → g.G} {q : Matrix g.G g.Y g.h}

lemma Term.single (h : Term g d z) (i : Fin g.h) : Form g d (column (Rows.single i z)) := by
  intro j
  by_cases e : i=j
  · subst j
    change Term g d (Rows.single i z i)
    rw [at_self]
    exact h
  change Term g d (Rows.single i z j)
  rw [at_other e]
  exact (Term.const 1).weaken (Nat.zero_le _)

lemma Form.knob (c : Form g d W)
    (h : z∈Knobs g.model.S (public g.d (g.knobs W m l))) : Term g (d+4) z := by
  obtain ⟨_,v,hv,e⟩ := h
  have f : Function.FactorsThrough z v := fun {i j} eq => e i j eq
  obtain ⟨F,hF⟩ := (Function.factorsThrough_iff z).mp f
  rw [hF]
  rcases hv with rfl|⟨i,j,_,rfl⟩
  · exact (Term.const (F 1)).weaken (Nat.zero_le _)
  have u := (c.weaken (by omega : d≤d+2)).mul ((((Form.turn g).pow m).pow l).weaken (by omega))
  exact (u i).lookup j F

lemma Form.probe (c : Form g d W) (h : Probe g.model (public g.d (g.knobs W m l)) q) :
    Form g (d+5) (column q) := by
  cases h with
  | named i z hz => exact ((c.knob hz).single i).weaken (Nat.le_succ _)
  | constant i j lt => exact ((Term.const _).single i).weaken (Nat.zero_le _)
  | prefixOnly i j lt => exact ((Term.const _).single i).weaken (Nat.zero_le _)
  | pair i k ne z hz j lt =>
    exact ((c.knob hz).single i).mul (((Term.const _).single k).weaken (Nat.zero_le _))

lemma carried_cost (s : Straight g) (i : Fin g.h) {β : g.Y → MulAut g.G}
    (act : Acts g.s t i β) (z : g.G) : Form g 4 (column (carried i t β z)) := by
  let e := (i.val+t)/g.h
  have eq : (fun y => (β y).symm z) =
      (fun y => (g.v y i)^e)⁻¹ * fixed g.Y z * (fun y => (g.v y i)^e) := by
    funext y
    apply (β y).injective
    rw [MulEquiv.apply_symm_apply]
    have a (w : g.G) : β y w = MulAut.conj ((g.v y i)^e) w :=
      (act y (fixed (Fin g.h) w)).symm.trans (s y t _ i)
    rw [a,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right,mul_inv_cancel,mul_one]
    rfl
  rw [carried,eq]
  have u := (Term.turn (g:=g) i).pow e
  exact ((u.inv.mul ((Term.const z).weaken (Nat.zero_le _))).mul (u.weaken (by decide))).single _

theorem Form.next {V : g.Want} (c : Form g d W) (s : Straight g) (h : g.Next W V) :
    Form g (d+14) V := by
  cases h with
  | constant z => exact (Form.constant g z).weaken (Nat.zero_le _)
  | head => exact c.front s _ _ _ _ _ _ _ _
  | tail => exact c.behind s _ _ _ _ _ _ _ _ _
  | ask m l j ok =>
    rcases ok with rfl|a|⟨i,z,_,β,e,rfl⟩
    · exact (Form.constant g 1).weaken (Nat.zero_le _)
    · exact (c.probe a).weaken (by omega)
    exact (carried_cost s i e z).weaken (by omega)

theorem Path.depth {V : g.Want} {n : ℕ} (h : Path g W n V) (s : Straight g)
    (c : Form g d W) : Form g (d+14*n) V := by
  induction h with
  | seed => exact c
  | same _ ih => exact ih.weaken (by omega)
  | further _ a ih => rw [Nat.mul_succ,← Nat.add_assoc]; exact ih.next s a

end
end DFA.Physical

/-! Two correct controls applied to one and the same literal tape. -/
namespace DFA.Physical
noncomputable section
open Schedule Rows Control Splitting Finset
variable {X T : Type} {D : T → Grid X} {i r N M P p l : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ}
    {J : ℕ → ℕ → ℕ} {V : Task D} {A : ℕ → Task D} {B Q : ℕ → ℕ → Task D}
    {a : ℕ → Tape X} {b z : ℕ → ℕ → Tape X}

theorem combine (f : Fork r H S L F) (fit : Aligned J a b z r p M l N)
    (ha : ∀ j, Delivers D S (A j) (a j)) (hb : ∀ j n, Delivers D S (B j n) (b j n))
    (hz : ∀ j n, Delivers D L (Q j n) (z j n))
    (left : ∀ t, (D t).h∈S → (D t).Left (V t) (fun j => A j t) (fun j n => B j n t)
      J p M N l (2^r+1) P)
    (right : ∀ t, (D t).h∈L → (D t).Right (V t) (fun j n => Q j n t) J p N l (2^r+1) P) :
    Delivers D H V (many p N l (2^r+1) P J a b z) := by
  intro t ht
  rw [← f.cover,mem_union] at ht
  funext y
  rw [Grid.output,fit.value]
  rcases ht with x|x
  · have u (j) := congrFun (ha j t x) y
    have v (j n) := congrFun (hb j n t x) y
    unfold Grid.output at u v
    simp only [u,v]
    exact left t x y (fun j n => (D t).output (z j n) y)
  have w (j n) := congrFun (hz j n t x) y
  unfold Grid.output at w
  simp only [w]
  exact right t x y _ _

def Solves (D : T → Grid X) (H : Finset ℕ) (V : Task D) (M : ℕ) :=
  ∃ w : Tape X, w.length=M ∧ Delivers D H V w

theorem solves_le {w : Tape X} (fit : w.length≤M) (hw : Delivers D H V w) : Solves D H V M := by
  refine ⟨padTo M w,pad_length fit,fun t h => ?_⟩
  funext y
  rw [Grid.output,padded]
  exact congrFun (hw t h) y

def charge (r k u : ℕ) := width r k+2*r+10+(r+1)+u

theorem merge {W : Task D} {k u : ℕ} (ok : Ready D r N P) (f : Fork r H S L F)
    (few : N≤2^k) (small : P≤2^u) (pos : 0<M) (path : Within D W V i)
    (first : ∀ A, Within D W A (i+1) → Solves D S A M)
    (second : ∀ Q, Within D W Q (i+1) → Solves D L Q M) :
    Solves D H V (M*2^charge r k u) := by
  obtain ⟨p,big,_,cop,le⟩ := spacing r pos
  obtain ⟨J,d⟩ := f.layout
  let l := reserved r M k
  obtain ⟨A,B,pa,pb,left⟩ := left_tasks ok d path p M l
  obtain ⟨Q,pq,right⟩ := right_tasks ok d path cop l
  choose a la ha using fun j => first (A j) (pa j)
  choose b lb hb using fun j n => first (B j n) (pb j n)
  choose z lz hz using fun j n => second (Q j n) (pq j n)
  have fit : Aligned J a b z r p M l N :=
    ⟨d.good,big,fun j => room (d.good j) big le few,la,lb,lz⟩
  apply solves_le _ (combine f fit ha hb hz left right)
  rw [fit.length,charge,pow_add 2 _ u,pow_add 2 _ (r+1),← Nat.mul_assoc,← Nat.mul_assoc]
  have bound : 2^r+1≤2^(r+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=r); omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ bound) small

end
end DFA.Physical


/-! From uniform leaf programs to one literal mask. The overhead
multiplies along the depth, independent of the number of leaves. -/
namespace DFA.Physical
noncomputable section
open Splitting
variable {X T : Type} {D : T → Grid X} {r N P depth k u b B R : ℕ}
    {H : Finset ℕ} {W : Task D}

def Leaves (D : T → Grid X) (W : Task D) (r depth b : ℕ) :=
  ∀ S, Leaf r S → ∀ V, Within D W V depth → Solves D S V (2^b)

theorem assemble {d : ℕ} (tree : Tree r H d) (ok : Ready D r N P)
    (few : N≤2^k) (small : P≤2^u) (leaves : Leaves D W r depth b) :
    ∀ i, i+d≤depth → ∀ V, Within D W V i → Solves D H V (2^(b+charge r k u*d)) := by
  induction tree with
  | @leaf S d h =>
    intro i l V path
    obtain ⟨w,len,tape⟩ := leaves S h V fun t => (path t).up (by omega)
    exact solves_le (len.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b _))) tape
  | @fork H S L F d f _ _ left right =>
    intro i l V path
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add 2 _ (charge r k u)]
    exact merge ok f few small (by positivity) path (left _ (by omega)) (right _ (by omega))

def fullCost (r k u b : ℕ) := b+charge r k u*(8*(r+1))

theorem one_mask (ok : Ready D r N P) (few : N≤2^k) (small : P≤2^u)
    (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤B)
    (leaves : Leaves D W r (8*(r+1)) b)
    (valid : ∀ t, (D t).h∈candidates R B) :
    ∃ w : Tape X, w.length=2^fullCost r k u b ∧ ∀ t, (D t).output w = W t := by
  obtain ⟨w,lw,works⟩ := assemble (universal_tree pos scale cut) ok few small leaves 0
    (Nat.zero_add _).le W (fun _ => .seed)
  exact ⟨w,lw,fun t => works t (valid t)⟩

end
end DFA.Physical
