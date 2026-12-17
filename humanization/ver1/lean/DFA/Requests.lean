import DFA.Grid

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

/-! Simultaneous controls over all tables in a grid.
A fixed modular inverse and fixed gap constants suffice. -/
namespace DFA.Physical.Grid
noncomputable section
open Schedule Rows Control
variable {X : Type} (g : Grid X) {F : ℕ → ℕ} {P p N : ℕ}

lemma shared_root (hp : g.h.Coprime P) (gp : (Fintype.card g.G).Coprime P)
    (m : ℕ) (W : g.Want) :
    ∃ e, ∀ y, initial (g.s y^m) (g.root W m P e y) P = W y := by
  let d := Fintype.card g.G
  have hd : 0<d := Fintype.card_pos
  have h := g.pos
  obtain ⟨e,inv⟩ := reciprocal (by positivity : 0<g.h*d*d)
    ((hp.symm.mul_right gp.symm).mul_right gp.symm).symm
  have ex (x : g.GroupOf) : x^d=1 := by
    funext i
    rw [Pi.pow_apply,pow_card_eq_one,Pi.one_apply]
  refine ⟨e,fun y => ?_⟩
  rw [root,shortRoot_eq (stride (g.period y) m)]
  exact row_power (stride (g.period y) m) ex (W y) inv

lemma undo_apply (t : ℕ) (V : g.Want) (y : g.Y) :
    (g.s y ^ t) (g.undo t V y) = V y := by
  rw [undo,← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply]

theorem left_child (recurs : Recurs F g.h) (hp : g.h.Coprime P)
    (gp : (Fintype.card g.G).Coprime P) (enough : minimumGaps g.h g.n g.e ≤ N)
    (p M m : ℕ) (W : g.Want) :
    ∃ A B, g.Next W A ∧ (∀ i, g.Next W (B i)) ∧ g.Left W A B F p M N m P := by
  obtain ⟨e,he⟩ := g.shared_root hp gp m W
  obtain ⟨a,b,hb⟩ := universal_gaps (I:=Fin g.h) g.model recurs enough
  refine ⟨g.front W m P e F p N M a,fun i => g.behind W m P e F p N M i (b i),
      .head _ _ _ _ _ _ _ _,fun i => .tail _ _ _ _ _ _ _ i _,?_⟩
  intro y Q
  apply Eq.trans _ (he y)
  apply timed_congr
  intro t _
  simp only [layout_value,front,behind,undo_apply]
  exact plug (g.s y) (g.period y) (g.root W m P e y) (Q t) a p b hb

theorem right_child (avoid : ∀ i<N, ¬g.h ∣ F i) (cop : g.h.Coprime p)
    (enough : minimumRows g.h g.n g.d g.e ≤ P) (m : ℕ) (W : g.Want) :
    ∃ Q, (∀ i, g.Next W (Q i)) ∧ g.Right W Q F p N m P := by
  have know (i y) : Spells g.model.S g.d (fun t => g.knobs W m (P/g.h) i t y)
      (target W (fun y => g.v y ^ m) (P/g.h) i y) := g.spells _
  obtain ⟨q,simple,ok⟩ := avoiding_rows (M:=g.model) g.pos g.shift g.period avoid cop W know enough
  exact ⟨fun t => column (q t),fun t => .ask m _ _ (simple t),ok⟩

end
end DFA.Physical.Grid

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
  gaps : ∀ t, minimumGaps (D t).h (D t).n (D t).e≤N
  rows : ∀ t, minimumRows (D t).h (D t).n (D t).d (D t).e≤P

variable {D} {i r N M P p : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ}
    {W V : Task D}

theorem left_tasks (ok : Ready D r N P) (f : Fork r H S L F)
    (path : Within D W V i) (p M m : ℕ) :
    ∃ (A : Task D) (B : ℕ → Task D), Within D W A (i+1) ∧ (∀ j, Within D W (B j) (i+1)) ∧
      ∀ t, (D t).h∈S → (D t).Left (V t) (A t) (fun j => B j t) F p M N m P := by
  have each (t) : ∃ (A : (D t).Want) (B : ℕ → (D t).Want),
      Path (D t) (W t) (i+1) A ∧ (∀ j, Path (D t) (W t) (i+1) (B j)) ∧
      ((D t).h∈S → (D t).Left (V t) A B F p M N m P) := by
    by_cases h : (D t).h∈S
    · obtain ⟨A,B,hA,hB,e⟩ := (D t).left_child (f.recurs _ h)
        (ok.period t) (ok.card t) (ok.gaps t) p M m (V t)
      exact ⟨A,B,(path t).further hA,fun j => (path t).further (hB j),fun _ => e⟩
    exact ⟨V t,fun _ => V t,(path t).same,fun _ => (path t).same,fun a => (h a).elim⟩
  choose A B a b u using each
  exact ⟨A,fun j t => B t j,a,fun j t => b t j,u⟩

theorem right_tasks (ok : Ready D r N P) (f : Fork r H S L F)
    (path : Within D W V i) (cop : ∀ h, 0<h → h≤2^r → h.Coprime p) (m : ℕ) :
    ∃ Q : ℕ → Task D, (∀ j, Within D W (Q j) (i+1)) ∧
      ∀ t, (D t).h∈L → (D t).Right (V t) (fun j => Q j t) F p N m P := by
  have each (t) : ∃ Q : ℕ → (D t).Want, (∀ j, Path (D t) (W t) (i+1) (Q j)) ∧
      ((D t).h∈L → (D t).Right (V t) Q F p N m P) := by
    by_cases h : (D t).h∈L
    · obtain ⟨Q,hQ,e⟩ := (D t).right_child (fun j _ => f.avoids _ h j)
        (cop _ (D t).pos (ok.small t)) (ok.rows t) m (V t)
      exact ⟨Q,fun j => (path t).further (hQ j),fun _ => e⟩
    exact ⟨fun _ => V t,fun _ => (path t).same,fun a => (h a).elim⟩
  choose Q q e using each
  exact ⟨fun j t => Q t j,fun j t => q t j,e⟩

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
variable {X T : Type} {D : T → Grid X} {i r N M P p : ℕ} {H S L : Finset ℕ} {F : ℕ → ℕ}
    {V A : Task D} {B Q : ℕ → Task D} {a : Tape X} {b z : ℕ → Tape X}

theorem combine (f : Fork r H S L F) (big : 8*M<p)
    (la : a.length=M) (lb : ∀ j, (b j).length=M) (lz : ∀ j, (z j).length=M)
    (ha : Delivers D S A a) (hb : ∀ j, Delivers D S (B j) (b j))
    (hz : ∀ j, Delivers D L (Q j) (z j))
    (left : ∀ t, (D t).h∈S → (D t).Left (V t) (A t) (fun j => B j t) F p M N (span M p F N) P)
    (right : ∀ t, (D t).h∈L → (D t).Right (V t) (fun j => Q j t) F p N (span M p F N) P) :
    Delivers D H V (pack p F N P z a b) := by
  intro t ht
  rw [← f.cover,mem_union] at ht
  funext y
  rw [Grid.output,pack_value _ _ f.good big lz la lb]
  rcases ht with x|x
  · have u := congrFun (ha t x) y
    have v (j) := congrFun (hb j t x) y
    unfold Grid.output at u v
    simp only [u,v]
    exact left t x y (fun j => (D t).output (z j) y)
  have w (j) := congrFun (hz j t x) y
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

def charge (r k u : ℕ) := width r k+2*r+10+u

theorem merge {W : Task D} {k u : ℕ} (ok : Ready D r N P) (f : Fork r H S L F)
    (few : N≤2^k) (small : P≤2^u) (pos : 0<M) (path : Within D W V i)
    (first : ∀ A, Within D W A (i+1) → Solves D S A M)
    (second : ∀ Q, Within D W Q (i+1) → Solves D L Q M) :
    Solves D H V (M*2^charge r k u) := by
  obtain ⟨p,big,_,cop,le⟩ := spacing r pos
  obtain ⟨A,B,pa,pb,left⟩ := left_tasks ok f path p M (span M p F N)
  obtain ⟨Q,pq,right⟩ := right_tasks ok f path cop (span M p F N)
  obtain ⟨a,la,ha⟩ := first A pa
  choose b lb hb using fun j => first (B j) (pb j)
  choose z lz hz using fun j => second (Q j) (pq j)
  exact solves_le (pack_bound f.good big le few small lz la lb)
    (combine f big la lb lz ha hb hz left right)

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

def fullCost (r k u b : ℕ) := b+charge r k u*(512*(r+1))

theorem one_mask (ok : Ready D r N P) (few : N≤2^k) (small : P≤2^u)
    (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤B)
    (leaves : Leaves D W r (512*(r+1)) b)
    (valid : ∀ t, (D t).h∈candidates R B) :
    ∃ w : Tape X, w.length=2^fullCost r k u b ∧ ∀ t, (D t).output w = W t := by
  obtain ⟨w,lw,works⟩ := assemble (universal_tree pos scale cut) ok few small leaves 0
    (Nat.zero_add _).le W (fun _ => .seed)
  exact ⟨w,lw,fun t => works t (valid t)⟩

end
end DFA.Physical
