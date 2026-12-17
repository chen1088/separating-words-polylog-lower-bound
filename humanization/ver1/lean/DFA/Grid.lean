import DFA.Splitting
import DFA.Residues
import DFA.Queries
import DFA.RowLayout
import DFA.CommonNames
import DFA.Isolation
import DFA.Columns
import DFA.NaturalRead
import DFA.Products
import DFA.Costs

/-!
# Physical positions and operations on signals
-/

/-! A short spacing factor coprime to every eligible period.
Take a power of one prime to keep the duration linear in the length
of a child. No external theorem on prime gaps is required. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {P M R r s N : ℕ} {H : Finset ℕ} {F : ℕ → ℕ}

theorem large_prime (small : N≤2^s) :
    ∃ P, P.Prime ∧ N<P ∧ P≤2^(2*s+5) := by
  refine ⟨fresh s 0,fresh_prime _ _,small.trans_lt (fresh_large _ _),nth_upper ?_⟩
  exact le_rfl

theorem spacing (r : ℕ) (pos : 0<M) :
    ∃ p : ℕ, 8*M<p ∧ 2^r<p ∧ (∀ h, 0<h → h≤2^r → h.Coprime p) ∧ p≤M*2^(2*r+8) := by
  obtain ⟨q,prime,big,le⟩ := large_prime (le_refl (2^r))
  let j := Nat.clog q (8*M+1)
  have hj : 0<j := Nat.clog_pos prime.one_lt (by omega)
  have hi : q^(j.pred)≤8*M := Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self prime.one_lt (by omega))
  refine ⟨q^j,Nat.le_pow_clog prime.one_lt _,big.trans_le (Nat.le_self_pow hj.ne' _),?_,?_⟩
  · intro h hp l
    exact (prime.coprime_iff_not_dvd.mpr
      (fun d => not_le_of_gt big ((Nat.le_of_dvd hp d).trans l))).symm.pow_right _
  rw [show q^j=q^j.pred*q by rw [← pow_succ,show j.pred+1=j from Nat.succ_pred_eq_of_pos hj]]
  apply (Nat.mul_le_mul hi le).trans
  rw [show 2*r+8=2*r+5+3 by omega,pow_add]
  norm_num
  exact le_of_eq (by ring)

theorem row_width (space : P≤M*2^(2*r+8)) (u : Short r F) (small : N≤2^s) :
    P*F N+2*M ≤ M*2^(width r s+2*r+10) := by
  apply (Nat.add_le_add_right (Nat.mul_le_mul space (u.cap _ _ small)) _).trans
  rw [Nat.mul_assoc,← pow_add,Nat.mul_comm 2 M,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  let b := 2*r+8+width r s
  rw [show width r s+2*r+10=b+2 by unfold b; omega,pow_add 2 b]
  have h := Nat.one_le_two_pow (n:=b)
  change 2^b+2≤2^b*4
  omega

theorem leaf_block (good : Leaf r H) (cap : R≤2^r) :
    ∃ l, 2*R+1<l ∧ l≤2^(8*r^2+(r+2)) ∧ ∀ h∈H, h ∣ l := by
  obtain ⟨m,pos,short,d⟩ := good
  refine ⟨m*(2*R+2),Nat.le_mul_of_pos_left _ pos,?_,fun _ h => dvd_mul_of_dvd_left (d _ h) _⟩
  rw [pow_add]
  apply Nat.mul_le_mul short
  rw [pow_add]
  have := Nat.one_le_two_pow (n:=r)
  omega

end
end DFA.Splitting

/-! Packing two families of child schedules. A, B i are copied
unchanged between rows and Q may vary between rows. -/
namespace DFA.Physical
noncomputable section
open Schedule Splitting Rows
variable {X G : Type} [Group G] {h r M p N k P : ℕ} {F : ℕ → ℕ}
  {A Q : Tape X} {B : ℕ → Tape X}

def span (M p : ℕ) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2*M
  | i+1 => p*F i+2*M

lemma fits (good : Short r F) (big : 8*M<p) (i : ℕ) :
    span M p F i ≤ p*F i := by
  cases i with
  | zero =>
    rw [span]
    exact le_trans (by omega : 2*M≤p) (Nat.le_mul_of_pos_right _ (good.pos _))
  | succ i =>
    rw [span]
    have t := Nat.mul_le_mul_left p (show F i+1≤F (i+1) from good.inc (Nat.lt_succ_self _))
    rw [Nat.mul_succ] at t
    omega

def place (p : ℕ) (F : ℕ → ℕ) (Q A : Tape X) (B : ℕ → Tape X) : ℕ → Tape X
  | 0 => Q++A
  | i+1 => padTo (p*F i) (place p F Q A B i) ++ (Q++B i)

lemma place_length (good : Short r F) (big : 8*M<p)
    (lQ : Q.length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M) (i : ℕ) :
    (place p F Q A B i).length = span M p F i := by
  induction i with
  | zero => rw [place,List.length_append,lQ,lA,span,two_mul]
  | succ i ih =>
    rw [place,List.length_append,List.length_append,lQ,lB,
      pad_length (ih.le.trans (fits good big i)),span,two_mul]

variable (s : MulAut (Space G h)) (a : X → Space G h)

theorem place_value (good : Short r F) (big : 8*M<p)
    (lQ : Q.length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M) (n : ℕ) :
    run s a (place p F Q A B n) = row s p ((s^M) (run s a A))
      (layout F n (fun i => (s^(p*F i+M)) (run s a (B i)))) (run s a Q) := by
  rw [layout_value]
  induction n with
  | zero => rw [place,join,lQ,product_zero,mul_one]
  | succ n ih =>
    have len := place_length good big lQ lA lB n
    rw [place,join,pad_length (len.le.trans (fits good big n)),padded,
      ih,join,lQ,map_mul,product_next,mul_assoc _ (product _ _),pow_add s (p*F n) M,
      MulAut.mul_apply]

def pack (p : ℕ) (F : ℕ → ℕ) (N P : ℕ) (Z : ℕ → Tape X) (A : Tape X)
    (B : ℕ → Tape X) := copies (fun t => place p F (Z t) A B N) P

variable {Z : ℕ → Tape X}

lemma pack_length (good : Short r F) (big : 8*M<p)
    (lZ : ∀ t, (Z t).length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M)
    (N P : ℕ) : (pack p F N P Z A B).length=span M p F N * P :=
  copies_length (w:=fun t => place p F (Z t) A B N)
    (fun t => place_length good big (lZ t) lA lB N) _

theorem pack_value (good : Short r F) (big : 8*M<p)
    (lZ : ∀ t, (Z t).length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M)
    (N P : ℕ) :
    run s a (pack p F N P Z A B) = timed (s^span M p F N)
      (fun t => row s p ((s^M) (run s a A))
        (layout F N (fun i => (s^(p*F i+M)) (run s a (B i)))) (run s a (Z t))) P := by
  unfold pack
  rw [repeat_run s a (w:=fun t => place p F (Z t) A B N)
    (fun t => place_length good big (lZ t) lA lB N)]
  apply timed_congr
  exact fun i _ => place_value s a good big (lZ i) lA lB N

lemma pack_bound {b : ℕ} (good : Short r F) (big : 8*M<p)
    (spaced : p≤M*2^(2*r+8)) (few : N≤2^k) (small : P≤2^b)
    (lZ : ∀ t, (Z t).length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M) :
    (pack p F N P Z A B).length ≤ M*2^(width r k+2*r+10+b) := by
  rw [pack_length good big lZ lA lB,pow_add _ _ b,← Nat.mul_assoc]
  exact Nat.mul_le_mul ((fits good big N).trans
    ((Nat.le_add_right _ _).trans (row_width spaced good few))) small

end
end DFA.Physical

/-! One model and one period. Y indexes its possible known input
tables. The transition relation specifies what a child request may use
from the tables and the parent, independently of the other child. -/
namespace DFA.Physical
noncomputable section
open Classical Schedule Rows Control
variable {X : Type}

structure Grid (X : Type) where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  Y : Type
  h : ℕ
  pos : 0<h
  n : ℕ
  d : ℕ
  e : ℕ
  model : Model G n d e
  spell : G → ℕ → G
  spells : ∀ z, Spells model.S d (spell z) z
  s : Y → MulAut (Space G h)
  v : Y → Space G h
  shift : ∀ y, Shifts (s y)
  period : ∀ y, s y ^ h = MulAut.conj (v y)
  a : Y → X → Space G h

attribute [instance] Grid.group Grid.finite

namespace Grid
variable (g : Grid X)

abbrev GroupOf := Space g.G g.h
abbrev Want := g.Y → g.GroupOf

def output (w : Tape X) : g.Want := fun y => run (g.s y) (g.a y) w

def root (W : g.Want) (m P e : ℕ) : g.Want :=
  fun y => shortRoot (g.s y ^ m) (W y) (g.v y ^ m) g.h P e

def flankAt (W : g.Want) (m P e : ℕ) (F : ℕ → ℕ) (p N i : ℕ) : g.Want :=
  fun y => flank F p g.h N (g.v y) (g.root W m P e y) i

def undo (t : ℕ) (A : g.Want) : g.Want := fun y => (g.s y ^ t)⁻¹ (A y)

def front (W : g.Want) (m P e : ℕ) (F : ℕ → ℕ) (p N M : ℕ) (A : g.GroupOf) :=
  g.undo M (fun y => A * (g.flankAt W m P e F p N 0 y)⁻¹)

def behind (W : g.Want) (m P e : ℕ) (F : ℕ → ℕ) (p N M i : ℕ) (B : g.GroupOf) :=
  g.undo (p*F i+M) (fun y => g.flankAt W m P e F p N i y * B *
    (g.flankAt W m P e F p N (i+1) y)⁻¹)

def knobs (W : g.Want) (m l : ℕ) (i : Fin g.h) (j : ℕ) (y : g.Y) :=
  g.spell (target W (fun y => g.v y ^ m) l i y) j

/-- Only the following three forms of child request are needed.
Neither sibling tape is a parameter of this relation. -/
inductive Next (W : g.Want) : g.Want → Prop
  | head (m P e F p N M A) : Next W (g.front W m P e F p N M A)
  | tail (m P e F p N M i B) : Next W (g.behind W m P e F p N M i B)
  | ask (m l j : ℕ) {q} (ok : SimpleRequest g.model (g.knobs W m l) g.s m j q) :
      Next W (column q)

def Left (W A : g.Want) (B : ℕ → g.Want) (F : ℕ → ℕ) (p M N m P : ℕ) :=
  ∀ y (Q : ℕ → g.GroupOf), timed (g.s y^m) (fun t =>
    row (g.s y) p ((g.s y^M) (A y))
      (layout F N (fun i => (g.s y^(p*F i+M)) (B i y))) (Q t)) P=W y

def Right (W : g.Want) (Q : ℕ → g.Want) (F : ℕ → ℕ) (p N m P : ℕ) :=
  ∀ y (A : g.GroupOf) (B : ℕ → g.GroupOf), timed (g.s y^m) (fun t =>
    row (g.s y) p A (layout F N B) (Q t y)) P=W y

end Grid
end
end DFA.Physical

/-! Ordinary signed computation once constants for the model
are available. The family of inputs need not be finite. -/
namespace DFA.Signals
noncomputable section
open Classical Selector Sampling Control Rows
variable {G Y : Type} [Group G] {A : Set (Y → G)} {S : Set G}
  {m n d e : ℕ} {x : Y → G} {P : Y → Prop}

def Knows (A : Set (Y → G)) := ∀ z : G, fixed Y z ∈ A
def Gate (A : Set (Y → G)) (m : ℕ) (P : Y → Prop) :=
  ∀ z : G, Cost A m (granted P (fixed Y z))

lemma Knows.const (k : Knows A) (pos : 0<m) (z : G) :
    Cost A m (fixed Y z) := (Cost.letter (k z)).weaken pos

lemma Gate.weaken (g : Gate A m P) (le : m≤n) : Gate A n P :=
  fun z => (g z).weaken le

lemma relay (P : Y → Prop) (z : G) :
    wire (fixed Y) P z = granted P (fixed Y z) := by
  have live (y) : faithful (fixed Y) y := ⟨MonoidHom.id G,fun _ => rfl,fun _ _ e => e⟩
  simp only [wire,live,true_and]

theorem circuit (k : Knows A) (pos : 0<m) (cl : ClosedTargets S) (diam : Diameter S d)
    (depth : Depth (Gate A m) e P) : Gate A (d*(4^e*m)) P := by
  have one : Gives A S (fixed Y) m (fun _ => True) := by
    intro z _
    rw [relay]
    rw [show granted (fun _ => True) (fixed Y z) = fixed Y z by funext y; simp [granted]]
    exact k.const pos z
  have atom (Q) (p : Gate A m Q) : Gives A S (fixed Y) m Q := by
    intro z _
    rw [relay]
    exact p z
  intro z
  rw [← relay]
  exact (Selector.compile cl one atom depth).all diam z

def masked (P : Y → Prop) : (Y → G) →* (Y → G) where
  toFun := granted P
  map_one' := by funext y; simp [granted]
  map_mul' f g := by funext y; by_cases h : P y <;> simp [granted,h]

lemma Gate.apply (gate : Gate A m P) (read : ReadCost G e) (hx : Cost A n x) :
    Cost A (e*(2*n+m)) (granted P x) := by
  apply Cost.bind (Cost.project read ((masked P).comp (lookupAt x)))
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨z,h⟩ := observe x ht
  change Cost _ _ (granted P (lookupAt x t))
  rcases h with h|h
  · rw [h]
    exact (gate z).weaken (Nat.le_add_left _ _)
  rw [h]
  have eq : granted P (action x z) = x * granted P (fixed Y z) * x⁻¹ := by
    funext y
    by_cases hy : P y
    · simp only [granted,if_pos hy,Pi.mul_apply,Pi.inv_apply]
      rfl
    simp only [granted,if_neg hy,Pi.mul_apply,Pi.inv_apply,mul_one,mul_inv_cancel]
  rw [eq]
  exact hx.conjugate (gate z)

lemma lift_layers {f : G → G} (cost : Cost (chunk (Mixed.layers G) 0 2) m f)
    (k : Knows A) (hx : Cost A n x) :
    Cost A (m*(2*n+1)) (f ∘ x) := by
  apply Cost.bind (Cost.project cost (lookupAt x))
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨z,h⟩ := observe x ht
  rcases h with h|h
  · rw [h]
    exact k.const (Nat.succ_pos _) z
  rw [h]
  exact hx.conjugate (Cost.letter (k z))

end
end DFA.Signals

/-! Equality in a known model, at a linear cost in the offered word.
In natural degree testing the images of single points suffices. -/
namespace DFA.Signals
noncomputable section
open Classical Selector Sampling Control Rows Lookup Ranking Alt Bounds
variable {G Y : Type} [Group G] {A : Set (Y → G)} {S : Set G}
  {m n d e r : ℕ} {x : Y → G}

def Tests (G : Type) [Group G] (d : ℕ) :=
  ∀ {Y : Type} {A : Set (Y → G)} {m : ℕ} {x : Y → G}, Knows A → 0<m →
    Cost A m x → Gate A (d*m) (fun y => x y=1)

def Powers (G : Type) [Group G] (d : ℕ) :=
  ∀ {Y : Type} {A : Set (Y → G)} {m : ℕ} {x : Y → G}, Knows A → 0<m →
    Cost A m x → ∀ p : ℕ, Cost A (d*m) (x^p)

def Slots (f : G → ℕ → G) (d : ℕ) :=
  ∀ {Y : Type} {A : Set (Y → G)} {m : ℕ} {x : Y → G}, Knows A → 0<m →
    Cost A m x → ∀ j, Computes A (d*m) (fun y => f (x y) j)

lemma Tests.weaken (t : Tests G d) (le : d≤e) : Tests G e := by
  intro Y A m x k pos c
  exact (t k pos c).weaken (Nat.mul_le_mul_right _ le)

lemma Powers.weaken (t : Powers G d) (le : d≤e) : Powers G e := by
  intro Y A m x k pos c p
  exact (t k pos c p).weaken (Nat.mul_le_mul_right _ le)

lemma Slots.weaken {f : G → ℕ → G} (t : Slots f d) (le : d≤e) : Slots f e := by
  intro Y A m x k pos c j
  exact (t k pos c j).weaken (Nat.mul_le_mul_right _ le)

theorem bounded_ops [Fintype G] [IsSimpleGroup G] (ha : Nonabelian G)
    (f : G → ℕ → G) :
    let u := productCost (Fintype.card G) (Fintype.card G)
    Tests G u ∧ Powers G u ∧ Slots f u := by
  have known {Y : Type} {T : Set (Y → G)} {s : ℕ} {z : Y → G} (k : Knows T)
      (p : 0<s) (h : Cost T s z) :
      Computes T (productCost (Fintype.card G) (Fintype.card G)*s) z :=
    Lookup.compile ⟨k,Fintype.card_pos,simple_diameter,ha⟩
      (fun _ _ ne => ⟨id,ne,h⟩) p
  refine ⟨?_,?_,?_⟩
  · intro Y T m x k p h z
    exact known k p h (fun a => if a=1 then z else 1)
  · intro Y T m x k p h j
    have e : x^j=(fun a => a^j) ∘ x := by funext y; rw [Pi.pow_apply]; rfl
    rw [e]
    exact known k p h _
  intro Y T m x k p h j t
  exact known k p h (fun a => t (f a j))

lemma three_times (pos : 0<m) (a : ℕ) : a*(2*m+1) ≤ a*3*m := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

def testPrice (n : ℕ) := n*(4^Nat.clog 2 n*(fee n 1*3))

theorem natural_test (size : 8≤n) : Tests (Ranking.A n) (testPrice n) := by
  intro Y T m x k pos hx
  have point (i : Fin n) : Gate T (fee n 1*3*m) (fun y => (x y).val i=i) := by
    intro z
    convert (lift_layers (point_read size i (fun t => if t=i then z else 1)) k hx).weaken
      (three_times pos _) using 1
    funext y
    by_cases h : (x y).val i=i <;> simp only [granted,Function.comp_apply,h,↓reduceIte]
    rfl
  have l : Fintype.card (Fin n)≤2^Nat.clog 2 n := by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _
  have depth : Depth (Gate T (fee n 1*3*m)) (0+Nat.clog 2 n) (fun y => x y=1) := by
    apply (Depth.every l (f:=fun i y => (x y).val i=i) (fun i => .atom (point i))).iff_at
    intro y
    exact ⟨fun eq i => by rw [eq]; rfl,fun all => Subtype.ext (Equiv.ext all)⟩
  have diam : Diameter (cycles (Fin n)) n := by
    simpa only [Fintype.card_fin] using (cycle_diameter (E:=Fin n))
  have cl := cycles_closed (E:=Fin n) (by rw [Fintype.card_fin]; omega)
  have out := circuit k (Nat.mul_pos (Nat.mul_pos (fee_pos _ _) (by decide)) pos) cl diam depth
  simpa only [testPrice,Nat.zero_add,Nat.mul_assoc] using out

end
end DFA.Signals

/-! Computational depth measured by signed operations on a single
model. It costs a polynomial factor per layer, even in natural degree. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule Lookup
variable {X : Type} {g : Grid X} {n d k r : ℕ} {W U : g.Want}
  {z : g.Y → g.G}

inductive Term (g : Grid X) : ℕ → (g.Y → g.G) → Prop
  | letter (i : Fin g.h) (x : X) : Term g 0 (fun y => g.a y x i)
  | turn (i : Fin g.h) : Term g 0 (fun y => g.v y i)
  | const (a : g.G) : Term g 0 (fixed g.Y a)
  | later {d f} (c : Term g d f) : Term g (d+1) f
  | inv {d f} (c : Term g d f) : Term g (d+1) f⁻¹
  | mul {d f h} (c : Term g d f) (b : Term g d h) : Term g (d+1) (f*h)
  | pow {d f} (c : Term g d f) (p : ℕ) : Term g (d+1) (f^p)
  | lookup {d f} (c : Term g d f) (j : ℕ) (F : g.G → g.G) :
      Term g (d+1) (fun y => F (g.spell (f y) j))
  | prod {d} (f : ℕ → g.Y → g.G) (l : ℕ) (fit : l≤g.h) (ok : ∀ j<l, Term g d (f j)) :
      Term g (d+1) (product f l)

def Form (g : Grid X) (d : ℕ) (W : g.Want) :=
  ∀ i, Term g d (fun y => W y i)

structure Inputs (g : Grid X) (A : Set (g.Y → g.G)) : Prop where
  knows : Knows A
  turn : ∀ i, (fun y => g.v y i) ∈ A
  letter : ∀ i x, (fun y => g.a y x i) ∈ A

structure Efficient (g : Grid X) (k : ℕ) : Prop where
  two : 2≤k
  fits : g.h≤k
  powers : Powers g.G k
  slots : Slots g.spell k

theorem Term.cost {A : Set (g.Y → g.G)} (t : Term g d z) (ok : Efficient g k) (h : Inputs g A) :
    Cost A (k^d) z := by
  have p : 0<k := lt_of_lt_of_le (by decide) ok.two
  induction t with
  | letter i x => rw [pow_zero]; exact Cost.letter (h.letter i x)
  | turn i => rw [pow_zero]; exact Cost.letter (h.turn i)
  | const a => rw [pow_zero]; exact Cost.letter (h.knows a)
  | later _ ih =>
    exact ih.weaken (Nat.pow_le_pow_right p (Nat.le_succ _))
  | inv _ ih =>
    exact ih.inv.weaken (Nat.pow_le_pow_right p (Nat.le_succ _))
  | mul _ _ ih il =>
    rw [pow_succ']
    exact (ih.mul il).weaken (by rw [← two_mul]; exact Nat.mul_le_mul_right _ ok.two)
  | pow _ j ih =>
    rw [pow_succ']
    exact ok.powers h.knows (by positivity) ih j
  | lookup _ j F ih =>
    rw [pow_succ']
    exact ok.slots h.knows (by positivity) ih j F
  | prod f l fit _ ih =>
    rw [pow_succ']
    exact (cost_prod ih).weaken (Nat.mul_le_mul_right _ (fit.trans ok.fits))

lemma Term.weaken (t : Term g d z) (l : d≤n) : Term g n z := by
  induction l with
  | refl => exact t
  | step _ ih => exact ih.later

lemma Form.weaken (t : Form g d W) (l : d≤n) : Form g n W := fun i => (t i).weaken l
lemma Form.inv (t : Form g d W) : Form g (d+1) W⁻¹ := fun i => (t i).inv
lemma Form.mul (t : Form g d W) (u : Form g d U) : Form g (d+1) (W*U) :=
  fun i => (t i).mul (u i)
lemma Form.pow (t : Form g d W) (p : ℕ) : Form g (d+1) (W^p) := by
  intro i
  exact (t i).pow p

lemma Form.turn (g : Grid X) : Form g 0 g.v := fun _ => .turn _
lemma Form.constant (g : Grid X) (u : g.GroupOf) : Form g 0 (fun _ => u) :=
  fun i => .const (u i)

end
end DFA.Physical

/-! In a common labeling the cyclic shift has one inner wrap.
Large offsets take the same number of operations as small ones. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule
variable {X : Type} {g : Grid X} {d n : ℕ} {W : g.Want}

def Straight (g : Grid X) :=
  ∀ y (t : ℕ) (q : g.GroupOf) (i : Fin g.h),
    ((g.s y)^t) q i =
      MulAut.conj ((g.v y i)^((i.val+t)/g.h)) (q (advance i t))

def move (g : Grid X) (t : ℕ) (W : g.Want) : g.Want :=
  fun y => (g.s y ^ t) (W y)

def running (g : Grid X) (t : ℕ) (W : g.Want) (n : ℕ) : g.Want :=
  fun y => initial (g.s y^t) (W y) n

lemma Form.shifted (c : Form g d W) (s : Straight g) (t : ℕ) :
    Form g (d+3) (move g t W) := by
  intro i
  let e := (i.val+t)/g.h
  have k := (((Term.turn (g:=g) i).pow e).weaken (by omega : 1≤d+1))
  change Term g (d+3) (fun y => ((g.s y)^t) (W y) i)
  unfold Straight at s
  simp only [s,MulAut.conj_apply]
  exact (k.mul (c (advance i t)).later).mul k.inv

lemma inverse_time (g : Grid X) (t : ℕ) :
    ∃ t', ∀ y, (g.s y^t)⁻¹=g.s y^t' := by
  let k := g.h*Fintype.card g.G
  have pos : 0<k := Nat.mul_pos g.pos Fintype.card_pos
  refine ⟨t*(k-1),fun y => ?_⟩
  have eq : (g.s y)^k=1 := by
    apply conjugation_exponent (g.period y)
    intro x
    funext i
    rw [Pi.pow_apply,pow_card_eq_one,Pi.one_apply]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  rw [show t+t*(k-1)=k*t by
    rw [Nat.add_comm,Nat.mul_comm k,← Nat.mul_succ,show (k-1).succ=k by omega],pow_mul,eq,one_pow]

lemma Form.undo (c : Form g d W) (s : Straight g) (t : ℕ) :
    Form g (d+3) (g.undo t W) := by
  obtain ⟨l,e⟩ := inverse_time g t
  have eq : g.undo t W=move g l W := by
    funext y
    rw [Grid.undo,move,e]
  rw [eq]
  exact c.shifted s l

lemma running_product (d : ℕ) (W : g.Want) (n : ℕ) (i : Fin g.h) :
    (fun y => running g d W n y i) = product (fun j y => move g (d*j) W y i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product_next,← ih]
    funext y
    rw [running,initial_next,Pi.mul_apply,Pi.mul_apply,move,pow_mul]
    rfl

lemma Form.running (c : Form g d W) (s : Straight g) (t : ℕ) (le : n≤g.h) :
    Form g (d+4) (running g t W n) := by
  intro i
  rw [running_product]
  exact Term.prod _ n le (fun j _ => c.shifted s (t*j) i)

end
end DFA.Physical

/-! A cyclic shift with a single conjugation at each wrap. -/
namespace DFA.Stream
noncomputable section
open Classical Rows Control Physical
variable {G X : Type} [Group G] {h : ℕ}

def stepBy (v : G) (t : ℕ) : Space G h →* Space G h where
  toFun q i := MulAut.conj (v^((i.val+t)/h)) (q (advance i t))
  map_one' := by funext i; exact map_one _
  map_mul' q z := by funext i; exact map_mul _ _ _

lemma carry (m t : ℕ) (pos : 0<h) :
    m/h+(m%h+t)/h=(m+t)/h := by
  rw [Nat.add_comm (m/h),← Nat.add_mul_div_left _ _ pos,add_right_comm,Nat.mod_add_div]

lemma step_add (v : G) (l t : ℕ) (q : Space G h) :
    stepBy v l (stepBy v t q) = stepBy v (l+t) q := by
  funext i
  change MulAut.conj (v^((i.val+l)/h)) (MulAut.conj (v^((advance i l).val.add t / h))
    (q (advance (advance i l) t))) = MulAut.conj (v^((i.val+(l+t))/h)) (q (advance i (l+t)))
  rw [advance_add,← MulAut.mul_apply,← map_mul,← pow_add]
  change MulAut.conj (v^((i.val+l)/h+((i.val+l)%h+t)/h)) _ = _
  rw [carry _ _ (Nat.zero_lt_of_lt i.isLt),Nat.add_assoc]

lemma step_zero (v : G) (q : Space G h) : stepBy v 0 q=q := by
  funext i
  change MulAut.conj (v^((i.val+0)/h)) (q (advance i 0)) = _
  rw [Nat.add_zero,Nat.div_eq_of_lt i.isLt,pow_zero,map_one,MulAut.one_apply,advance_zero]

lemma step_full (v : G) (q : Space G h) : stepBy v h q=MulAut.conj (fixed (Fin h) v) q := by
  funext i
  have eq : advance i h=i := by
    apply Fin.ext
    exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt i.isLt)
  change MulAut.conj (v^((i.val+h)/h)) (q (advance i h)) = _
  rw [eq,Nat.add_div_right _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,
    Nat.zero_add,pow_one]
  rfl

def rotate [Fintype G] (pos : 0<h) (v : G) : MulAut (Space G h) :=
  let f := stepBy (h:=h) v 1
  have inj : Function.Injective f := by
    intro a b e
    have same := congrArg (stepBy v (h-1)) e
    unfold f at same
    rw [step_add,step_add,Nat.sub_add_cancel pos,step_full,step_full] at same
    exact (MulAut.conj _).injective same
  MulEquiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

variable [Fintype G]

lemma rotate_pow (pos : 0<h) (v : G) (t : ℕ) (q : Space G h) :
    (rotate pos v ^ t) q = stepBy v t q := by
  induction t with
  | zero => rw [pow_zero,MulAut.one_apply,step_zero]
  | succ t ih =>
    rw [pow_succ',MulAut.mul_apply,ih]
    exact (step_add v 1 t q).trans (by rw [Nat.one_add])

lemma rotate_period (pos : 0<h) (v : G) :
    rotate pos v ^ h = MulAut.conj (fixed (Fin h) v) := by
  apply MulEquiv.ext
  intro q
  rw [rotate_pow,step_full]

lemma rotate_shift (pos : 0<h) (v : G) : Shifts (rotate pos v) :=
  fun i => ⟨MulAut.conj (v^((i.val+1)/h)),fun _ => rfl⟩

end
end DFA.Stream
