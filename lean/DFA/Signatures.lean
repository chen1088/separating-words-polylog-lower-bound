import DFA.RowCosts
import DFA.NaturalInverse
import DFA.LocalSignals
import DFA.NaturalMixed
import DFA.Isolation
import DFA.Grid

/-!
# Costs of requests, local data, and canonical signatures
-/

/-! An explicit log length bound for the literal schedule.
The costs f and g are base-two logarithms for signed names and
positive inverses on generating lists respectively. -/
namespace DFA.Physical
noncomputable section
open Classical Bounds Splitting
variable {X T : Type} {D : T → Grid X} {r b u R B m a f g : ℕ} {W : Task D}

def schedulePrice (r b f g : ℕ) := 1000000000*(r+1)^2*(b+1) + (2*f+2*g+16)

lemma total_price (rle : r≤b) :
    logCost r (gapBits b) (rowBits r b) (2*f+2*g+16) ≤ schedulePrice r b f g := by
  unfold logCost fullCost leafCost charge Splitting.width gapBits rowBits schedulePrice
  nlinarith only [Nat.mul_le_mul_left (r^2) rle,Nat.zero_le r,Nat.zero_le b,Nat.zero_le (r*b),
    Nat.zero_le (r^2*b),Nat.zero_le (r^2)]

theorem schedule (size : Size D r b) (pos : 0<R) (scale : R≤2^r)
    (cut : 64*(r+1)≤B) (valid : ∀ t, (D t).h∈candidates R B)
    (windows : u≤3*R+1) (inv : Universal D u a) (gen : Generates D u)
    (names : Names D u W (512*(r+1)) m) (nameCost : m≤2^f) (invCost : a≤2^g) :
    ∃ w : Tape X, w.length≤2^schedulePrice r b f g ∧ ∀ t, (D t).output w = W t := by
  obtain ⟨P,le,ok⟩ := choose_ready size
  obtain ⟨w,len,h⟩ := literal_mask ok le_rfl le pos scale cut valid windows inv gen names
    (budget_bound nameCost invCost)
  exact ⟨w,len.le.trans (Nat.pow_le_pow_right (by decide) (total_price size.first)),h⟩

variable [Fintype X] {k l s : ℕ}

theorem natural_lift (alpha : Fintype.card (Lifted X u)≤2^l) (lo : 10≤k) (hi : k≤2^l)
    (models : ∀ t, ∃ d, 10≤d ∧ d≤k ∧ Nonempty (Ranking.A d ≃* (D t).G))
    (diam : ∀ d, 10≤d → d≤k → ∀ a : Lifted X u → Ranking.A d, Subgroup.closure (Set.range a)=⊤ →
      Sampling.Diameter (Set.range a) (2^s)) :
    Universal D u (2^(13778910*(l+1)^3+330*s)) := by
  obtain ⟨m,le,P,h,ok⟩ := natural_generated alpha lo hi diam
  exact ⟨m,le,P,h,fun t => ok _ (models t)⟩

end
end DFA.Physical

/-! The signed words for all requests follow from signals isolating
the input letters, constants and one return at each model and phase. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule
variable {X T : Type} {D : T → Grid X} {g : Grid X} {u b n k d l depth : ℕ}
    {W V : Task D}

def costOf (count n b k d : ℕ) := count*(n*(k^d*b))

theorem form_cost [Fintype T] (ok : ∀ t, Efficient (D t) k) (h : LocalInputs D u b)
    (le : ∀ t, (D t).h≤n) (form : ∀ t, Form (D t) d (W t)) :
    Available D u (costOf (Fintype.card T) n b k d) W :=
  collect W le (fun t i => through ((form t i).cost (ok t) (h t i)))

theorem propagate [Fintype T] (s : ∀ t, Straight (D t))
    (ok : ∀ t, Efficient (D t) k) (h : LocalInputs D u b)
    (le : ∀ t, (D t).h≤n) (start : ∀ t, Form (D t) (d+1) (W t)) :
    Names D u W depth (costOf (Fintype.card T) n b k (d+1+14*depth)) := by
  constructor
  · exact fun V path => form_cost ok h le fun t => (path t).depth (s t) (start t)
  intro e
  exact form_cost ok h le fun t => (((Form.turn (D t)).pow (e t)).weaken (by omega))

def opposite (D : T → Grid X) (x : X) : Task D :=
  fun t => (D t).undo 1 (fun y => ((D t).a y x)⁻¹)

lemma opposite_form (s : ∀ t, Straight (D t)) (x : X) (t : T) :
    Form (D t) 4 (opposite D x t) := by
  have base : Form (D t) 0 (fun y => (D t).a y x) := fun i => .letter i x
  exact base.inv.undo (s t) 1

lemma first_mark {x : X} {w : Tape X} (ok : ∀ t, (D t).output w=opposite D x t) :
    ∀ t, (D t).output (some x::w) = 1 := by
  intro t
  funext y
  have eq := congrFun (ok t) y
  unfold opposite Grid.output at eq
  rw [Grid.output,run,slot,eq]
  conv => lhs; rhs; lhs; rw [← pow_one ((D t).s y)]
  rw [Grid.undo_apply,mul_inv_cancel]
  rfl

def powerLimit (l : ℕ) := 2^(240*(l+1))
def signalBits (r l f : ℕ) :=
  l+r+(240*(l+1))*(4+14*(512*(r+1)))+f

lemma signal_price [Fintype T] {f r : ℕ} (count : Fintype.card T≤2^l)
    (inputs : b≤2^f) :
    costOf (Fintype.card T) (2^r) b (powerLimit l) (4+14*(512*(r+1)))≤2^signalBits r l f := by
  rw [costOf,powerLimit,← pow_mul,signalBits,pow_add,pow_add,pow_add]
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul count (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ inputs))

end
end DFA.Physical

/-! The quantitative input for one simple group. The probes used
to compare windows need not equal the targets used for the row gates. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule Ranking Alt Bounds
variable {G : Type} [Group G] [Fintype G] {b k l : ℕ}

structure Kit (G : Type) [Group G] [Fintype G] (b : ℕ) where
  n : ℕ
  d : ℕ
  e : ℕ
  model : Model G n d e
  spell : G → ℕ → G
  good : ∀ z, Spells model.S d (spell z) z
  test : Tests G (powerLimit b)
  pow : Powers G (powerLimit b)
  slots : Slots spell (powerLimit b)
  prime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p≤2^b
  len : Upper b 1637 n
  pieces : Upper b 2 d
  read : Upper b 168 e
  probes : Set G
  stable : Stable probes
  gen : Subgroup.closure probes=⊤
  few : Nat.card probes≤2^(3*b)
  nonab : Nonabelian G

lemma limit_two (b : ℕ) : 2≤powerLimit b :=
  (show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
lemma limit_le (le : l≤b) : 2^l≤powerLimit b :=
  Nat.pow_le_pow_right (by decide) (by omega)

def stretch {n d e : ℕ} (M : Model G n d e) (le : d≤l) : Model G n l e where
  S := M.S
  c := M.c
  last := M.last
  law := M.law
  keep := M.keep
  closed := M.closed
  diam := M.diam.weaken le
  read := M.read

lemma insert_bound (size : Upper b 1 k) : Upper b 170 (insertionPrice k*3) :=
  (upper_fee size (size.mul (upper_fee size
    (size.mul (upper_fee size (upper_fee size (Upper.const 1))))))).right 3

lemma natural_kit_aux (size : 8≤k) (hi : k≤2^b)
    (len : 3 ∣ l) (c : ℕ → A k) (last : c l=1) (law : ∀ z, Mixed.evaluate z c (l+1)=1)
    (small : Upper b 1637 l) : Nonempty (Kit (A k) b) := by
  obtain ⟨f,hf,slots⟩ := spell_slots size
  let M := stretch (natural_model size len c last law)
    (Nat.le_mul_of_pos_right k (by omega : 0<k))
  obtain ⟨_,x,y⟩ := natural_sizes hi
  have u := Upper.initial hi
  refine ⟨⟨_,_,_,M,f,hf,?_,?_,?_,fun _ hp dv => (natural_prime hp dv).trans hi,
    small,x,y,cycles (Fin k),fun _ hz => cycle_conj hz,?_,?_,alt_nonab (by rw [Fintype.card_fin]; omega)⟩⟩
  · intro Y T m a
    exact Tests.weaken (natural_test size) ((upper_test u).mono (show 48≤240 by decide)).out
  · intro Y T m a
    exact Powers.weaken (natural_power size) (upper_power u).out
  · intro Y T m a
    exact Slots.weaken slots ((insert_bound u).mono (show 170≤240 by decide)).out
  · exact M.diam.generates
  rw [Nat.card_eq_fintype_card,mul_comm 3 b,pow_mul]
  exact (tag_count (by omega : 5≤k)).trans (Nat.pow_le_pow_left hi _)

lemma natural_kit_at (size : 8≤k) (hi : k≤2^b) (len : 3 ∣ l)
    (even : Even (l+1)) (large : Frame.mixedPrice k<l+1) (small : Upper b 1637 l) :
    Nonempty (Kit (A k) b) := by
  obtain ⟨c,_,last,law⟩ := Frame.alternating_mixed size even large
  exact natural_kit_aux size hi len c last law small

theorem natural_kit (size : 8≤k) (hi : k≤2^b) : Nonempty (Kit (A k) b) :=
  natural_kit_at size hi (length_congruences _).1 (length_congruences _).2.1
    (length_congruences _).2.2 (natural_sizes hi).1

end
end DFA.Physical

/-! Uniform names on generating lists. A model's names are
identity on the other models. Equivariance follows from the
literal words themselves. -/
namespace DFA.Stream
noncomputable section
open Classical NormalWords Sampling Inverting Physical
variable {I X G H : Type} [Group G] [Group H]
    {F : I → Type} [∀ i, Group (F i)] {m : ℕ}

abbrev Full (a : X → G) := Subgroup.closure (Set.range a)=⊤

structure Book (X : Type) {I : Type} (F : I → Type) [∀ i, Group (F i)] (m : ℕ) where
  label : ∀ i, (X → F i) → MulAut (F i)
  name : ∀ i (z : F i), ∃ w : Signed X, w.length≤m ∧
    (∀ a : X → F i, Full a → val (signs a) w=label i a z) ∧
    ∀ j, i≠j → ∀ a : X → F j, Full a → val (signs a) w=1

lemma map_signed (φ : G ≃* H) (a : X → G) (w : Signed X) :
    val (signs (φ ∘ a)) w = φ (val (signs a) w) := by
  induction w with
  | nil => rw [val_nil,val_nil,map_one]
  | cons z w ih =>
    rw [val_cons,val_cons,map_mul,ih]
    unfold signs
    split
    · rw [map_inv]; rfl
    rfl

lemma full_image {a : X → G} (p : Full a) (φ : G ≃* H) : Full (φ ∘ a) := by
  change Subgroup.closure (Set.range (φ.toMonoidHom ∘ a))=⊤
  rw [Set.range_comp,← MonoidHom.map_closure,p,Subgroup.map_top_of_surjective _ φ.surjective]

variable (B : Book X F m) {i : I} {a b : X → F i}

theorem Book.natural (ha : Full a) (φ : MulAut (F i)) :
    B.label i (φ ∘ a) = φ * B.label i a := by
  apply MulEquiv.ext
  intro z
  obtain ⟨w,_,ok,_⟩ := B.name i z
  rw [← ok _ (full_image ha φ),map_signed,ok a ha,MulAut.mul_apply]

def Book.tagged (i : I) (a : X → F i) := (B.label i a).symm ∘ a

lemma Book.tag_transport (ha : Full a) (φ : MulAut (F i)) :
    B.tagged i (φ ∘ a) = B.tagged i a := by
  funext z
  apply (B.label i (φ ∘ a)).injective
  rw [Book.tagged,Function.comp_apply,MulEquiv.apply_symm_apply,B.natural ha φ,
    MulAut.mul_apply,Book.tagged,Function.comp_apply,Function.comp_apply,MulEquiv.apply_symm_apply]

lemma Book.tag_match (h : B.tagged i a=B.tagged i b) :
    ∃ φ : MulAut (F i), φ ∘ a = b := by
  refine ⟨B.label i b * (B.label i a)⁻¹,?_⟩
  funext z
  change B.label i b (B.tagged i a z) = b z
  rw [h,Book.tagged,Function.comp_apply,MulEquiv.apply_symm_apply]

end
end DFA.Stream

/-! Compare bit strings at their earliest differing position.
True at that position has priority. -/
namespace DFA.Stream
noncomputable section
open Classical Finset Selector
variable {E C Y : Type} [Fintype E] {a b c : E → Prop}

def idx (i : E) := Fintype.equivFin E i
def earlier (i : E) := univ.filter (fun j => idx j < idx i)
lemma early {i j : E} : j∈earlier i ↔ idx j < idx i := by simp [earlier]

def Prior (a b : E → Prop) := ∃ i, (a i ∧ ¬b i) ∧ ∀ j∈earlier i, a j ↔ b j

lemma Prior.irrefl (a : E → Prop) : ¬Prior a a := by
  rintro ⟨i,⟨h,k⟩,_⟩
  exact k h

lemma Prior.trans (f : Prior a b) (g : Prior b c) : Prior a c := by
  obtain ⟨i,⟨ai,bi⟩,e⟩ := f
  obtain ⟨j,⟨bj,cj⟩,d⟩ := g
  rcases lt_trichotomy (idx i) (idx j) with l|l|l
  · exact ⟨i,⟨ai,fun k => bi ((d i (early.mpr l)).mpr k)⟩,
      fun k h => (e k h).trans (d k (early.mpr ((early.mp h).trans l)))⟩
  · exact (bi (((Fintype.equivFin E).injective l).symm ▸ bj)).elim
  exact ⟨j,⟨(e j (early.mpr l)).mpr bj,cj⟩,
    fun k h => (e k (early.mpr ((early.mp h).trans l))).trans (d k h)⟩

lemma agree (f : ¬Prior a b) (g : ¬Prior b a) : a=b := by
  by_contra ne
  let s := univ.filter (fun i => a i≠b i)
  have pos : s.Nonempty := by
    obtain ⟨i,k⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,k⟩⟩
  obtain ⟨i,hi,min⟩ := exists_min_image s idx pos
  have prev (j) (h : j∈earlier i) : a j ↔ b j := by
    have eq : a j=b j := by
      by_contra bad
      exact not_le_of_gt (early.mp h) (min _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    rw [eq]
  exact (mem_filter.mp hi).2 (propext
    ⟨fun h => by_contra fun k => f ⟨i,⟨h,k⟩,prev⟩,
     fun h => by_contra fun k => g ⟨i,⟨h,k⟩,fun j l => (prev j l).symm⟩⟩)

lemma champion (v : C → E → Prop) (s : Finset C) (h : s.Nonempty) :
    ∃ i∈s, ∀ j∈s, ¬ Prior (v j) (v i) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s hi ih =>
    by_cases p : s.Nonempty
    · obtain ⟨k,hk,m⟩ := ih p
      by_cases e : Prior (v i) (v k)
      · refine ⟨i,mem_insert_self _ _,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|inS
        · exact Prior.irrefl _
        exact fun a => m j inS (a.trans e)
      refine ⟨k,mem_insert_of_mem hk,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|inS
      · exact e
      exact m _ inS
    rw [not_nonempty_iff_eq_empty.mp p]
    exact ⟨i,by simp,fun j hj => by simp only [insert_empty_eq,mem_singleton] at hj; rw [hj]; exact Prior.irrefl _⟩

variable {input : (Y → Prop) → Prop} {d l : ℕ} {A B : Y → Prop}

lemma iff_depth (p : Depth input d A) (q : Depth input d B) :
    Depth input (d+4) (fun y => A y ↔ B y) := by
  exact (((p.later.both q.neg).neg).both ((p.neg.both q.later).neg)).iff_at (by intro i; tauto)

theorem prior_depth {a b : Y → E → Prop} (small : Fintype.card E≤2^l)
    (p : ∀ j, Depth input d (fun y => a y j)) (q : ∀ j, Depth input d (fun y => b y j)) :
    Depth input (d+4+l+1+l+2) (fun y => Prior (a y) (b y)) := by
  apply Depth.some_of small (f:=fun i y =>
    (a y i ∧ ¬b y i) ∧ ∀ j∈earlier i, a y j ↔ b y j)
  intro i
  have z := Depth.all_on (earlier i) ((card_le_univ _).trans small)
    (f:=fun j y => a y j ↔ b y j) (fun j _ => iff_depth (p j) (q j))
  exact (((p i).later.both (q i).neg).weaken (by omega)).both z

end
end DFA.Stream

/-! A polynomial number of comparisons completely identifies
a generating window up to change of labels. -/
namespace DFA.Stream
noncomputable section
open Classical NormalWords Sampling Inverting Physical Phases
variable {I X G : Type} [Group G] [Fintype G] {b m : ℕ} {F : I → Type}
  [∀ i, Group (F i)] [∀ i, Fintype (F i)]

abbrev Bits (X : Type) (K : Kit G b) := X × (↥K.probes × ↥K.probes)

def record (K : Kit G b) (a : X → G) (e : Bits X K) :=
  MulAut.conj (a e.1) e.2.1.val = e.2.2.val

lemma bit_bound [Fintype X] {v : ℕ} (K : Kit G b) (size : Fintype.card X≤2^v) :
    Fintype.card (Bits X K) ≤ 2^(v+(3*b+3*b)) := by
  have q := K.few
  rw [Nat.card_eq_fintype_card] at q
  rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
  exact Nat.mul_le_mul size (Nat.mul_le_mul q q)

theorem record_inj [IsSimpleGroup G] (K : Kit G b) :
    Function.Injective (record (X:=X) K) := by
  intro a c e
  funext x
  apply faithful_conjugation K.nonab
  apply MulEquiv.ext
  intro z
  have hz : z ∈ Subgroup.closure K.probes := K.gen.symm ▸ Subgroup.mem_top _
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    let p : Bits X K := (x,⟨u,hu⟩,⟨MulAut.conj (a x) u,K.stable _ hu _⟩)
    have hi : record K a p := rfl
    rw [e] at hi
    exact Eq.symm hi
  | one => rw [map_one,map_one]
  | mul a c _ _ p q => rw [map_mul,map_mul,p,q]
  | inv a _ p => rw [map_inv,map_inv,p]

variable (B : Book X F m) {i : I} (K : Kit (F i) b) {a c : X → F i}

def signature (B : Book X F m) (K : Kit (F i) b) (a : X → F i) :=
  record K (B.tagged i a)

theorem sign_test (a : X → F i) (e : Bits X K) :
    signature B K a e ↔
    MulAut.conj (a e.1) (B.label i a e.2.1.val) = B.label i a e.2.2.val := by
  rw [signature,record,Book.tagged,Function.comp_apply,
    ← (B.label i a).injective.eq_iff,MulAut.conj_apply,map_mul,map_mul,map_inv,
    MulEquiv.apply_symm_apply,MulAut.conj_apply]

lemma sign_transport (ha : Full a) (φ : MulAut (F i)) :
    signature B K (φ ∘ a)=signature B K a := by
  rw [signature,signature,B.tag_transport ha φ]

theorem same_signature [IsSimpleGroup (F i)] (ha : Full a) :
    signature B K a=signature B K c ↔ ∃ φ : MulAut (F i), φ ∘ a=c := by
  constructor
  · exact fun e => B.tag_match (record_inj K e)
  rintro ⟨φ,rfl⟩
  exact (sign_transport B K ha φ).symm

end
end DFA.Stream

/-! A series records the entire shifted alphabet, not just one
period. Reading a mask uses each time in increasing order. -/
namespace DFA.Stream
noncomputable section
open Classical Rows Control Physical
abbrev Series (X G : Type) := ℕ → X → G
variable {X G H : Type} [Group G] [Group H] {h R : ℕ} {a : Series X G} {v : G}

def see (a : Series X G) (R t : ℕ) (p : Pulse X R) := a (t+p.1.val) p.2
def Travels (a : Series X G) (h : ℕ) (v : G) :=
  ∀ t x, a (t+h) x=MulAut.conj v (a t x)

def Strong (a : Series X G) (R : ℕ) := ∀ t, Full (see a R t)

def observed (a : Series X G) : ℕ → Tape X → G
  | _,[] => 1
  | t,z::w => slot (a t) z * observed a (t+1) w

def change (a : Series X G) (s : ℕ) (φ : G ≃* H) : Series X H :=
  fun t x => φ (a (s+t) x)

lemma see_change (a : Series X G) (s : ℕ) (φ : G ≃* H) (R t : ℕ) :
    see (change a s φ) R t=φ ∘ see a R (s+t) := by
  funext p
  simp only [change,see,Function.comp_apply,Nat.add_assoc]

lemma changed (a : Series X G) (s : ℕ) (φ : G ≃* H) (t : ℕ) (w : Tape X) :
    observed (change a s φ) t w = φ (observed a (s+t) w) := by
  induction w generalizing t with
  | nil => rw [observed,observed,map_one]
  | cons z w ih =>
    rw [observed,observed,ih,map_mul,Nat.add_assoc]
    cases z
    · rw [slot,slot,map_one]
    rfl

lemma Travels.follow (tr : Travels a h v) (φ : G ≃* H) (s : ℕ) :
    Travels (change a s φ) h (φ v) := by
  intro t x
  rw [change,← Nat.add_assoc,tr,MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]
  rfl

lemma Travels.look (tr : Travels a h v) (R t : ℕ) :
    see a R (t+h)=MulAut.conj v ∘ see a R t := by
  funext i
  rw [see,add_right_comm,tr]
  rfl

lemma Travels.later (tr : Travels a h v) (t n : ℕ) (x : X) :
    a (t+h*n) x=MulAut.conj (v^n) (a t x) := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero,pow_zero,map_one,MulAut.one_apply]
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,tr,ih,pow_succ',map_mul,MulAut.mul_apply]

lemma Travels.reduced (tr : Travels a h v) (t : ℕ) (x : X) :
    MulAut.conj (v^(t/h)) (a (t%h) x) = a t x := by
  rw [← tr.later,Nat.mod_add_div]

def start (a : Series X G) (h : ℕ) (x : X) (i : Fin h) := a i.val x

variable [Fintype G]

lemma pulse_at (pos : 0<h) (tr : Travels a h v) (i : Fin h) (t : ℕ) (x : X) :
    ((rotate pos v)^t) (start a h x) i=a (i.val+t) x := by
  rw [rotate_pow]
  exact tr.reduced (i.val+t) x

lemma trace_at (pos : 0<h) (tr : Travels a h v) (i : Fin h) (t : ℕ) (w : Tape X) :
    ((rotate pos v)^t) (run (rotate pos v) (start a h) w) i = observed a (i.val+t) w := by
  induction w generalizing t with
  | nil => rw [run,map_one,Pi.one_apply,observed]
  | cons z w ih =>
    rw [run,map_mul,Pi.mul_apply,← MulAut.mul_apply,← pow_succ,ih,observed,Nat.add_assoc]
    cases z
    · rw [slot,map_one,Pi.one_apply,slot]
    rw [slot,slot,pulse_at pos tr]

theorem read_at (pos : 0<h) (tr : Travels a h v) (i : Fin h) (w : Tape X) :
    run (rotate pos v) (start a h) w i=observed a i.val w := by
  simpa only [pow_zero,MulAut.one_apply,Nat.add_zero] using trace_at pos tr i 0 w

end
end DFA.Stream

/-! Choose the phase with first signature as the last coordinate.
Use its own label for the entire period. Rotation from any marked
input reaches this normalized description. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset
variable {I X G : Type} [Group G] {h R m b : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}

def Distinct (a : Series X G) (R h : ℕ) :=
  ∀ s<h, ∀ t<h, ∀ φ : MulAut G, φ ∘ see a R s=see a R t → s=t

def key (B : Book (Pulse X R) F m) (K : Kit (F i) b) (a : Series X (F i)) (t : ℕ) :=
  signature B K (see a R t)

variable (B : Book (Pulse X R) F m) (K : Kit (F i) b)
    {a : Series X (F i)} {v : F i}

lemma key_mod (tr : Travels a h v) (full : Strong a R) (t : ℕ) :
    key B K a t=key B K a (t%h) := by
  have eq : see a R t=MulAut.conj (v^(t/h)) ∘ see a R (t%h) := by
    funext p
    rw [see,Function.comp_apply,see,← tr.later,add_right_comm (t%h),Nat.mod_add_div]
  exact (congrArg (signature B K) eq).trans (sign_transport B K (full (t%h)) _)

lemma key_iff [IsSimpleGroup (F i)] (pos : 0<h) (tr : Travels a h v)
    (full : Strong a R) (diff : Distinct a R h) (s t : ℕ) :
    key B K a s=key B K a t ↔ s%h=t%h := by
  rw [key_mod B K tr full s,key_mod B K tr full t]
  constructor
  · intro eq
    obtain ⟨φ,k⟩ := (same_signature B K (full _) (c:=see a R (t%h))).mp eq
    exact diff _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) φ k
  exact fun e => congrArg (key B K a) e

variable [Fintype X]

structure Canon {I X : Type} [Fintype X] {F : I → Type} [∀ i, Group (F i)]
    [∀ i, Fintype (F i)] {R m b : ℕ} {i : I}
    (B : Book (Pulse X R) F m) (K : Kit (F i) b) (h : ℕ) where
  a : Series X (F i)
  v : F i
  tr : Travels a h v
  strong : Strong a R
  exactly : ∀ s t, key B K a s=key B K a t ↔ s%h=t%h
  least : ∀ t, ¬Prior (key B K a t) (key B K a (h-1))
  label : B.label i (see a R (h-1))=1

theorem canonical [IsSimpleGroup (F i)] (pos : 0<h) (tr : Travels a h v)
    (full : Strong a R) (diff : Distinct a R h) :
    ∃ (y : Canon B K h) (j : Fin h) (φ : MulAut (F i)),
      ∀ w : Tape X, observed y.a j.val w=φ (observed a 0 w) := by
  obtain ⟨k,hk,best⟩ := champion (key B K a) (range h) (nonempty_range_iff.mpr pos.ne')
  let s := k+1
  have le : s≤h := mem_range.mp hk
  let φ := (B.label i (see a R (s+(h-1))))⁻¹
  let u := change a s φ
  have ks (t) : key B K u t=key B K a (s+t) := by
    rw [key,show u=change a s φ from rfl,see_change]
    exact sign_transport B K (full _) _
  have eq (s t) := key_iff B K pos tr full diff s t
  have unique (t l) : key B K u t=key B K u l ↔ t%h=l%h := by
    rw [ks,ks,eq]
    exact ⟨fun e => Nat.ModEq.add_left_cancel' s e,
      fun e => Nat.ModEq.add_left s (show t ≡ l [MOD h] from e)⟩
  have first (t) : ¬Prior (key B K u t) (key B K u (h-1)) := by
    have e : key B K a (s+(h-1))=key B K a k := by
      rw [eq,show s+(h-1)=k+h by unfold s; omega,Nat.add_mod_right]
    rw [ks,ks,e,key_mod B K tr full (s+t)]
    exact best _ (mem_range.mpr (Nat.mod_lt _ pos))
  have gen (t) : Full (see u R t) := by
    rw [show u=change a s φ from rfl,see_change]
    exact full_image (full _) _
  have label : B.label i (see u R (h-1))=1 := by
    rw [show u=change a s φ from rfl,see_change,B.natural (full _)]
    exact inv_mul_cancel _
  let y : Canon B K h := ⟨u,φ v,tr.follow φ s,gen,unique,first,label⟩
  refine ⟨y,⟨h-s,by unfold s; omega⟩,φ * MulAut.conj v,fun w => ?_⟩
  change observed (change a s φ) (h-s) w = _
  have follow : change a h (1 : MulAut (F i))=change a 0 (MulAut.conj v) := by
    funext t x
    rw [change,MulAut.one_apply,Nat.add_comm,tr,change,Nat.zero_add]
  have id := congrArg (fun u => observed u 0 w) follow
  simp only [changed,Nat.add_zero,MulAut.one_apply] at id
  rw [changed,Nat.add_sub_of_le le,id,MulAut.mul_apply]

end
end DFA.Stream
