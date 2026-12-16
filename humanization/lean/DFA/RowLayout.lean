import DFA.Columns

/-!
# Instructions, visibility, and the avoiding construction
-/

/-! The algebraic inputs to a merge. Index n means n+1 mixed constants,
with identity in the last slot. -/
namespace DFA.Rows
noncomputable section
open Classical Inverting Sampling Control Schedule
variable {G I X Y : Type} [Group G] {n d e : ℕ}

structure Model (G : Type) [Group G] (n d e : ℕ) where
  S : Set G
  c : ℕ → G
  last : c n=1
  law : ∀ z, Mixed.evaluate z c (n+1)=1
  keep : ∀ z ∈ S, z^(n+1)=z
  closed : ClosedTargets S
  diam : Diameter S d
  read : ReadCost G e

/-- The permitted unshifted probes. The last two alternatives contain
the extra prefixes. None of the prefixes is used at a shifted position. -/
inductive Probe (M : Model G n d e) (Z : Set (Y → G)) : (I → Y → G) → Prop
  | named (i : I) (z : Y → G) (hz : z ∈ Knobs M.S Z) : Probe M Z (single i z)
  | constant (i : I) (j : ℕ) (hj : j ≤ n) : Probe M Z (single i (fixed Y (M.c j)))
  | prefixOnly (i : I) (j : ℕ) (hj : j ≤ n) :
      Probe M Z (single i (fixed Y (product M.c j)))
  | pair (i k : I) (ne : i ≠ k) (z : Y → G) (hz : z ∈ Knobs M.S Z)
      (j : ℕ) (hj : j ≤ n) : Probe M Z (single i z * single k (fixed Y (product M.c j)))

def Offered (M : Model G n d e) (Z : Set (Y → G)) (F : (I → Y → G) → I → Y → G)
    (a : X → I → Y → G) (b : X) :=
  ∀ q, Probe M Z q → ∃ x, a x=F q * a b

variable {M : Model G n d e} {Z : Set (Y → G)} {b : X} {a : X → I → Y → G}
  {F : (I → Y → G) → I → Y → G}

lemma prod_fixed (c : ℕ → G) (n : ℕ) :
    product (fun i => fixed Y (c i)) n = fixed Y (product c n) :=
  funext fun y => product_at _ n y

lemma Offered.contains (offers : Offered M Z F a b) :
    direct F (Knobs M.S Z) (fun i => fixed Y (M.c i)) (n+1) ⊆ ratios a := by
  rintro _ ⟨_,(⟨v,z,hz,rfl⟩|⟨v,w,ne,z,hz,j,hj,rfl⟩),rfl⟩
  · obtain ⟨x,hx⟩ := offers _ (.named v z hz)
    exact ⟨x,b,by rw [hx,mul_inv_cancel_right]; rfl⟩
  obtain ⟨x,hx⟩ := offers _ (.pair v w ne z hz j (by omega))
  obtain ⟨y,hy⟩ := offers _ (.prefixOnly w j (by omega))
  refine ⟨x,y,?_⟩
  change _ = pairFactor F v w z (product (fun i => fixed Y (M.c i)) j)
  rw [hx,hy,prod_fixed,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,pairFactor]

def slotPrice (h n d : ℕ) := d * gatePrice h (n+1)

theorem Offered.name [Fintype I] (offers : Offered M Z F a b) (hf : Local F)
    (v : I) {z : Y → G} (hz : Cost (Knobs M.S Z) d z) :
    Cost (ratios a) (slotPrice (Fintype.card I) n d) (single v z) := by
  apply one_slot _ v hz
  exact fun i _ hi => (named_slot hf M.law (Nat.succ_pos _) M.keep M.closed i hi).mono offers.contains

theorem Offered.fixed [Fintype I] (offers : Offered M Z F a b) (hf : Local F)
    (hz : (1 : Y → G) ∈ Z) : Names (ratios a) (slotPrice (Fintype.card I) n d) :=
  fun v x => offers.name hf v (constant_diameter hz M.diam x)

end
end DFA.Rows

/-! Produce the hypotheses for the positive inverse merger directly
from the unshifted probes. All mixed constants have short common names,
while an initial candidate need only work at its own coordinate. -/
namespace DFA.Rows
noncomputable section
open Classical NormalWords Inverting Sampling Control Schedule
variable {G I X Y : Type} [Group G] {n d e u : ℕ}
  {M : Model G n d e} {Z : Set (Y → G)} {b : X} {a : X → I → Y → G}
  {F : (I → Y → G) → I → Y → G}

lemma val_at (a : X → I → G) (w : List X) (i : I) :
    val a w i = val (fun x => a x i) w := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [val_cons,val_cons,Pi.mul_apply,ih]

lemma signed_at (a : X → I → G) (w : Signed X) (i : I) :
    val (signs a) w i = val (signs (fun x => a x i)) w := by
  rw [val_at]
  have e : (fun t => signs a t i) = signs (fun x => a x i) := by
    funext t
    unfold signs
    split <;> rfl
  rw [e]

def cap (c : ℕ → G) (n j : ℕ) := c (min j n)

lemma Model.cap_law (M : Model G n d e) (z : Y → G) :
    Mixed.evaluate z (fun j => Control.fixed Y (cap M.c n j)) (n+1)=1 := by
  funext y
  rw [eval_coord,Pi.one_apply,← M.law (z y)]
  apply prod_agree
  intro i hi
  rw [cap,min_eq_left (by omega)]

lemma Offered.seeds (offers : Offered M Z F a b) (hf : Local F) :
    ∃ H : I → ℕ → X, ∀ i, Matches (H i) n (fun x => a x i) := by
  choose H h using fun (i : I) (j : ℕ) =>
    offers _ (.constant i (min j n) (min_le_right _ _))
  refine ⟨H,fun i => ⟨fun j => Control.fixed Y (cap M.c n j),a b i,?_,?_,M.cap_law⟩⟩
  · intro j
    dsimp only
    rw [h,Pi.mul_apply,hf.read,cap]
  · dsimp only
    rw [cap,min_self,M.last]
    rfl

lemma total_le {f : ℕ → ℕ} (h : ∀ i, f i ≤ u) (n : ℕ) : total f n ≤ (n+1)*u := by
  induction n with
  | zero => simpa [total] using h 0
  | succ n ih =>
    rw [total,Nat.succ_mul (n+1)]
    exact Nat.add_le_add ih (h _)

def constantPrice (h u : ℕ) := h*u*4

lemma Recipes [Fintype I] (names : Names (ratios a) u) (b : X) (M : Model G n d e) :
    ∃ C : Recipe X, size C n ≤ (n+1)*constantPrice (Fintype.card I) u ∧
      ∀ i, Valid (fun x => a x i) C n := by
  have name (j : ℕ) : spellsBalanced a (constantPrice (Fintype.card I) u)
      (fun _ => fixed Y (M.c j)) :=
    balanced_cost (Cost_more (assemble _ (fun i => names i (M.c j))) b)
  unfold spellsBalanced at name
  choose C len zero valC using name
  refine ⟨C,total_le len n,?_⟩
  intro i z
  have e : (fun j => val (signs (fun x => a x i)) (C j)) =
      fun j => fixed Y (M.c j) := by
    funext j
    rw [← signed_at,valC]
  rw [e]
  funext y
  rw [eval_coord,M.law,Pi.one_apply]

end
end DFA.Rows

/-! Positive inversion of all lifted letters together, followed by
an arbitrary prescribed length. The exponent is logarithmic in the
number of coordinates, independent of the response family Y. -/
namespace DFA.Rows
noncomputable section
open Classical NormalWords Inverting Sampling Control Schedule
variable {G I X Y : Type} [Group G] [Fintype I] {n d e u : ℕ}
  {M : Model G n d e} {Z : Set (Y → G)} {b : X} {a : X → I → Y → G}
  {F : (I → Y → G) → I → Y → G}

def mergePrice (h n u : ℕ) :=
  let r := (n+1)*constantPrice h u
  (n+1)*(r+r)+(n^2+2*n)+1

def invertPrice (h n u : ℕ) := mergePrice h n u ^ Nat.clog 2 h * seedSize n

theorem Offered.inverses (offers : Offered M Z F a b) (hf : Local F)
    (names : Names (ratios a) u) :
    ∃ l ≤ invertPrice (Fintype.card I) n u, ∃ P, Fixed P l ∧ Correct a P := by
  letI : Nonempty X := ⟨b⟩
  obtain ⟨H,hH⟩ := offers.seeds hf
  obtain ⟨C,le,hC⟩ := Recipes names b M
  obtain ⟨l,hl,P,hP,ok⟩ := coordinate_inverses H n C
  refine ⟨l,hl.trans ?_,P,hP,?_⟩
  · refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _)
    exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add le le)) _)
  · intro x
    funext i
    rw [val_at,Pi.inv_apply]
    exact ok _ _ (hC i) ⟨i,hH i⟩ x

def bodyPrice (h d e u : ℕ) := (h*u + h*twicePrice e u d)*4
def padPrice (h e u : ℕ) := h*(e*u)*4
def blockLimit (h n d e : ℕ) :=
  let u := slotPrice h n d
  threshold (bodyPrice h d e u) (padPrice h e u) (invertPrice h n u)

lemma threshold_mono {x y a b : ℕ} (u : x ≤ a) (v : y ≤ b) (p : ℕ) :
    threshold x y p ≤ threshold a b p :=
  Nat.add_le_add (Nat.mul_le_mul_right _ u)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ v)))

theorem positive_target {W D : I → Y → G} {f : I → ℕ → Y → G}
    (known : ∀ i y, Spells M.S d (fun j => f i j y) (W i y))
    (offers : Offered M (public d f) F a b) (hf : Local F)
    (test : Examines (ratios a) M.S D)
    {l : ℕ} (enough : blockLimit (Fintype.card I) n d e ≤ l) :
    ∃ w : List X, w.length=l ∧ val a w = W * D⁻¹ := by
  have names := offers.fixed hf (one_public _ _)
  obtain ⟨m,le,P,hm,hP⟩ := offers.inverses hf names
  have cw := assemble W (fun i => offers.name hf i (public_read known i))
  have cd := read_block M.read M.diam names test
  have cb := read_neutral M.read names b
  obtain ⟨U,lu,_,eu⟩ := balanced_cost (Cost_more (cw.mul cd.inv) b)
  obtain ⟨V,lv,hv,ev⟩ := balanced_cost cb.inv
  obtain ⟨w,len,good⟩ := exact_length hm le b V U hv l ((threshold_mono lu lv _).trans enough)
  exact ⟨w,len,(good _ _ hP ev).trans eu⟩

end
end DFA.Rows

/-! The alphabet used in the avoiding branch. Its instructions specify a
single pulse within a block of h rows. Shifted probes use the known action
on the coordinates, never the unknown row response. -/
namespace DFA.Rows
noncomputable section
open Classical Inverting Sampling Control Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}

abbrev Matrix (G Y : Type) (h : ℕ) := Fin h → Y → G

def column (q : Matrix G Y h) (y : Y) : Space G h := fun i => q i y

lemma column_single (i : Fin h) (z : Y → G) (y : Y) :
    column (single i z) y = single i (z y) := by
  funext v
  unfold column single
  split <;> rfl

def carried (i : Fin h) (t : ℕ) (β : Y → MulAut G) (z : G) : Matrix G Y h :=
  single (advance i t) (fun y => (β y).symm z)

def Acts (s : Y → MulAut (Space G h)) (t : ℕ) (i : Fin h) (β : Y → MulAut G) :=
  ∀ y q, ((s y)^t) q i = β y (q (advance i t))

inductive Legal (M : Model G n d e) (Z : Set (Y → G))
    (s : Y → MulAut (Space G h)) (m j : ℕ) : ℕ × Matrix G Y h → Prop
  | blank : Legal M Z s m j (0,1)
  | start (q : Matrix G Y h) (hq : Probe M Z q) : Legal M Z s m j (0,q)
  | moved (i : Fin h) (z : G) (hz : z ∈ M.S) (β : Y → MulAut G)
      (eq : Acts s (m*j) i β) : Legal M Z s m j (j,carried i (m*j) β z)

abbrev Instruction (M : Model G n d e) (Z : Set (Y → G))
    (s : Y → MulAut (Space G h)) (m j : ℕ) :=
  {p : ℕ × Matrix G Y h // Legal M Z s m j p}

def blank (M : Model G n d e) (Z : Set (Y → G))
    (s : Y → MulAut (Space G h)) (m j : ℕ) : Instruction M Z s m j :=
  ⟨(0,1),.blank⟩

abbrev Responses (G Y : Type) (h : ℕ) := Y → Space G h → Space G h

def reply (r : Responses G Y h) (q : Matrix G Y h) : Matrix G Y h :=
  fun i y => normalize (r y) (column q y) i

lemma reply_local {r : Responses G Y h} (ok : ∀ y, Local (normalize (r y))) :
    Local (reply r) := by
  constructor
  · funext i y
    exact congrFun (ok y).1 i
  intro i z q
  funext y
  have e : column (single i z*q) y = single i (z y)*column q y := by
    change column (single i z) y * column q y = _
    rw [column_single]
  change normalize (r y) (column _ _) i = z y * _
  rw [e,(ok y).2]
  rfl

def partialValue (s : Y → MulAut (Space G h)) (r : Responses G Y h) (m j : ℕ) :
    Matrix G Y h := fun i y => initial ((s y)^m) (r y 1) j i

def use (x : Instruction M Z s m j) (t : ℕ) (y : Y) :=
  pulse (1 : Space G h) (column x.val.2 y) x.val.1 t

def value (r : Responses G Y h) (c : Y → Space G h)
    (x : Instruction M Z s m j) : Matrix G Y h :=
  fun i y => (timed ((s y)^m) (fun t => r y (use x t y)) h * c y) i

lemma applied (r : Responses G Y h) (x : Instruction M Z s m j) (y : Y) :
    (fun t => r y (use x t y)) = pulse (r y 1) (r y (column x.val.2 y)) x.val.1 := by
  funext t
  simp only [use,pulse]
  split <;> rfl

lemma value_blank (r : Responses G Y h) (c : Y → Space G h) (i : Fin h) (y : Y) :
    value r c (blank M Z s m j) i y = (initial ((s y)^m) (r y 1) h * c y) i := by
  have e : (fun t => r y (use (blank M Z s m j) t y)) = fun _ => r y 1 := by
    funext t
    unfold use pulse
    split <;> rfl
  rw [value,e]
  rfl

end
end DFA.Rows

/-! The physical pulse instructions provide all unshifted probes and
the conjugated queries for the incomplete suffix of a schedule. -/
namespace DFA.Rows
noncomputable section
open Classical Inverting Sampling Control Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}
  {r : Responses G Y h} {c : Y → Space G h}

lemma pulse_value (r : Responses G Y h) (c : Y → Space G h)
    (x : Instruction M Z s m j) (le : x.val.1<h) (i : Fin h) (y : Y) :
    (value r c x * (value r c (blank M Z s m j))⁻¹) i y =
      MulAut.conj (initial ((s y)^m) (r y 1) x.val.1)
        ((((s y)^m)^x.val.1) (normalize (r y) (column x.val.2 y))) i := by
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,value_blank,value,applied]
  exact congrFun (lifted_pulse ((s y)^m) (r y 1) (r y (column x.val.2 y)) (c y) le) i

theorem have_probes (pos : 0<h) :
    Offered M Z (reply r) (value r c) (blank M Z s m j) := by
  intro q hq
  let x : Instruction M Z s m j := ⟨(0,q),.start q hq⟩
  refine ⟨x,?_⟩
  apply (mul_inv_eq_iff_eq_mul).mp
  funext i y
  rw [pulse_value r c x pos]
  change MulAut.conj (1 : Space G h) ((((s y)^m)^0) (normalize (r y) (column q y))) i = _
  rw [pow_zero,map_one,MulAut.one_apply,MulAut.one_apply]
  rfl

theorem have_tests (hs : ∀ y, Shifts (s y)) (hr : ∀ y, Local (normalize (r y)))
    (le : j<h) :
    Examines (ratios (value (M:=M) (Z:=Z) (s:=s) (m:=m) (j:=j) r c)) M.S
      (partialValue s r m j) := by
  intro i z hz
  choose β eq using fun y => (hs y).atTime i (m*j)
  let x : Instruction M Z s m j := ⟨(j,carried i (m*j) β z),.moved i z hz β eq⟩
  let b := blank M Z s m j
  refine ⟨_,Cost.letter (show value r c x * (value r c b)⁻¹ ∈ ratios (value r c) from
    ⟨x,b,rfl⟩),?_⟩
  funext y
  unfold b
  rw [pulse_value r c x le]
  change MulAut.conj (initial ((s y)^m) (r y 1) j)
    ((((s y)^m)^j) (normalize (r y) (column (carried i (m*j) β z) y))) i = _
  rw [← pow_mul,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,eq,carried,column_single,
    (hr y).read,MulEquiv.apply_symm_apply]
  rfl

def target (W c : Y → Space G h) (l : ℕ) : Matrix G Y h :=
  fun i y => (W y * c y ^ l) i

theorem solve_letters {l : ℕ} {f : Fin h → ℕ → Y → G} {W : Y → Space G h}
    (hs : ∀ y, Shifts (s y)) (hr : ∀ y, Local (normalize (r y))) (le : j<h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W c l i y))
    (enough : blockLimit h n d e ≤ l) :
    ∃ w : List (Instruction M (public d f) s m j), w.length=l ∧
      NormalWords.val (value r c) w=target W c l * (partialValue s r m j)⁻¹ := by
  apply positive_target known (have_probes (Nat.zero_lt_of_lt le))
    (reply_local hr) (have_tests hs hr le)
  rwa [Fintype.card_fin]

end
end DFA.Rows

/-! Flatten the word on lifted letters into actual row requests and
evaluate its time-ordered product, including the final incomplete block. -/
namespace DFA.Rows
noncomputable section
open Classical NormalWords Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}
  {r : Responses G Y h} {c : Y → Space G h}

def fill (w : List (Instruction M Z s m j)) (t : ℕ) (y : Y) : Space G h :=
  if ht : t/h < w.length then use w[t/h] (t%h) y else 1

lemma fill_inside (w : List (Instruction M Z s m j)) {i l : ℕ}
    (hi : i<w.length) (hl : l<h) (y : Y) :
    fill w (h*i+l) y = use w[i] l y := by
  have eq : (h*i+l)/h=i := by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt hl),Nat.div_eq_of_lt hl,add_zero]
  simp only [fill,eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,dif_pos hi]

lemma fill_after (w : List (Instruction M Z s m j)) (pos : 0<h) (t : ℕ) (y : Y) :
    fill w (h*w.length+t) y=1 := by
  have ge : w.length ≤ (h*w.length+t)/h := by rw [Nat.mul_add_div pos]; exact Nat.le_add_right _ _
  exact dif_neg (not_lt.mpr ge)

def actualRows (r : Responses G Y h) (w : List (Instruction M Z s m j)) (y : Y) :=
  fun t => r y (fill w t y)

lemma fill_segment (w : List (Instruction M Z s m j)) (r : Responses G Y h)
    (c : Y → Space G h) (y : Y) {i : ℕ} (hi : i<w.length) :
    letters ((s y)^m) (actualRows r w y) h (c y) i = column (value r c w[i]) y := by
  change segment _ _ _ _ * _ =
    timed ((s y)^m) (fun t => r y (use w[i] t y)) h * c y
  apply congrArg (· * c y)
  unfold segment
  apply timed_congr
  intro l hl
  rw [actualRows,fill_inside w hi hl]

lemma fill_product (w : List (Instruction M Z s m j)) (r : Responses G Y h)
    (c : Y → Space G h) (y : Y) :
    product (letters ((s y)^m) (actualRows r w y) h (c y)) w.length =
      column (val (value r c) w) y := by
  let a := fun x : Instruction M Z s m j => column (value r c x) y
  have eq : (List.range w.length).map (letters ((s y)^m) (actualRows r w y) h (c y)) =
      w.map a := by
    apply List.ext_getElem (by simp)
    intro i hi hw
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    rw [List.length_map] at hw
    exact fill_segment w r c y hw
  rw [product,eq]
  change val a w = _
  funext i
  rw [val_at,column,val_at,val_at]
  rfl

lemma fill_suffix (w : List (Instruction M Z s m j)) (r : Responses G Y h)
    (pos : 0<h) (y : Y) :
    segment ((s y)^m) (actualRows r w y) (h*w.length) j =
      initial ((s y)^m) (r y 1) j := by
  apply timed_congr
  intro t _
  rw [actualRows,fill_after w pos]

theorem flatten_result {W : Y → Space G h}
    (w : List (Instruction M Z s m j)) (pos : 0<h)
    (period : ∀ y, ((s y)^m)^h = MulAut.conj (c y))
    (good : val (value r c) w=target W c w.length * (partialValue s r m j)⁻¹)
    (y : Y) :
    timed ((s y)^m) (actualRows r w y) (h*w.length+j) = W y := by
  apply finish (period y) _ _ _ _ (initial ((s y)^m) (r y 1) j)
  · rw [fill_product,good]; rfl
  exact fill_suffix _ _ pos _

end
end DFA.Rows

/-! Verification that the implementation cannot distinguish two inputs
with the same public slots and the same shift action. In particular,
altering any of the hidden gaps can never change an instruction. -/
namespace DFA.Rows
noncomputable section
open Classical Control Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {s : Y → MulAut (Space G h)} {f : Fin h → ℕ → Y → G} {y y' : Y}

def Agree (f : Fin h → ℕ → Y → G) (d : ℕ) (y y' : Y) :=
  ∀ i t, t<d → f i t y=f i t y'

lemma Agree.same {z : Y → G} (h : Agree f d y y')
    {S : Set G} (k : z ∈ Knobs S (public d f)) : z y=z y' := by
  obtain ⟨_,w,hw,e⟩ := k
  apply e
  rcases hw with rfl|⟨i,t,lt,rfl⟩
  · rfl
  exact h i t lt

lemma column_mul (u v : Matrix G Y h) (y : Y) :
    column (u*v) y = column u y * column v y := rfl

lemma Probe.agree {q : Matrix G Y h} (ok : Probe M (public d f) q)
    (hf : Agree f d y y') : column q y = column q y' := by
  cases ok with
  | named i z hz => rw [column_single,column_single,hf.same hz]
  | constant => rw [column_single,column_single]; rfl
  | prefixOnly => rw [column_single,column_single]; rfl
  | pair i k ne z hz t le =>
    rw [column_mul,column_mul,column_single,column_single _ z,hf.same hz]
    rw [column_single,column_single]; rfl

lemma Acts.agree {t : ℕ} {i : Fin h} {β : Y → MulAut G} (ok : Acts s t i β)
    (hs : s y = s y') : β y=β y' := by
  apply MulEquiv.ext
  intro z
  have hy := ok y (fun _ => z)
  rw [hs,ok y'] at hy
  exact hy.symm

lemma Legal.agree {p : ℕ × Matrix G Y h} (ok : Legal M (public d f) s m j p)
    (hs : s y=s y') (hf : Agree f d y y') :
    column p.2 y = column p.2 y' := by
  cases ok with
  | blank => rfl
  | start _ hq => exact hq.agree hf
  | moved i z hz β eq =>
    change column (carried i (m*j) β z) y=column (carried i (m*j) β z) y'
    rw [carried,column_single,column_single,eq.agree hs]

theorem fill_agree (w : List (Instruction M (public d f) s m j)) (t : ℕ)
    (hs : s y=s y') (hf : Agree f d y y') : fill w t y=fill w t y' := by
  unfold fill
  split
  · rename_i ht
    unfold use
    rw [w[t/h].property.agree hs hf]
  rfl

end
end DFA.Rows

/-! For fixed h, use all possible public inputs and unknown local
responses as the index set Y. A single list of instructions works
simultaneously. The length of this list is forced by the physical
row count P, irrespective of P mod h. -/
namespace DFA.Rows
noncomputable section
open Classical NormalWords Schedule
variable {G Y : Type} [Group G] {h n d e m P : ℕ} {M : Model G n d e}
  {s : Y → MulAut (Space G h)} {r : Responses G Y h}
  {v : Y → Space G h} {f : Fin h → ℕ → Y → G}

def minimumRows (h n d e : ℕ) := h*blockLimit h n d e

theorem uniform_rows (pos : 0<h) (hs : ∀ y, Shifts (s y))
    (per : ∀ y, (s y)^h = MulAut.conj (v y))
    (hr : ∀ y, Local (normalize (r y))) (W : Y → Space G h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W (fun y => v y ^ m) (P/h) i y))
    (enough : minimumRows h n d e ≤ P) :
    ∃ w : List (Instruction M (public d f) s m (P%h)), w.length=P/h ∧
      (∀ y, timed ((s y)^m) (actualRows r w y) P=W y) ∧
      ∀ t y y', s y=s y' → Agree f d y y' → fill w t y=fill w t y' := by
  have le : blockLimit h n d e ≤ P/h := by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact enough
  obtain ⟨w,lw,good⟩ := solve_letters (m:=m) hs hr (Nat.mod_lt P pos) known le
  refine ⟨w,lw,?_,fun t _ _ => fill_agree w t⟩
  intro y
  have period (y) : ((s y)^m)^h = MulAut.conj (v y ^ m) := stride (per y) m
  have k := flatten_result w pos period (W:=W) (r:=r) (by rw [lw]; exact good) y
  rwa [lw,Nat.div_add_mod] at k

def SimpleRequest (M : Model G n d e) (f : Fin h → ℕ → Y → G)
    (s : Y → MulAut (Space G h)) (m j : ℕ) (q : Matrix G Y h) :=
  q=1 ∨ Probe M (public d f) q ∨
   ∃ i z, z ∈ M.S ∧ ∃ β, Acts s (m*j) i β ∧ q=carried i (m*j) β z

theorem simple_fill {j : ℕ} (w : List (Instruction M (public d f) s m j)) (t : ℕ) :
    SimpleRequest M f s m j (fun i y => fill w t y i) := by
  by_cases hi : t/h<w.length
  · let x := w[t/h]
    by_cases eq : t%h = x.val.1
    · have k : (fun i y => fill w t y i) = x.val.2 := by
        funext i y
        simp only [fill,dif_pos hi,use,pulse,show t%h = w[t/h].val.1 from eq,↓reduceIte]
        rfl
      rw [k]
      obtain ⟨p,hp⟩ := x
      cases hp with
      | blank => exact .inl rfl
      | start _ hq => exact .inr (.inl hq)
      | moved i z hz β a => exact .inr (.inr ⟨i,z,hz,β,a,rfl⟩)
    left
    funext i y
    simp only [fill,dif_pos hi,use,pulse,if_neg (show t%h ≠ w[t/h].val.1 from eq)]
    rfl
  left
  funext i y
  simp only [fill,dif_neg hi]
  rfl

end
end DFA.Rows

/-! Restrict a public instruction to a subfamily of the inputs.
This lets us erase the arbitrary response parameter from the input
data after proving the instruction does not depend on it. -/
namespace DFA.Rows
noncomputable section
open Classical
variable {G Y V : Type} [Group G] {h n d e m j : ℕ} {M : Model G n d e}
  {s : Y → MulAut (Space G h)} {f : Fin h → ℕ → Y → G}

def along (u : V → Y) (f : Fin h → ℕ → Y → G) := fun i t v => f i t (u v)
def pull (u : V → Y) (q : Matrix G Y h) : Matrix G V h := fun i v => q i (u v)

lemma pull_single (u : V → Y) (i : Fin h) (z : Y → G) :
    pull u (single i z) = single i (z ∘ u) := by
  funext k v
  unfold pull single
  split <;> rfl

lemma pull_knob {z : Y → G} {S : Set G} (hz : z ∈ Knobs S (public d f)) (u : V → Y) :
    z ∘ u ∈ Knobs S (public d (along u f)) := by
  obtain ⟨hz,w,hw,e⟩ := hz
  refine ⟨fun v => hz _,w ∘ u,?_,fun a b => e _ _⟩
  rcases hw with rfl|⟨i,t,lt,rfl⟩
  · exact .inl rfl
  exact .inr ⟨i,t,lt,rfl⟩

lemma Probe.pullback {q : Matrix G Y h} (hq : Probe M (public d f) q) (u : V → Y) :
    Probe M (public d (along u f)) (pull u q) := by
  cases hq with
  | named i z hz => rw [pull_single]; exact .named _ _ (pull_knob hz u)
  | constant i t le => rw [pull_single]; exact .constant _ t le
  | prefixOnly i t le => rw [pull_single]; exact .prefixOnly _ t le
  | pair i k ne z hz t le =>
    have e (v w : Matrix G Y h) : pull u (v*w) = pull u v * pull u w := rfl
    rw [e,pull_single,pull_single]
    exact .pair _ _ ne _ (pull_knob hz u) t le

lemma SimpleRequest.pullback {q : Matrix G Y h} (hq : SimpleRequest M f s m j q)
    (u : V → Y) : SimpleRequest M (along u f) (s ∘ u) m j (pull u q) := by
  rcases hq with rfl|hp|⟨i,z,hz,β,a,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl (hp.pullback u))
  refine .inr (.inr ⟨i,z,hz,β ∘ u,fun v => a (u v),?_⟩)
  rw [carried,pull_single]
  rfl

end
end DFA.Rows

/-! A single list of row requests, each specified by a known probe,
works against every unknown local response. All the requests are fixed
before supplying that response. -/
namespace DFA.Rows
noncomputable section
open Classical Schedule
variable {G Y : Type} [Group G] {h n d e m P : ℕ} {M : Model G n d e}
  {s : Y → MulAut (Space G h)} {v : Y → Space G h} {f : Fin h → ℕ → Y → G}

abbrev Hidden (G : Type) [Group G] (h : ℕ) :=
  {r : Space G h → Space G h // Local (normalize r)}

lemma trivial_reply : Local (normalize (id : Space G h → Space G h)) := by
  constructor
  · exact mul_inv_cancel _
  intro i z q
  simp only [normalize,id_eq,inv_one,mul_one,Pi.mul_apply,Pi.one_apply,at_self]

theorem avoiding_control (pos : 0<h) (hs : ∀ y, Shifts (s y))
    (per : ∀ y, (s y)^h = MulAut.conj (v y)) (W : Y → Space G h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W (fun y => v y ^ m) (P/h) i y))
    (enough : minimumRows h n d e ≤ P) :
    ∃ q : ℕ → Matrix G Y h, (∀ t, SimpleRequest M f s m (P%h) (q t)) ∧
      ∀ y (r : Space G h → Space G h), Local (normalize r) →
        timed ((s y)^m) (fun t => r (column (q t) y)) P=W y := by
  let H := Y × Hidden G h
  let project : H → Y := Prod.fst
  let includeY : Y → H := fun y => (y,⟨id,trivial_reply⟩)
  let r : Responses G H h := fun y => y.2.val
  have agree (y : Y) (b : Hidden G h) : Agree (along project f) d (includeY y) (y,b) :=
    fun _ _ _ => rfl
  obtain ⟨w,_,ok,same⟩ := uniform_rows (M:=M) (m:=m) (s:=s ∘ project) (v:=v ∘ project)
    (r:=r) (f:=along project f) pos (fun y => hs y.1) (fun y => per y.1)
    (fun y => y.2.property) (W ∘ project) (fun i y => known i y.1) enough
  refine ⟨fun t i y => fill w t (includeY y) i,
    fun t => (simple_fill w t).pullback includeY,?_⟩
  intro y R hR
  let b : Hidden G h := ⟨R,hR⟩
  apply Eq.trans _ (ok (y,b))
  apply timed_congr
  intro t _
  change R (fill w t (includeY y)) = R (fill w t (y,b))
  exact congrArg R (same t (includeY y) (y,b) rfl (agree y b))

theorem avoiding_rows {F : ℕ → ℕ} {N p : ℕ} (pos : 0<h)
    (hs : ∀ y, Shifts (s y)) (per : ∀ y, (s y)^h = MulAut.conj (v y))
    (avoid : ∀ i<N, ¬ h ∣ F i) (cop : h.Coprime p) (W : Y → Space G h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W (fun y => v y ^ m) (P/h) i y))
    (enough : minimumRows h n d e ≤ P) :
    ∃ q : ℕ → Matrix G Y h, (∀ t, SimpleRequest M f s m (P%h) (q t)) ∧
      ∀ y (A : Space G h) (B : ℕ → Space G h),
        timed ((s y)^m) (fun t => row (s y) p A (layout F N B) (column (q t) y)) P=W y := by
  obtain ⟨q,good,ok⟩ := avoiding_control pos hs per W known enough
  exact ⟨q,good,fun y A B => ok y _ (avoiding_layout (hs y) avoid cop A B)⟩

end
end DFA.Rows
