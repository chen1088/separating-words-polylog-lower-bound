import DFA.RowControl

/-!
# Recovering a row from its effect and controlling a layout
-/

/-! Fixed gaps are equivalent to literal programs. -/
namespace DFA.Control
noncomputable section
open Schedule
variable {Y G : Type} [Group G] {V : ℕ → Y → G} {s n m h : ℕ} {f : Y → G}

lemma prod_agree {a b : ℕ → G} (eq : ∀ i<n, a i = b i) :
    product a n = product b n := by
  have h := List.map_congr_left (l:=List.range n) fun i hi => eq i (List.mem_range.mp hi)
  rw [product,product,h]

lemma prod_join (v : ℕ → G) (n m : ℕ) :
    product v (n+m) = product v n * product (fun i => v (n+i)) m := by
  induction m with
  | zero => rw [product_zero,mul_one,Nat.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc,product_next,ih,product_next (fun i => v (n+i)),mul_assoc]

theorem Can.gaps (p : Can V s n f) :
    ∃ (a : G) (b : ℕ → G), ∀ y, f y = a * product (fun i => V (s+i) y * b i) n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,rfl⟩ := p
    refine ⟨c,fun _ => 1,fun _ => ?_⟩
    rw [product_zero,mul_one]
    rfl
  | succ n ih =>
    obtain ⟨v,c,hv,rfl⟩ := p
    obtain ⟨a,b,hb⟩ := ih hv
    let q (i : ℕ) := if i=n then c else b i
    refine ⟨a,q,fun y => ?_⟩
    have agree : product (fun i => V (s+i) y * q i) n =
        product (fun i => V (s+i) y * b i) n := by
      apply prod_agree
      intro i hi
      rw [show q i = b i from if_neg hi.ne]
    rw [Pi.mul_apply,Pi.mul_apply,hb,product_next,agree,show q n=c from if_pos rfl]
    simp only [mul_assoc]
    rfl

def Repeats (V : ℕ → Y → G) (h : ℕ) := ∀ i, V (h+i) = V i

omit [Group G] in
lemma Repeats.times (p : Repeats V h) (b i : ℕ) : V (h*b+i)=V i := by
  induction b with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (h*n),Nat.add_assoc,p,ih]

lemma Can.later (q : Can V 0 n f) (p : Repeats V h) (b : ℕ) :
    Can V (h*b) n f := by
  apply q.same
  intro i _
  rw [Nat.zero_add,p.times]

lemma at_first (V : ℕ → Y → G) (n : ℕ) : Can V 0 n (product V n) := by
  simpa only [Nat.zero_add] using plain V 0 n

def query (V : ℕ → Y → G) (i : ℕ) (z : G) :=
  MulAut.conj (product V i) (fixed Y z)

lemma inside {j : ℕ} (V : ℕ → Y → G) (le : j ≤ h) (z : G) :
    Can V 0 h (query V j z * product V h) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [query,MulAut.conj_apply,prod_join V j r,← mul_assoc _ (product V j),inv_mul_cancel_right]
  exact ((at_first V j).right z).join (by simpa using plain V j r)

end
end DFA.Control

/-! A mixed identity converts each signed query (including a free
constant) to precisely L periods of the unknown sequence. -/
namespace DFA.Control
noncomputable section
open Schedule Sampling
variable {Y G : Type} [Group G] {V : ℕ → Y → G} {n h L : ℕ} {f g : Y → G}

lemma eval_more (D : G) (c : ℕ → G) (n : ℕ) :
    Mixed.evaluate D c (n+1) = Mixed.evaluate D c n * (D*c n) := by
  exact product_next (fun i => D*c i) n

lemma eval_coord (D : Y → G) (c : ℕ → G) (n : ℕ) (y : Y) :
    Mixed.evaluate D (fun i => fixed Y (c i)) n y = Mixed.evaluate (D y) c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval_more,eval_more,Pi.mul_apply,ih]; rfl

lemma Can.periods (x : Can V 0 (h*n) f) (y : Can V 0 (h*L) g)
    (p : Repeats V h) : Can V 0 (h*(n+L)) (f*g) := by
  rw [Nat.mul_add]
  exact x.join (by simpa only [Nat.zero_add] using y.later p n)

lemma inject_query {j : ℕ} (p : Repeats V h) (le : j ≤ h) (z : G) (c : ℕ → G) (n : ℕ) :
    Can V 0 (h*(n+1)) (query V j z *
      Mixed.evaluate (product V h) (fun i => fixed Y (c i)) (n+1)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,Nat.mul_one,eval_more]
    change Can _ _ _ (_ * (1 * _))
    rw [one_mul,← mul_assoc]
    exact (inside V le z).right (c 0)
  | succ n ih =>
    rw [eval_more,← mul_assoc]
    apply ih.periods _ p
    rw [Nat.mul_one]
    exact (at_first V h).right (c _)

def oracle (V : ℕ → Y → G) (h : ℕ) : Set (Y → G) :=
  {x | ∃ i ≤ h, ∃ z, query V i z = x}

lemma constant_mem (V : ℕ → Y → G) (h : ℕ) (z : G) : fixed Y z ∈ oracle V h := by
  refine ⟨0,Nat.zero_le _,z,?_⟩
  rw [query,product_zero,map_one,MulAut.one_apply]

lemma inv_mem (a : f ∈ oracle V h) : f⁻¹ ∈ oracle V h := by
  obtain ⟨i,hi,z,rfl⟩ := a
  refine ⟨i,hi,z⁻¹,?_⟩
  rw [query,query,← map_inv]
  rfl

variable {c : ℕ → G}

theorem fixed_query (p : Repeats V h) (pos : 0<L)
    (valid : ∀ z, Mixed.evaluate z c L=1) (a : f ∈ oracle V h) :
    Can V 0 (h*L) f := by
  obtain ⟨i,hi,z,rfl⟩ := a
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have e : Mixed.evaluate (product V h) (fun j => fixed Y (c j)) (n+1) = 1 := by
    funext y
    rw [eval_coord,valid,Pi.one_apply]
  have ok := inject_query p hi z c n
  rw [e,mul_one] at ok
  exact ok

lemma identities (p : Repeats V h) (pos : 0<L) (valid : ∀ z, Mixed.evaluate z c L=1)
    (n : ℕ) : Can V 0 (h*(L*n)) 1 := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.mul_zero]; exact neutral _ _
  | succ n ih =>
    have one : (1:Y → G) ∈ oracle V h := constant_mem _ _ 1
    have q := ih.periods (fixed_query p pos valid one) p
    rwa [one_mul,← Nat.mul_succ] at q

theorem run_oracle (p : Repeats V h) (pos : 0<L) (valid : ∀ z, Mixed.evaluate z c L=1)
    (ok : Cost (oracle V h) n f) : Can V 0 (h*(L*n)) f := by
  obtain ⟨w,rfl,len,entries⟩ := ok
  induction w generalizing n with
  | nil => exact identities p pos valid n
  | cons x w ih =>
    obtain _|n := n
    · simp at len
    have mem : x ∈ oracle V h := by
      rcases entries _ List.mem_cons_self with hx|hx
      · exact hx
      simpa only [inv_inv] using inv_mem hx
    have tail := ih (Nat.le_of_succ_le_succ len) fun y hy => entries y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons,Nat.mul_succ,Nat.add_comm]
    exact (fixed_query p pos valid mem).periods tail p

end
end DFA.Control

/-! Reading an unknown prefix from free constants and its conjugation
queries. One representation for a group works on all its coordinates. -/
namespace DFA.Sampling
variable {G : Type} [Group G] {S T : Set G} {n : ℕ} {x : G}

lemma Cost.mono (h : Cost S n x) (le : S ⊆ T) : Cost T n x := by
  obtain ⟨w,e,l,a⟩ := h
  exact ⟨w,e,l,fun u hu => (a u hu).imp (@le _) (@le _)⟩

lemma Cost.pow (h : Cost S n x) (t : ℕ) : Cost S (n*t) (x^t) := by
  induction t with
  | zero => rw [pow_zero]; exact Cost.one _ _
  | succ t ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul h

end DFA.Sampling

namespace DFA.Control
noncomputable section
open Sampling Schedule Mixed
variable {Y G I : Type} [Group G] {d h n : ℕ}

def ReadCost (G : Type) [Group G] (d : ℕ) :=
  Cost (chunk (layers G) 0 2) d (fun x => x)

theorem bounded_read [Fintype G] [IsSimpleGroup G] (ha : Nonabelian G) :
    ReadCost G (productCost (Fintype.card G) (Fintype.card G)) :=
  layer_diameter ha 0 _

def onAll (u : Y → I → G) : (G → G) →* (Y → I → G) where
  toFun f y i := f (u y i)
  map_one' := rfl
  map_mul' _ _ := rfl

def ReadAll (V : ℕ → Y → G) (h d : ℕ) :=
  ∀ i ≤ h, Cost (oracle V h) d (product V i)

theorem read_all (rc : ReadCost G d) (V : ℕ → Y → I → G) (h : ℕ) : ReadAll V h d := by
  intro n le
  apply (Cost.project rc (onAll (product V n))).mono
  rintro _ ⟨g,⟨j,hj,hg⟩,rfl⟩
  obtain ⟨z,rfl⟩ := MonoidHom.mem_range.mp hg
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · have eq : onAll (product V n) (diag G (0+0) z) = fixed Y (fixed I z) := by
      funext y i
      change MulAut.conj ((_ : G)^(0+0)) z = z
      rw [Nat.zero_add,pow_zero,map_one,MulAut.one_apply]
    rw [eq]
    exact constant_mem _ _ _
  · refine ⟨n,le,fixed I z,?_⟩
    funext y i
    change product V n y i * z * (product V n y i)⁻¹ =
      MulAut.conj ((product V n y i)^(0+1)) z
    rw [Nat.zero_add,pow_one,MulAut.conj_apply]

lemma ReadAll.letter {V : ℕ → Y → G} (a : ReadAll V h d) (j : ℕ) (hj : j<h) :
    Cost (oracle V h) (d+d) (V j) := by
  have l := (a j hj.le).inv.mul (a (j+1) hj)
  rw [product_next,inv_mul_cancel_left] at l
  exact l

end
end DFA.Control

/-! Recover and cancel the hidden first copy. A bounded residual
power and a partial period are handled at the very end of the row. -/
namespace DFA.Control
noncomputable section
open Sampling Schedule
variable {Y G : Type} [Group G] {V : ℕ → Y → G} {h d L j : ℕ} {c : ℕ → G}

lemma powers (p : Repeats V h) (r : ℕ) :
    Can V 0 (h*r) ((product V h)^r) := by
  induction r with
  | zero => rw [Nat.mul_zero,pow_zero]; exact neutral _ _
  | succ r ih =>
    rw [pow_succ]
    exact ih.periods (by rw [Nat.mul_one]; exact at_first V h) p

def correction (V : ℕ → Y → G) (h j r l : ℕ) (Z : G) :=
  (V j)⁻¹ * fixed Y Z * (product V l)⁻¹ * ((product V h)^r)⁻¹

def needed (d L : ℕ) := d+d+1+d+d*L

lemma correction_cost (a : ReadAll V h d) (hj : j < h) {r l : ℕ}
    (hr : r < L) (hl : l < h) (Z : G) :
    Cost (oracle V h) (needed d L) (correction V h j r l Z) := by
  have u := (a.letter j hj).inv
  have b := u.mul (Cost.letter (constant_mem V h Z))
  have t := (b.mul (a l hl.le).inv).mul ((a h le_rfl).pow r).inv
  exact t.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left d hr.le) _)

def Cancels (V : ℕ → Y → G) (U : Y → G) (n : ℕ) (Z : G) :=
  ∃ f, Can V 0 n f ∧ U * f = fixed Y Z

lemma cancel_known (p : Repeats V h) (pos : 0<L)
    (valid : ∀ z, Mixed.evaluate z c L=1)
    (a : ReadAll V h d) (hj : j < h) {b r l : ℕ}
    (enough : needed d L ≤ b) (hr : r<L) (hl : l<h) (Z : G) :
    Cancels V (V j) (h*(L*b+r)+l) Z := by
  have q := run_oracle p pos valid ((correction_cost a hj hr hl Z).weaken enough)
  have qr := q.periods (powers p r) p
  have endBlock := (at_first V l).later p (L*b+r)
  rw [← Nat.zero_add (h*(L*b+r))] at endBlock
  refine ⟨_,qr.join endBlock,?_⟩
  rw [correction,inv_mul_cancel_right,inv_mul_cancel_right,mul_inv_cancel_left]

theorem cancel (p : Repeats V h) (pos : 0<L)
    (valid : ∀ z, Mixed.evaluate z c L=1)
    (a : ReadAll V h d) (hj : j < h) (N : ℕ) (enough : h*L*needed d L ≤ N) (Z : G) :
    Cancels V (V j) N Z := by
  have hp : 0<h := Nat.zero_lt_of_lt hj
  have hb : needed d L ≤ N/h/L := by
    rw [Nat.le_div_iff_mul_le pos,Nat.le_div_iff_mul_le hp]
    rwa [Nat.mul_comm (needed _ _),Nat.mul_comm _ h,← Nat.mul_assoc]
  have ok := cancel_known p pos valid a hj hb (Nat.mod_lt (N/h) pos) (Nat.mod_lt N hp) Z
  rwa [Nat.div_add_mod,Nat.div_add_mod] at ok

lemma Cancels.adjust {W : ℕ → Y → G} {U : Y → G} {n : ℕ} {Z : G}
    (k : Cancels V U n Z)
    (eq : ∀ i<n, ∃ a : G, V i = fixed Y a * W i * (fixed Y a)⁻¹) :
    Cancels W U n Z := by
  obtain ⟨f,h,e⟩ := k
  exact ⟨f,h.adjust (by simpa only [Nat.zero_add]),e⟩

theorem Cancels.physical {U : Y → G} {n : ℕ} {Z : G} (k : Cancels V U n Z) :
    ∃ (a : G) (b : ℕ → G), ∀ y, U y * a * product (fun i => V i y * b i) n = Z := by
  obtain ⟨f,h,e⟩ := k
  obtain ⟨a,b,hb⟩ := h.gaps
  refine ⟨a,b,fun y => ?_⟩
  have ok := congrFun e y
  rw [Pi.mul_apply,hb] at ok
  simp only [Nat.zero_add] at ok
  rw [mul_assoc]
  exact ok

end
end DFA.Control

/-! Passing between the actual offsets and their periodic residues.
The resulting row has one fixed list of gap values working for every U. -/
namespace DFA.Control
noncomputable section
open Schedule
variable {G : Type} [Group G] {σ : MulAut G} {h : ℕ} {a : G}

def Recurs (F : ℕ → ℕ) (h : ℕ) :=
  (∀ i, F (h+i) % h = F i % h) ∧ ∃ j<h, h ∣ F j

def actual (σ : MulAut G) (F : ℕ → ℕ) (p i : ℕ) := fun u => (σ^(p*F i)) u
def residual (σ : MulAut G) (F : ℕ → ℕ) (p h i : ℕ) :=
  fun u => (σ^(p*(F i%h))) u

lemma splitOffset (p f h : ℕ) : p*f = h*(p*(f/h)) + p*(f%h) := by
  calc
    _ = p * (h*(f/h)+f%h) := by rw [Nat.div_add_mod]
    _ = _ := by ring

lemma conjugated (e : σ^h = MulAut.conj a) (F : ℕ → ℕ) (p i : ℕ) :
    ∃ b : G, residual σ F p h i =
      fixed G b * actual σ F p i * (fixed G b)⁻¹ := by
  let b := a^(p*(F i/h))
  refine ⟨b⁻¹,?_⟩
  funext u
  change (σ^(p*(F i%h))) u = b⁻¹ * (σ^(p*F i)) u * (b⁻¹)⁻¹
  rw [splitOffset p (F i) h,pow_add,MulAut.mul_apply,period_pow e,MulAut.conj_apply]
  change _ = b⁻¹ * (b * _ * b⁻¹) * (b⁻¹)⁻¹
  rw [inv_inv,mul_assoc b,inv_mul_cancel_left,inv_mul_cancel_right]

variable {I : Type} {s : MulAut (I → G)} {v : I → G} {F : ℕ → ℕ} {L d : ℕ} {c : ℕ → G}

theorem row_request (e : s^h = MulAut.conj v) (recurs : Recurs F h)
    (pos : 0<L) (valid : ∀ z, Mixed.evaluate z c L=1) (rc : ReadCost G d)
    (p N : ℕ) (enough : h*L*needed d L ≤ N) (Z : I → G) :
    ∃ (A : I → G) (B : ℕ → I → G), ∀ U : I → G,
      U*A * product (fun i => (s^(p*F i)) U * B i) N = Z := by
  obtain ⟨rep,j,hj,hz⟩ := recurs
  let V := residual s F p h
  have step : Repeats V h := by
    intro i
    unfold V residual
    rw [rep]
  have at_j : V j = (fun u => u) := by
    unfold V residual
    rw [Nat.dvd_iff_mod_eq_zero.mp hz,Nat.mul_zero,pow_zero]
    rfl
  have mixed (z : I → G) : Mixed.evaluate z (fun i => fixed I (c i)) L = 1 := by
    funext i
    rw [eval_coord,valid,Pi.one_apply]
  have ok := cancel step pos mixed (read_all rc V h) hj N enough Z
  rw [at_j] at ok
  have out := ok.adjust (W:=actual s F p) fun i _ => conjugated e F p i
  exact out.physical

end
end DFA.Control

/-! One physical list of offsets for the two branches. In the recurring
branch all rows can be made to realize one common root, with a single
list of gaps, even if the unknown first copy differs from row to row.
In the avoiding branch the response is local for any such gaps. -/
namespace DFA.Rows
noncomputable section
open Schedule Control Mixed Sampling
variable {G : Type} [Group G] {h P : ℕ} {s : MulAut (Space G h)} {v : Space G h}
  {F : ℕ → ℕ} {N d L : ℕ} {c : ℕ → G}

def layout (F : ℕ → ℕ) (N : ℕ) (B : ℕ → G) := (List.range N).map (fun i => (F i,B i))

lemma layout_value (p : ℕ) (A : Space G h) (B : ℕ → Space G h) (U : Space G h) :
    row s p A (layout F N B) U = U * A * product (fun i => (s^(p*F i)) U * B i) N := by
  simp only [row,tail,layout,List.map_map,Function.comp_def,product]

theorem avoiding_layout (hs : Shifts s) (avoid : ∀ i<N, ¬ h ∣ F i)
    {p : ℕ} (cop : h.Coprime p) (A : Space G h) (B : ℕ → Space G h) :
    Local (normalize (row s p A (layout F N B))) := by
  apply row_local hs cop
  rintro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact avoid i (List.mem_range.mp hi)

variable [Fintype G]

theorem recurring_layout (e : s^h = MulAut.conj v) (recurs : Recurs F h)
    (pos : 0<L) (valid : ∀ z, Mixed.evaluate z c L=1) (rc : ReadCost G d)
    (hp : h.Coprime P) (gp : (Fintype.card G).Coprime P)
    (p m : ℕ) (enough : h*L*needed d L ≤ N) (W : Space G h) :
    ∃ (A : Space G h) (B : ℕ → Space G h), ∀ U : ℕ → Space G h,
      timed (s^m) (fun i => row s p A (layout F N B) (U i)) P = W := by
  obtain ⟨j,hj,_⟩ := recurs.2
  have ph := Nat.zero_lt_of_lt hj
  obtain ⟨l,hl⟩ := common_row e m ph hp gp
  obtain ⟨A,B,hab⟩ := row_request e recurs pos valid rc p N enough (shortRoot (s^m) W (v^m) h P l)
  refine ⟨A,B,fun U => ?_⟩
  apply Eq.trans _ (hl W)
  apply timed_congr
  intro i _
  rw [layout_value,hab]

def pulses (h K : ℕ) := h*(duration K+1) * needed (productCost K K) (duration K+1)

theorem bounded_rows [IsSimpleGroup G] (ha : Nonabelian G)
    (e : s^h = MulAut.conj v) (recurs : Recurs F h)
    (hp : h.Coprime P) (gp : (Fintype.card G).Coprime P)
    (p m : ℕ) (enough : pulses h (Fintype.card G) ≤ N) (W : Space G h) :
    ∃ (A : Space G h) (B : ℕ → Space G h), ∀ U : ℕ → Space G h,
      timed (s^m) (fun i => row s p A (layout F N B) (U i)) P = W := by
  obtain ⟨c,_,ok⟩ := bounded_mixed le_rfl ha (duration (Fintype.card G)+1) (Nat.lt_succ_self _)
  exact recurring_layout e recurs (Nat.succ_pos _) ok (bounded_read ha) hp gp p m enough W

end
end DFA.Rows
