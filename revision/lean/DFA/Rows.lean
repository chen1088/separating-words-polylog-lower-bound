import DFA.Recurrence
import DFA.Avoidance
import DFA.Grid

/-!
# Reading replies and completing a row
-/

/-! The length for conjugator recovery is linear in the cost
of supplying the letters, over any alphabet. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

theorem Context.read_from [Fact Linear.TwoClasses] {S : Set (∀ i, G i)} (ctx : Context A r c)
    (given : ∀ x, Cost S t (A x)) (query : ∀ x, Cost S t (z*A x*z⁻¹)) :
    Cost S (allowance r (readCost c)*t) z := by
  apply (ctx.recover.cost.project (substitute z)).bind
  rintro _ ⟨_,⟨⟨x,b⟩,rfl⟩,rfl⟩
  cases b
  · exact given x
  exact query x

end
end DFA.Uniform

/-! Two applications of the universal conjugator read, to the
base block and to the incomplete final block. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}
open Inverting

lemma See.lifted [Fact Linear.TwoClasses] (w : D.See a W) (cap : a+1≤b) (l : ℕ) :
    Cost (ratios (D.lifted b l)) (directFee h r c) (D.showTo W) := by
  apply (w.direct cap).mono
  rintro _ ⟨q,rfl⟩
  let t : Fin h := ⟨0,D.pos⟩
  refine ⟨D.changeOne t.val q,D.defaultBlock b,?_⟩
  rw [changed]
  change D.probeMap l 0 _=_
  have e : D.beforeRow l 0=1 := rfl
  rw [probeMap,MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,e,map_one]
  funext k
  change (D.spin k.1 ^ (l*0)) (D.view k.1 k.2.1 (D.reply b q)) k.2.2 = D.reply b q k
  rw [Nat.mul_zero,pow_zero,MulAut.one_apply]
  rfl

lemma moved_probe [Fact Linear.TwoClasses] (D : Band r c h m) (l : ℕ) (t : Fin h) (cap : 4≤b)
    (x : D.X) :
    Cost (ratios (D.lifted b l)) (directFee h r c)
      (D.beforeRow l t.val*D.public x*(D.beforeRow l t.val)⁻¹) := by
  have s := (D.window cap x (l*t.val)).2.project (D.probeMap l t.val)
  have e : D.probeMap l t.val (D.showTo (D.undo (l*t.val) (D.constant (D.A x))))=
      D.beforeRow l t.val*D.public x*(D.beforeRow l t.val)⁻¹ := by
    rw [probeMap,MonoidHom.comp_apply,slide_undo]
    rfl
  rw [e] at s
  apply s.mono
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  exact ⟨_,_,D.changed l t q⟩

def readingFee (h r c : ℕ) := allowance r (readCost c)*directFee h r c

lemma public_cheap [Fact Linear.TwoClasses] (D : Band r c h m) (l : ℕ) (cap : 4≤b) (x : D.X) :
    Cost (ratios (D.lifted b l)) (directFee h r c) (D.public x) :=
  (See.const (D:=D) (Cheap.letter x)).lifted (by omega) _

lemma read_before [Fact Linear.TwoClasses] (D : Band r c h m) (l : ℕ) (t : Fin h) (cap : 4≤b) :
    Cost (ratios (D.lifted b l)) (readingFee h r c) (D.beforeRow l t.val) :=
  D.public_context.read_from (D.public_cheap l cap) (D.moved_probe l t cap)

lemma read_base [Fact Linear.TwoClasses] (D : Band r c h m) (l : ℕ) (cap : 4≤b) :
    Cost (balancedPairs (D.lifted b l) (D.defaultBlock b))
      (readingFee h r c) (D.lifted b l (D.defaultBlock b)) :=
  D.public_context.read_from
    (fun x => Cost_more (D.public_cheap l cap x) _) (fun x => Cost_base (D.public_cheap l cap x) _)

end
end DFA.Uniform.Band

/-! On the order-m class, every lifted letter has the same
inverse length m-1. Only the base needs a balanced spelling. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}
open Inverting

def reserve (h m r c : ℕ) :=
  threshold ((directFee h r c+readingFee h r c)*4) (readingFee h r c*4) m

theorem See.blocks [Fact Linear.TwoClasses] (w : D.See a W) (t : Fin h) (cap : a+1≤b) (min : 4≤b)
    (l n : ℕ) (enough : reserve h m r c ≤ n) :
    ∃ u : List (D.Block b), u.length=n ∧
      val (D.lifted b l) u = D.showTo W*(D.beforeRow l t.val)⁻¹ := by
  let T (x : D.Block b) := List.replicate (m-1) x
  have k : Fixed T (m-1) := fun _ => List.length_replicate
  have ok : Correct (D.lifted b l) T := by
    intro q
    simpa [T,val] using minus_power D.live (D.field_exponent (D.lifted b l q))
  have s := (w.lifted cap l).mul (D.read_before l t min).inv
  obtain ⟨U,lu,_,eu⟩ := balanced_cost (Cost_more s (D.defaultBlock b))
  obtain ⟨V,lv,hv,ev⟩ := balanced_cost (D.read_base l min).inv
  obtain ⟨u,len,e⟩ := exact_length k (Nat.sub_le m 1) (D.defaultBlock b) V U hv n
    ((threshold_mono lu lv _).trans enough)
  exact ⟨u,len,(e _ _ ok ev).trans eu⟩

lemma See.want (w : D.See a W) (l n : ℕ) :
    D.See (a+3) (W*(D.shifted l)^n) := by
  have first : D.See 0 (D.constant D.v) := See.const D.known
  exact (w.mul ((first.pow l).pow n)).mono (by omega)

end
end DFA.Uniform.Band

/-! A lifted word unpacks into legal row requests. Every
unused row in the suffix uses the idle question. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

def unpack (u : List (D.Block b)) (t : ℕ) : D.Legal b :=
  if e : t/h<u.length then u[t/h] (t%h) else D.idle b

lemma unpack_inside (u : List (D.Block b)) {j t : ℕ} (lt : j<u.length)
    (sub : t<h) : unpack u (h*j+t) = u[j] t := by
  have d : (h*j+t)/h=j := by
    rw [Nat.mul_add_div D.pos,Nat.div_eq_of_lt sub,add_zero]
  unfold unpack
  generalize (h*j+t)/h=e at d ⊢
  subst e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt sub,dif_pos lt]

lemma unpack_after (u : List (D.Block b)) (t : ℕ) :
    unpack u (h*u.length+t) = D.idle b := by
  have ge : u.length ≤ (h*u.length+t)/h := by rw [Nat.mul_add_div D.pos]; exact Nat.le_add_right _ _
  exact dif_neg (not_lt.mpr ge)

def answers (u : List (D.Block b)) (i : D.I) (R : Hidden (D.G i) h) :=
  fun t => R.val ((unpack u t).val i)

lemma unpack_block (u : List (D.Block b)) (i : D.I) (R : Hidden (D.G i) h)
    (l : ℕ) {j : ℕ} (lt : j<u.length) :
    letters (D.spin i^l) (answers u i R) h (D.shifted l i) j =
      D.view i R (D.lifted b l u[j]) := by
  rw [Schedule.letters,D.view_lifted]
  apply congrArg (· * D.shifted l i)
  apply timed_congr
  intro t ht
  rw [answers,unpack_inside u lt ht]

lemma unpack_product (u : List (D.Block b)) (i : D.I) (R : Hidden (D.G i) h)
    (l : ℕ) :
    product (letters (D.spin i^l) (answers u i R) h (D.shifted l i)) u.length =
      D.view i R (val (D.lifted b l) u) := by
  rw [transport,product,val]
  apply congrArg List.prod
  apply List.ext_getElem (by simp)
  intro j _ lt
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  rw [List.length_map] at lt
  exact unpack_block u i R l lt

theorem unpack_result {j : ℕ} (u : List (D.Block b))
    (ok : val (D.lifted b l) u = D.showTo (W*(D.shifted l)^u.length)*(D.beforeRow l j)⁻¹)
    (i : D.I) (R : Hidden (D.G i) h) :
    timed (D.spin i^l) (answers u i R) (h*u.length+j)=W i := by
  apply finish (D.shifted_period i l) _ _ _ _ (Schedule.initial (D.spin i^l) (R.val 1) j)
  · rw [unpack_product,ok,map_mul,map_inv,view_show,Pi.mul_apply,Pi.pow_apply]
    rfl
  apply timed_congr
  intro t _
  rw [answers,unpack_after]
  rfl

end
end DFA.Uniform.Band

/-! A single list of requests works against all hidden replies
on the avoiding branch, without consulting their tables. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

def Right (D : Band r c h m) (W : D.Result) (Q : ℕ → D.Result)
    (F : ℕ → ℕ) (p N l P : ℕ) :=
  ∀ i (U : Space (D.G i) h) (B : ℕ → Space (D.G i) h),
    timed (D.spin i^l) (fun t => row (D.spin i) p U (layout F N B) (Q t i)) P=W i

theorem See.uniform [Fact Linear.TwoClasses] (w : D.See a W) (room : h*reserve h m r c≤P) (l : ℕ) :
    ∃ Q : ℕ → D.Result, (∀ j, D.See (a+4) (Q j)) ∧
      ∀ i (R : Hidden (D.G i) h),
        timed (D.spin i^l) (fun t => R.val (Q t i)) P=W i := by
  let j : Fin h := ⟨P%h,Nat.mod_lt _ D.pos⟩
  have small : reserve h m r c≤P/h :=
    (Nat.le_div_iff_mul_le D.pos).mpr (by rw [Nat.mul_comm]; exact room)
  obtain ⟨u,len,e⟩ := (w.want l (P/h)).blocks j (b:=a+4) le_rfl (by omega) l (P/h) small
  refine ⟨fun t => (unpack u t).val,fun t => (unpack u t).property,?_⟩
  intro i R
  have ok := unpack_result (W:=W) (l:=l) (j:=P%h) u (by rw [len]; exact e) i R
  rw [len,Nat.div_add_mod] at ok
  exact ok

theorem See.right [Fact Linear.TwoClasses] (w : D.See a W) (room : h*reserve h m r c≤P)
    (avoid : ∀ j<N, ¬h ∣ F j) (cop : h.Coprime p) (l : ℕ) :
    ∃ Q, (∀ j, D.See (a+12) (Q j)) ∧ D.Right W Q F p N l P := by
  obtain ⟨Q,k,works⟩ := w.uniform room l
  refine ⟨Q,fun t => (k t).mono (by omega),?_⟩
  intro i U B
  exact works i ⟨_,avoiding_layout (rotate_shift D.pos (D.v i)) avoid cop U B⟩

end
end DFA.Uniform.Band

/-! Pulse count and row count for one split, uniform in all
phase counts and all guessed exponents. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}
open Splitting Inverting

def pulseRate (c : ℕ) := readCost c+6
def rowRate (c : ℕ) := isolateFee (c+1)+readCost c+20

lemma pulse_price {s : ℕ} (le : s≤r) (hp : h≤2^r) (mp : m≤2^r) (c : ℕ) :
    pulseCount r c*(2^s*h*m) ≤ allowance r (pulseRate c) :=
  ((((fee r (readCost c)).times 3).mul
    (raise (((Upper.initial (Nat.pow_le_pow_right (by decide : 0<2) le)).mul (Upper.initial hp)).mul (Upper.initial mp)))).mono (by unfold pulseRate; omega)).out

lemma row_price (hp : h≤2^r) (mp : m≤2^r) (c : ℕ) :
    h*reserve h m r c ≤ allowance r (rowRate c) := by
  have a := raise (Upper.initial hp)
  have b := raise (Upper.initial mp)
  have u := a.mul (fee r (isolateFee (c+1)))
  have v := (fee r (readCost c)).mul u
  have left := ((u.add v).right 4).mul b.plus
  have right := b.mul (((v.right 4).mul b.plus).plus)
  exact ((a.mul (left.add right)).mono (by unfold rowRate; omega)).out

def rowCap (r c : ℕ) := 2*(rowRate c*(scale r+1))+5

theorem row_prime (r c : ℕ) :
    ∃ P, P≤2^rowCap r c ∧ allowance r (rowRate c)≤P ∧
      ∀ i, 0 < i → i ≤ 2^r → i.Coprime P := by
  obtain ⟨P,f,g,s⟩ := large_prime (s:=rowRate c*(scale r+1)) (le_refl (allowance r (rowRate c)))
  refine ⟨P,s,g.le,?_⟩
  intro i pos small
  have le : 2^r≤allowance r (rowRate c) :=
    (raise (Upper.initial (le_refl (2^r)))).mono (show 1≤rowRate c by unfold rowRate; omega) |>.out
  exact (f.coprime_iff_not_dvd.mpr (fun k =>
    not_le_of_gt g (((Nat.le_of_dvd pos k).trans small).trans le))).symm

end
end DFA.Uniform.Band
