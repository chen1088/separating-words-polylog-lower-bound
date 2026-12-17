import DFA.RowLayout

/-!
# Merging three inverse trials in the natural action

Each input position needs one good trial. The same trial need not work
at the other positions. All signed coefficient names still use the
primary probes. The new letters supply just the three starting trials.
-/
namespace DFA.Rows
noncomputable section
open Classical NormalWords Inverting Sampling Control Schedule
variable {G I X Y : Type} [Group G] [Fintype I] {n d e u : ℕ}
  {M : Model G n d e} {Z : Set (Y → G)} {b : X} {a : X → I → Y → G}
  {F : (I → Y → G) → I → Y → G}

def ThreeTrials (a : X → I → Y → G) (n : ℕ) :=
  ∃ H : Fin 3 → ℕ → X, ∀ i, ∃ t, Matches (H t) n (fun x => a x i)

def colorPrice (h n u : ℕ) := mergePrice h n u ^ 2 * seedSize n

theorem color_inverses (names : Names (ratios a) u) (b : X) (M : Model G n d e)
    (trials : ThreeTrials a n) :
    ∃ l ≤ colorPrice (Fintype.card I) n u, ∃ P, Fixed P l ∧ Correct a P := by
  letI : Nonempty X := ⟨b⟩
  obtain ⟨H,hH⟩ := trials
  obtain ⟨C,le,hC⟩ := Recipes names b M
  obtain ⟨l,hl,P,hP,ok⟩ := coordinate_inverses H n C
  have count : Nat.clog 2 3=2 := by
    apply le_antisymm ((Nat.le_pow_iff_clog_le (by decide)).mp (by decide))
    have lo : ¬ Nat.clog 2 3 ≤ 1 := by rw [← Nat.le_pow_iff_clog_le (by decide)]; decide
    omega
  rw [Fintype.card_fin,count] at hl
  refine ⟨l,hl.trans ?_,P,hP,?_⟩
  · refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _)
    exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add le le)) _)
  · intro x
    funext i
    rw [val_at,Pi.inv_apply]
    exact ok _ _ (hC i) (hH i) x

def colorLimit (h n d e : ℕ) :=
  let u := slotPrice h n d
  threshold (bodyPrice h d e u) (padPrice h e u) (colorPrice h n u)

theorem color_target {W D : I → Y → G} {f : I → ℕ → Y → G}
    (known : ∀ i y, Spells M.S d (fun j => f i j y) (W i y))
    (offers : Offered M (public d f) F a b) (hf : Local F)
    (test : Examines (ratios a) M.S D) (trials : ThreeTrials a n)
    {l : ℕ} (enough : colorLimit (Fintype.card I) n d e ≤ l) :
    ∃ w : List X, w.length=l ∧ val a w = W * D⁻¹ := by
  have names := offers.fixed hf (one_public _ _)
  obtain ⟨m,le,P,hm,hP⟩ := color_inverses names b M trials
  have cw := assemble W (fun i => offers.name hf i (public_read known i))
  have cd := read_block M.read M.diam names test
  have cb := read_neutral M.read names b
  obtain ⟨U,lu,_,eu⟩ := balanced_cost (Cost_more (cw.mul cd.inv) b)
  obtain ⟨V,lv,hv,ev⟩ := balanced_cost cb.inv
  obtain ⟨w,len,good⟩ := exact_length hm le b V U hv l ((threshold_mono lu lv _).trans enough)
  exact ⟨w,len,(good _ _ hP ev).trans eu⟩

end
end DFA.Rows

namespace DFA.Rows.Color
noncomputable section
open Classical NormalWords Inverting Sampling Control Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}
  {c : Y → Space G h}

abbrev Code (G : Type) := Fin 3 × G
abbrev Response (G : Type) (h : ℕ) := Space G h → Option (Code G) → Space G h
abbrev Extended (M : Model G n d e) (Z : Set (Y → G))
    (s : Y → MulAut (Space G h)) (m j : ℕ) :=
  Instruction M Z s m j ⊕ Code G

def base (r : Y → Response G h) : Responses G Y h := fun y q => r y q none

def Shadowed (r : Response G h) (χ : Fin h → Fin 3) :=
  ∀ i, ∃ θ : MulAut G, ∀ z : G, r 1 (some (χ i,z)) i=θ z * r 1 none i

def plain : Extended M Z s m j → Instruction M Z s m j
  | .inl x => x
  | .inr _ => blank _ _ _ _ _

def call : Extended M Z s m j → ℕ → Option (Code G)
  | .inl _, _ => none
  | .inr k, t => if t=0 then some k else none

def runLetter (r : Y → Response G h) (x : Extended M Z s m j) (t : ℕ) (y : Y) :=
  r y (use (plain x) t y) (call x t)

def symbol (r : Y → Response G h) (c : Y → Space G h) (x : Extended M Z s m j) :
    Matrix G Y h :=
  fun i y => (timed ((s y)^m) (fun t => runLetter r x t y) h * c y) i

variable {r : Y → Response G h} {χ : Fin h → Fin 3}

lemma symbol_old (r : Y → Response G h) (c : Y → Space G h)
    (x : Instruction M Z s m j) : symbol r c (.inl x)= value (base r) c x := rfl

lemma offered (pos : 0<h) :
    Offered M Z (reply (base r)) (symbol r c) (Sum.inl (blank M Z s m j)) := by
  intro q hq
  obtain ⟨x,hx⟩ := have_probes (M:=M) (Z:=Z) (s:=s) (m:=m) (j:=j)
    (r:=base r) (c:=c) pos q hq
  exact ⟨Sum.inl x,hx⟩

lemma examines (hs : ∀ y, Shifts (s y)) (hr : ∀ y, Local (normalize (base r y))) (le : j<h) :
    Examines (ratios (symbol (M:=M) (Z:=Z) (s:=s) (m:=m) (j:=j) r c))
      M.S (partialValue s (base r) m j) := by
  intro i z hz
  obtain ⟨w,a,k⟩ := have_tests (M:=M) (Z:=Z) (m:=m) (c:=c) hs hr le i z hz
  refine ⟨w,a.mono ?_,k⟩
  rintro _ ⟨x,y,rfl⟩
  exact ⟨Sum.inl x,Sum.inl y,rfl⟩

lemma colored (pos : 0<h) (k : Code G) (i : Fin h) (y : Y) :
    symbol (M:=M) (Z:=Z) (s:=s) (m:=m) (j:=j) r c (.inr k) i y =
    (r y 1 (some k)*(r y 1 none)⁻¹) i * (initial ((s y)^m) (r y 1 none) h * c y) i := by
  let x := (Sum.inr k : Extended M Z s m j)
  have e : (fun t => runLetter r x t y) = pulse (r y 1 none) (r y 1 (some k)) 0 := by
    funext t
    by_cases ht : t=0 <;> simp [runLetter,x,call,plain,use,pulse,ht,blank,column]
    rfl
  apply (mul_inv_eq_iff_eq_mul).mp
  rw [symbol,e,← Pi.inv_apply,← Pi.mul_apply,lifted_pulse _ _ _ _ pos]
  rw [pow_zero,MulAut.one_apply]
  change (MulAut.conj (1 : Space G h) _) _=_
  rw [map_one,MulAut.one_apply]

end
end DFA.Rows.Color


namespace DFA.Rows.Color
noncomputable section
open Classical NormalWords Inverting Sampling Control Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}
  {c : Y → Space G h} {r : Y → Response G h} {χ : Fin h → Fin 3}

lemma moved_law (M : Model G n d e) (θ : MulAut G) (z : G) :
    Mixed.evaluate z (fun l => θ (cap M.c n l)) (n+1) = 1 := by
  obtain ⟨x,rfl⟩ := θ.surjective z
  have law : Mixed.evaluate x (cap M.c n) (n+1)=1 := by
    rw [← M.law x]
    apply prod_agree
    intro i hi
    rw [cap,min_eq_left (by omega)]
  have b := congrArg θ law
  simpa only [Mixed.evaluate,map_list_prod,List.map_map,Function.comp_def,map_mul,map_one] using b

theorem three (pos : 0<h) (good : ∀ y, Shadowed (r y) χ) :
    ThreeTrials (symbol (M:=M) (Z:=Z) (s:=s) (m:=m) (j:=j) r c) n := by
  refine ⟨fun t l => Sum.inr (t,cap M.c n l),?_⟩
  intro i
  choose θ eq using fun y => good y i
  refine ⟨χ i,fun l y => θ y (cap M.c n l),
    fun y => (initial ((s y)^m) (r y 1 none) h * c y) i,?_,?_,?_⟩
  · intro l
    funext y
    simp only [colored pos,Pi.mul_apply,Pi.inv_apply,eq,mul_inv_cancel_right]
  · funext y
    simp only [cap,min_self,M.last,map_one,Pi.one_apply]
  intro z
  funext y
  change product (fun l y => z y * θ y (cap M.c n l)) (n+1) y = 1
  rw [product_at]
  exact moved_law M (θ y) (z y)

theorem solve {l : ℕ} {f : Fin h → ℕ → Y → G} {W : Y → Space G h}
    (hs : ∀ y, Shifts (s y)) (hr : ∀ y, Local (normalize (base r y))) (le : j<h)
    (extra : ∀ y, Shadowed (r y) χ)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W c l i y))
    (enough : colorLimit h n d e ≤ l) :
    ∃ w : List (Extended M (public d f) s m j), w.length=l ∧
      val (symbol r c) w=target W c l * (partialValue s (base r) m j)⁻¹ := by
  have pos := Nat.zero_lt_of_lt le
  apply color_target known (offered pos) (reply_local hr) (examines hs hr le) (three pos extra)
  rwa [Fintype.card_fin]

end
end DFA.Rows.Color
