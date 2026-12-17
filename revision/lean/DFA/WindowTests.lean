import DFA.Sheets
import DFA.Windows

/-!
# Pointwise tests, return conjugations, and local words
-/

/-! Identifying one phase, period and exponent from a forward
list of windows. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)

abbrev Focus (R b c : ℕ) := Σ t : Label R b c, Fin t.1.val

structure Point (c : ℕ) where
  h : Phase R c
  m : Guess b
  y : D.Normalized h.val m
  j : Fin h.val

variable {D}
namespace Point
variable (p : D.Point c)

def focus : Focus R b c := ⟨⟨p.h,p.m⟩,p.j⟩

def window (k : ℕ) := see p.y.a R (p.j.val+k)
def atKey (k : ℕ) := D.key p.y.a (p.j.val+k)

lemma pos : 0<p.h.val := (candidate.mp p.h.property).1
lemma small : p.h.val≤R := (candidate.mp p.h.property).2.1

lemma atKey_eq (k : ℕ) : p.atKey 0 = p.atKey k ↔ p.h.val ∣ k := by
  rw [atKey,atKey,p.y.exactly,eq_comm,← Nat.modEq_zero_iff_dvd]
  exact ⟨Nat.ModEq.add_left_cancel' _,Nat.ModEq.add_left _⟩

def periodTest (h : Phase R c) :=
  p.atKey 0=p.atKey h.val ∧ ∀ t : Fin (h.val-1), p.atKey 0≠p.atKey (t.val+1)

def wins (h : Phase R c) (j : Fin h.val) :=
  ∀ t : Fin h.val, ¬Prior (p.atKey t.val) (p.atKey (h.val-1-j.val))

def isAt (h : Phase R c) (j : Fin h.val) := p.h=h ∧ p.j.val=j.val

lemma period_iff (h : Phase R c) : p.periodTest h ↔ p.h=h := by
  have hp := p.pos
  have hp' := (candidate.mp h.property).1
  constructor
  · rintro ⟨ok,no⟩
    have le := Nat.le_of_dvd hp' ((p.atKey_eq _).mp ok)
    apply Subtype.ext
    apply le_antisymm le
    by_contra! lt
    apply no ⟨p.h.val-1,by omega⟩
    rw [atKey_eq]
    exact (by simp only [Nat.sub_add_cancel hp,dvd_refl])
  rintro rfl
  refine ⟨(p.atKey_eq _).mpr dvd_rfl,fun t e => ?_⟩
  have l := Nat.le_of_dvd (Nat.succ_pos _) ((p.atKey_eq _).mp e)
  omega

lemma wins_iff (j : Fin p.h.val) : p.wins p.h j ↔ p.j.val=j.val := by
  let k := p.h.val-1-p.j.val
  have endK : p.j.val+k=p.h.val-1 := by unfold k; omega
  have win(t) : ¬ Prior (p.atKey t) (p.atKey k) := by
    rw [atKey,atKey,endK]
    exact p.y.least _
  constructor
  · intro w
    let l := p.h.val-1-j.val
    have eq : p.atKey l=p.atKey k := agree (win l) (w ⟨k,by unfold k; omega⟩)
    rw [atKey,atKey,p.y.exactly] at eq
    have same := (Nat.ModEq.add_left_cancel' p.j.val eq).eq_of_lt_of_lt
      (by unfold l; omega : l<p.h.val) (by unfold k; omega : k<p.h.val)
    unfold k l at same
    omega
  intro e
  have eq : p.j=j := Fin.ext e
  subst j
  exact fun t => win t.val

lemma located (h : Phase R c) (j : Fin h.val) :
    p.isAt h j ↔ p.periodTest h ∧ p.wins h j := by
  rw [period_iff,isAt]
  constructor
  · rintro ⟨rfl,u⟩
    exact ⟨rfl,(p.wins_iff j).mpr u⟩
  rintro ⟨rfl,u⟩
  exact ⟨rfl,(p.wins_iff j).mp u⟩

lemma focus_eq (h : Phase R c) (m : Guess b) (j : Fin h.val) :
    p.focus=⟨⟨h,m⟩,j⟩ ↔ (p.periodTest h ∧ p.wins h j) ∧ Least (G p.y.i) m := by
  rw [← located,isAt]
  obtain ⟨h',m',y,k⟩ := p
  constructor
  · intro e
    unfold focus at e
    cases e
    exact ⟨⟨rfl,rfl⟩,y.leastPower⟩
  rintro ⟨⟨rfl,e⟩,q⟩
  have u : m'=m := y.leastPower.unique q
  have v : k=j := Fin.ext e
  subst m j
  rfl

end Point
end
end DFA.Uniform.Dictionary

/-! Read a public window list in the alphabet of literal
forward slots. All slots used belong to the first 3R+1 times. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)

abbrev Fiber (p : D.Point c) := G p.y.i
abbrev Values := ∀ p, D.Fiber c p

def entry (z : Pulse X (viewSize R)) (p : D.Point c) : G p.y.i :=
  p.y.a (p.j.val+z.1.val) z.2

def listed (t : ℕ) (j : D.Y) (p : D.Point c) : G p.y.i :=
  expand D.words (p.window t) j

lemma complete (t : ℕ) : Enough (fun _ => Set.univ) (D.listed c t) := by
  intro p z _
  exact D.cover p.y.i _ (p.y.strong (p.j.val+t)) z

def slotAt (t : ℕ) (fit : t≤2*R) (z : Pulse X R) : Pulse X (viewSize R) :=
  (⟨t+z.1.val,by unfold viewSize; omega⟩,z.2)

lemma peek (t : ℕ) (fit : t≤2*R) (z : Pulse X R) (p : D.Point c) :
    D.entry c (slotAt t fit z) p=p.window t z := by
  simp only [entry,slotAt,Point.window,see,Nat.add_assoc]

lemma present (t : ℕ) (fit : t≤2*R) (j : D.Y) :
    Cheap (D.entry c) b 100 (D.listed c t j) := by
  let a := D.entry c ∘ slotAt t fit
  have eq : D.listed c t j = val a (D.words j) := by
    funext p
    rw [evaluate]
    simp only [a,listed,expand,Function.comp_apply,peek]
  rw [eq]
  have u := written a (fun x => Sampling.Cost.letter
    (Set.mem_range_self (f:=D.entry c) (slotAt t fit x))) (D.words j)
  rw [Nat.mul_one] at u
  exact .of_cost u (raise (D.short j))

abbrev Symbols := D.Y ⊕ Pulse X (viewSize R)

def symbols (z : D.Symbols) : D.Values c :=
  Sum.elim (D.listed c 0) (D.entry c) z

lemma symbols_price (z : D.Symbols) : Cheap (D.entry c) b 100 (D.symbols c z) := by
  cases z with
  | inl j => exact D.present c 0 (Nat.zero_le _) j
  | inr x => exact (Cheap.letter (A:=D.entry c) x).mono (by decide)

include D in
lemma raw_width : Upper b 6 (Fintype.card (Pulse X (viewSize R))) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact ((Upper.initial D.span).times 3).plus.mul (Upper.initial D.small)

lemma ctx : Context (D.symbols c) b 101 := by
  constructor
  · rw [Fintype.card_sum]
    exact (D.width.add D.raw_width).mono (by decide)
  · exact fun p => D.size p.y.i
  · exact fun p => D.nonab p.y.i
  intro p z g
  obtain ⟨j,e⟩ := D.complete c 0 p g
  exact ⟨.inl j,e⟩

end
end DFA.Uniform.Dictionary

/-! Substitution for signed words and multiplication
diagram comparisons. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X Y J : Type} {G : I → Type} [∀ i, Group (G i)] {H : J → Type} [∀ i, Group (H i)]
  {A : X → ∀ i, G i} {B : Y → ∀ i, G i} {C : Y → ∀ j, H j}
  {b d e a l k : ℕ} {u : ∀ i, G i} {v : ∀ j, H j} {P Q : I → Prop}

lemma Cheap.bind (w : Cheap A b a u) (h : ∀ x, Cheap B b d (A x)) :
    Cheap B b (a+d) u := by
  apply Cheap.of_cost _ ((fee b a).mul (fee b d))
  apply Sampling.Cost.bind w.cost
  rintro _ ⟨x,rfl⟩
  exact h x

lemma Cheap.lift (w : Cheap C b a v) (π : (∀ i, G i) →* (∀ j, H j))
    (h : ∀ y, ∃ z, Cheap A b d z ∧ π z=C y) :
    ∃ u, Cheap A b (a+d) u ∧ π u=v := by
  have sub (t) (k : t∈Set.range C) :
      ∃ z∈(⊤ : Subgroup (∀ i, G i)), Sampling.Cost (Set.range A) (allowance b d) z ∧ π z=t := by
    obtain ⟨y,rfl⟩ := k
    obtain ⟨z,c,e⟩ := h y
    exact ⟨z,Subgroup.mem_top _,c.cost,e⟩
  obtain ⟨z,_,c,eq⟩ := Sampling.lift_cost w.cost π ⊤ sub
  exact ⟨z,.of_cost c ((fee b a).mul (fee b d)),eq⟩

lemma Shallow.neg (p : Shallow A b a d P) :
    Shallow A b a (d+1) (fun i => ¬P i) := by
  unfold Shallow at *
  exact (Depth.neg p).weaken (by rw [Nat.succ_mul]; omega)

lemma Shallow.both (p : Shallow A b a d P) (q : Shallow A b a e Q) :
    Shallow A b a (max d e+1) (fun i => P i ∧ Q i) := by
  have h := p.mono le_rfl (le_max_left d e)
  have g := q.mono le_rfl (le_max_right d e)
  unfold Shallow at *
  exact (Depth.both h g).weaken (by rw [Nat.succ_mul]; omega)

variable [Fintype Y] {f g : I → Y → Prop}

lemma Shallow.fun_eq (sy : Upper b k (Fintype.card Y))
    (p : ∀ j, Shallow A b a d (fun i => f i j))
    (q : ∀ j, Shallow A b a d (fun i => g i j)) :
    Shallow A b a (d+4+k) (fun i => f i=g i) := by
  unfold Shallow at *
  apply Depth.iff_at _ (fun i => show f i=g i ↔ ∀ j, f i j ↔ g i j from
    ⟨fun h j => by rw [h], fun h => funext fun j => propext (h j)⟩)
  rw [Nat.add_mul]
  apply Depth.every sy.out
  intro j
  exact (iff_depth (p j) (q j)).weaken (by rw [Nat.add_mul]; omega)

lemma Shallow.prior (sy : Upper b k (Fintype.card Y))
    (p : ∀ j, Shallow A b a d (fun i => f i j))
    (q : ∀ j, Shallow A b a d (fun i => g i j)) :
    Shallow A b a (d+2*k+7) (fun i => Prior (f i) (g i)) := by
  unfold Shallow at *
  exact (prior_depth sy.out p q).weaken (by simp only [Nat.add_mul,Nat.mul_assoc]; omega)

end
end DFA.Uniform

/-! Projection onto one possible focus. This is a homomorphism
on product groups and has no hypotheses on the other coordinates. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (u : Phase R c) (m : Guess b) (j : Fin u.val)

def project (m : Guess b) (j : Fin u.val) :
    D.Values c →* (∀ y : D.Normalized u.val m, G y.i) where
  toFun z y := z ⟨u,m,y,j⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def localLetters (m : Guess b) (j : Fin u.val) := D.project u m j ∘ D.symbols c

lemma local_ctx : Context (D.localLetters u m j) b 101 := by
  have k := D.ctx c
  exact ⟨k.width,fun y => D.size y.i,fun y => D.nonab y.i,fun y => k.all ⟨u,m,y,j⟩⟩

lemma in_view (t : ℕ) (fit : t≤2*R) (z : D.Y) :
    Cheap (D.localLetters u m j) b 100
      (fun y => expand D.words (see y.a R (j.val+t)) z) := by
  have v := (D.present c t fit z).bind (B:=D.symbols c) (d:=0)
    (fun x => Cheap.letter (A:=D.symbols c) (.inr x))
  unfold Cheap localLetters
  rw [Set.range_comp]
  exact v.cost.project (D.project u m j)

lemma immediate (k : Fin u.val) (x : X) :
    Cheap (D.localLetters u m j) b 0 (fun y => MulAut.conj y.v (y.a k.val x)) := by
  have cap := (candidate.mp u.property).2.1
  let z : Pulse X (viewSize R) := (⟨k.val+u.val-j.val,by unfold viewSize; omega⟩,x)
  have eq : (fun y : D.Normalized u.val m => MulAut.conj y.v (y.a k.val x)) =
      D.localLetters u m j (.inr z) := by
    funext y
    change MulAut.conj y.v (y.a k.val x) = y.a (j.val+(k.val+u.val-j.val)) x
    rw [Nat.add_sub_of_le (by omega),y.tr]
  rw [eq]
  exact Cheap.letter _

variable [∀ i, IsSimpleGroup (G i)]

lemma projected_return [Fact Linear.TwoClasses] :
    Cheap (D.localLetters u m j) b (readFee 100 100 101) (fun y => y.v) := by
  let y := fun z (p : D.Normalized u.val m) => expand D.words (see p.a R (u.val-1)) z
  have all : Enough (fun _ => Set.univ) y :=
    fun p z _ => D.cover p.i _ (p.strong (u.val-1)) z
  have cap := (candidate.mp u.property).2.1
  let t := u.val-1-j.val
  have pos : j.val+t=u.val-1 := by unfold t; omega
  apply (D.local_ctx u m j).read D.width all
  · intro z
    have eq := D.in_view u m j t (by omega) z
    rw [pos] at eq
    exact eq
  intro z
  have eq := D.in_view u m j (t+u.val) (by omega) z
  rw [← Nat.add_assoc,pos] at eq
  refine Eq.mp (congrArg (Cheap (D.localLetters u m j) b 100) ?_) eq
  funext p
  rw [p.tr.look,expand_aut,Function.comp_apply]
  rfl

end
end DFA.Uniform.Dictionary

/-! Substitution of the visible data for the public alphabet.
Any short signed request at a fixed focus lifts to a short
request on all the points, with unspecified values away from it. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (u : Phase R c) (m : Guess b) (j : Fin u.val)
variable [∀ i, IsSimpleGroup (G i)]

def entryCost := readFee 100 100 101 + 102

lemma public_known [Fact Linear.TwoClasses] (x : D.Public u.val) :
    Cheap (D.localLetters u m j) b entryCost (D.data u.val m x) := by
  have cap := (candidate.mp u.property).2.1
  rcases x with z|(_|⟨k,x⟩)
  · have v := D.in_view u m j (u.val-1-j.val) (by omega) z
    rw [show j.val+(u.val-1-j.val)=u.val-1 by omega] at v
    exact v.mono (by unfold entryCost; omega)
  · exact (D.projected_return u m j).mono (by unfold entryCost; omega)
  have v := (D.projected_return u m j).inv.conj (D.immediate u m j k x)
  have eq : (fun y : D.Normalized u.val m => y.v)⁻¹ *
      (fun y => MulAut.conj y.v (y.a k.val x)) * (fun y => y.v)⁻¹⁻¹ =
      D.data u.val m (.inr (some (k,x))) := by
    funext y
    simp [data,MulAut.conj_apply,← mul_assoc]
  rw [eq] at v
  exact v.mono (by unfold entryCost; omega)

lemma unproject [Fact Linear.TwoClasses] {a : ℕ} {z : ∀ y : D.Normalized u.val m, G y.i}
    (known : Cheap (D.data u.val m) b a z) :
    ∃ w, Cheap (D.symbols c) b (a+entryCost) w ∧ D.project u m j w=z := by
  have here := known.bind (D.public_known u m j)
  have lift (x) : ∃ w, Cheap (D.symbols c) b 0 w ∧ D.project u m j w=D.localLetters u m j x :=
    ⟨D.symbols c x,Cheap.letter x,rfl⟩
  have out := here.lift (D.project u m j) lift
  rw [Nat.add_zero] at out
  exact out

end
end DFA.Uniform.Dictionary

/-! Shallow tests on the visible alphabet. There is no dependence
on the number of possible stream inputs. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)

lemma visible (t : ℕ) (fit : t≤2*R) (j : D.Y) :
    Cheap (D.symbols c) b 100 (D.listed c t j) := by
  have v := (D.present c t fit j).bind (B:=D.symbols c) (d:=0)
    (fun x => Cheap.letter (A:=D.symbols c) (.inr x))
  rw [Nat.add_zero] at v
  exact v

lemma bits (t : ℕ) (fit : t≤2*R) (e : Triple D.Y) :
    Shallow (D.symbols c) b 102 0 (fun p => p.atKey t e) := by
  have k := D.visible c t fit
  have v := ((k e.1).mul (k e.2.1)).eqTest (k e.2.2)
  rw [show max (max 100 100+1) 100+1=102 by decide] at v
  exact v

lemma triple_width : Upper b 300 (Fintype.card (Triple D.Y)) := by
  rw [Fintype.card_prod,Fintype.card_prod]
  exact D.width.mul (D.width.mul D.width)

lemma test_eq (t : ℕ) (fit : t≤2*R) :
    Shallow (D.symbols c) b 102 304 (fun p => p.atKey 0 = p.atKey t) :=
  Shallow.fun_eq D.triple_width (D.bits c 0 (Nat.zero_le _)) (D.bits c t fit)

lemma test_prior (t s : ℕ) (fit : t≤2*R) (endS : s≤2*R) :
    Shallow (D.symbols c) b 102 607 (fun p => Prior (p.atKey t) (p.atKey s)) :=
  Shallow.prior D.triple_width (D.bits c t fit) (D.bits c s endS)

lemma test_period (u : Phase R c) :
    Shallow (D.symbols c) b 102 307 (fun p => p.periodTest u) := by
  have cap := (candidate.mp u.property).2.1
  have sm : Upper b 1 (Fintype.card (Fin (u.val-1))) :=
    Upper.initial (by rw [Fintype.card_fin]; exact (by omega : u.val-1≤R).trans D.span)
  have q (t : Fin (u.val-1)) := (D.test_eq c (t.val+1) (by omega)).neg
  exact (D.test_eq c u.val (by omega)).both (Shallow.every sm q)

lemma test_wins (u : Phase R c) (j : Fin u.val) :
    Shallow (D.symbols c) b 102 609 (fun p => p.wins u j) := by
  have cap := (candidate.mp u.property).2.1
  have sm : Upper b 1 (Fintype.card (Fin u.val)) :=
    Upper.initial (by rw [Fintype.card_fin]; exact cap.trans D.span)
  exact Shallow.every sm (fun t : Fin u.val =>
    (D.test_prior c t.val (u.val-1-j.val) (by omega) (by omega)).neg)

lemma test_focus (e : Focus R b c) :
    Shallow (D.symbols c) b 102 611 (fun p => p.focus=e) := by
  obtain ⟨⟨u,m⟩,j⟩ := e
  have least := ((D.ctx c).least m).mono (le_of_lt (by decide : 2<102)) le_rfl
  exact (((D.test_period c u).both (D.test_wins c u j)).both least).iff_at
    (fun p => p.focus_eq u m j)

end
end DFA.Uniform.Dictionary

/-! Compile one signed request on all phases of all normalized
streams. The cost is linear in the supplied signed length. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)

lemma focus_width (small : R≤2^b) : Upper b 3 (Fintype.card (Focus R b c)) := by
  have sh : Upper b 1 (Fintype.card (Phase R c)) := by
    have inc : candidates R c ⊆ range (R+1) := filter_subset _ _
    rw [Fintype.card_coe]
    have le := card_le_card inc
    rw [card_range] at le
    exact ⟨le.trans (by rw [one_mul,pow_succ]; have := Nat.one_le_two_pow (n:=b); omega)⟩
  have sx : Upper b 2 (Fintype.card (Label R b c)) := by
    rw [Fintype.card_prod]
    exact sh.mul (guess_count b)
  have v : Upper b 1 (2^b) := Upper.initial le_rfl
  apply Upper.mk
  unfold Focus
  rw [Fintype.card_sigma]
  have bound (t : Label R b c) (_ : t∈univ) : Fintype.card (Fin t.1.val)≤2^b := by
    rw [Fintype.card_fin]
    exact (candidate.mp t.1.property).2.1.trans small
  apply (sum_le_card_nsmul _ _ _ bound).trans
  rw [card_univ,smul_eq_mul]
  exact (sx.mul v).out

variable [∀ i, IsSimpleGroup (G i)]

def result (W : (D.sheet c).Goal) (p : D.Point c) : G p.y.i :=
  W (p.h,p.m) p.y p.j

def requested (a : ℕ) := 3+(a+entryCost+charge 101 611)+100

theorem read_target [Fact Linear.TwoClasses] {W : (D.sheet c).Goal} {a : ℕ} (known : (D.sheet c).Known a W) :
    Cheap (D.entry c) b (requested a) (D.result c W) := by
  have one (e : Focus R b c) :
      ∃ z, Cheap (D.symbols c) b (a+entryCost) z ∧
        ∀ p, p.focus=e → z p=D.result c W p := by
    obtain ⟨⟨u,m⟩,j⟩ := e
    obtain ⟨z,price,eq⟩ := D.unproject u m j (known (u,m) j)
    refine ⟨z,price,?_⟩
    rintro ⟨h,m',y,k⟩ same
    unfold Point.focus at same
    cases same
    exact congrFun eq y
  choose f price ends using one
  have test (e) := (D.test_focus c e).mono (show 102≤a+entryCost by unfold entryCost; omega) le_rfl
  have goal := (D.ctx c).branch (focus_width c D.span) Point.focus f test price
    (z:=D.result c W) (fun p => ends _ p rfl)
  exact goal.bind (D.symbols_price c)

end
end DFA.Uniform.Dictionary

/-! Spell arbitrary powers of the inner action, independent
of the number of repetitions. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)
variable [∀ i, IsSimpleGroup (G i)]

def moment (e : Label R b c → ℕ) (p : D.Point c) : G p.y.i :=
  p.y.v ^ (e (p.h,p.m))

def twist (l : ℕ) := D.moment c (fun t => l/t.1.val)

omit [∀ i, IsSimpleGroup (G i)] in
lemma twist_at (l n : ℕ) : D.twist c l^n=D.moment c (fun t => l/t.1.val*n) := by
  funext p
  rw [Pi.pow_apply,twist,moment,moment,pow_mul]

lemma moment_known [Fact Linear.TwoClasses] {a : ℕ} (e : Label R b c → ℕ) (pos : 0<a) :
    Cheap (D.entry c) b (requested a) (D.moment c e) := by
  let W : (D.sheet c).Goal :=
    fun t => (D.band t).constant ((D.band t).v^(e t))
  have good : (D.sheet c).Known a W := by
    intro t
    exact (Band.See.const (D:=D.band t)
      ((D.band t).power _ (D.band t).known (e t))).mono pos
  exact D.read_target c good

lemma twist_known [Fact Linear.TwoClasses] {a : ℕ} (pos : 0<a) (l n : ℕ) :
    Cheap (D.entry c) b (requested a) (D.twist c l^n) := by
  rw [D.twist_at]
  exact D.moment_known c _ pos

end
end DFA.Uniform.Dictionary
