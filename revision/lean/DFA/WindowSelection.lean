import DFA.WindowTests
import DFA.BoundedInverse
import DFA.LocalSignals
import DFA.Windows

/-!
# Selecting a window and evaluating its local program
-/

/-! The positive inverses are valid on the full product of
point evaluations, including pairs with identical labels. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)
open Inverting

lemma entry_full (p : D.Point c) : Full (atInput (D.entry c) p) := by
  apply top_unique
  have u : Full (p.window 0) := p.y.strong _
  rw [Full] at u
  rw [← u]
  apply Subgroup.closure_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨slotAt 0 (Nat.zero_le _) x,D.peek c 0 (Nat.zero_le _) x p⟩

lemma up_point (z : D.Values c) (p : D.Point c) :
    atInput (up (D.entry c) z) p=up (atInput (D.entry c) p) (z p) := by
  funext x
  cases x <;> rfl

variable [∀ i, IsSimpleGroup (G i)]

def inverseBound (b u : ℕ) := allowance b (inversion 7*(u+1))

lemma entry_inverse [Fact Linear.TwoClasses] {u : ℕ} (orders : FewOrders G u) (z : D.Values c) :
    ∃ m ≤ inverseBound b u, ∃ P, Fixed P m ∧ Correct (up (D.entry c) z) P := by
  let a := atInput (up (D.entry c) z)
  have full (p) : Full (a p) := by
    unfold a
    rw [up_point]
    exact up_generates (D.entry_full c p) _
  have sm : Upper b 7 (Fintype.card (Lifted X (viewSize R))) := by
    rw [Fintype.card_option]
    exact D.raw_width.plus
  obtain ⟨m,l,P,f,g⟩ := open_inverse a full sm
    (fun p => D.size p.y.i) (fun p => D.nonab p.y.i) (orders.restrict (fun p : D.Point c => p.y.i))
  refine ⟨m,l,P,f,fun x => ?_⟩
  funext p
  rw [evaluate,Pi.inv_apply]
  exact g p x

end
end DFA.Uniform.Dictionary

/-! Passing from the product of point evaluations back to a
flat tape. A divisor condition is used only at the last step. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)
open Schedule Control
variable [∀ i, IsSimpleGroup (G i)] {l n a : ℕ} {S : Finset ℕ}

lemma up_entry (t : Label R b c) (y : D.Normalized t.1.val t.2) (j : Fin t.1.val)
    (l : ℕ) (x : Lifted X (viewSize R)) :
    up (atTimes ((D.band t).spin y) (start y.a t.1.val))
      (((D.band t).constant (D.band t).v y)^(l/t.1.val)) x j =
    up (D.entry c) (D.twist c l) x ⟨t.1,t.2,y,j⟩ := by
  cases x with
  | none =>
    rw [up_blank,up_blank,Pi.pow_apply]
    rfl
  | some x =>
    rw [up,up,slot,slot,Pi.mul_apply,Pi.pow_apply,Pi.mul_apply,atTimes,Band.spin]
    exact congrArg (fun z => z * y.v^(l/t.1.val))
      (pulse_at (candidate.mp t.1.property).1 y.tr j x.1.val x.2)

theorem point_block (fit : viewSize R≤l) (w : List (Lifted X (viewSize R)))
    (t : Label R b c) (dv : t.1.val ∣ l) (y : D.Normalized t.1.val t.2) (j : Fin t.1.val) :
    (D.sheet c).output (w.flatMap (tapeOf l)) t y j =
      val (up (D.entry c) (D.twist c l)) w ⟨t.1,t.2,y,j⟩ *
        (D.twist c l ⟨t.1,t.2,y,j⟩ ^ w.length)⁻¹ := by
  have eq := period_pow ((D.band t).returns y) (l/t.1.val)
  rw [Nat.mul_div_cancel' dv] at eq
  change run ((D.band t).spin y) (start y.a t.1.val) _ j=_
  rw [block_run eq _ fit,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,Pi.pow_apply,
    Rows.val_at,Selector.evaluate]
  simp only [D.up_entry c]
  rfl

theorem flat [Fact Linear.TwoClasses] {u : ℕ} (orders : FewOrders G u) (fit : viewSize R≤l) (common : ∀ h∈S, h ∣ l)
    {W : (D.sheet c).Goal} (known : (D.sheet c).Known a W) (pos : 0<a)
    (large : Physical.budget (allowance b (requested a)) (inverseBound b u)≤n) :
    (D.sheet c).Solves S W (l*n) := by
  have base := D.moment_known c (fun t => l/t.1.val) pos
  obtain ⟨w,len,e⟩ := Physical.program (D.read_target c known).cost
    (show Cheap (D.entry c) b (requested a) (D.twist c l) from base).cost
    (D.twist_known c pos l n).cost (D.entry_inverse c orders _) large
  refine ⟨w.flatMap (tapeOf l),by rw [flat_length fit,len],?_⟩
  intro t ht
  funext y j
  rw [D.point_block c fit _ t (common _ ht),len,e,Pi.mul_apply,Pi.pow_apply,
    mul_inv_cancel_right]
  rfl

end
end DFA.Uniform.Dictionary

/-! When the observer uses the first window's labeling, both raw
letters and the names at shifted windows admit short local words.
The ambient group may have many other models. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Control Selector Sampling Signals
variable {G H Y : Type} [Group G] [Group H] {A : Set H} {s e : ℕ}

lemma read_via (π : (Y → G) →* H) (x : Y → G) (read : ReadCost G e)
    (const : ∀ z, Cost A s (π (fixed Y z))) (conj : ∀ z, Cost A s (π (action x z))) :
    Cost A (e*s) (π x) := by
  apply Cost.bind (read.project (π.comp (lookupAt x)))
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨z,h⟩ := observe x hu
  change Cost _ _ (π (lookupAt x u))
  rcases h with h|h
  · rw [h]; exact const z
  rw [h]; exact conj z

variable {I X : Type} [Fintype X] {R m b : ℕ}
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}
    (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

def visible (z : Pulse X (viewSize R)) : Signal B (L i) c :=
  fun p => p.exposed z.1.val z.2

lemma carry_raw (z : Pulse X (viewSize R)) (w : F i) :
    let a := raw (arena B L c) (viewSize R) z
    let f := origin B L c i
    f (action (Seat.recover (visible B L c z)) w) = a * f (fixed _ w) * a⁻¹ := by
  dsimp only
  have eq : origin B L c i (action (Seat.recover (visible B L c z)) w) =
      slice B L c i (fun p => MulAut.conj (visible B L c z p) (p.frame 0 w)) := by
    apply congrArg (slice B L c i)
    funext p
    change p.frame 0 (MulAut.conj ((p.frame 0).symm (visible B L c z p)) w)=_
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,MulAut.conj_apply]
  rw [eq]
  have name : origin B L c i (fixed _ w)=slice B L c i (Seat.named w 0) := rfl
  rw [name]
  funext t
  obtain ⟨a,h⟩ := t
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
  by_cases mi : i=a
  · subst a
    funext y j
    simp only [Pi.mul_apply,Pi.inv_apply,slice_here,raw_at]
    rfl
  rw [slice_away mi,slice_away mi,mul_one,mul_inv_cancel]

def basicFee (b m : ℕ) := 2^(168*(b+1))*(2+m)+m
def basic (i : I) := {x : Signal B (L i) c |
    Available (arena B L c) (viewSize R) (basicFee b m) (origin B L c i x)}

theorem visible_basic (z : Pulse X (viewSize R)) :
    Seat.recover (visible B L c z)∈basic B L c i := by
  have rawCost : Cost (Set.range (raw (arena B L c) (viewSize R))) 1
      (raw (arena B L c) _ z) := Cost.letter (Set.mem_range_self _)
  have atW (w : F i) := (show Cost _ _ _ from initial_names B L c i w)
  have h := read_via (origin B L c i) (Seat.recover (visible B L c z)) (L i).model.read
    (s:=2+m) (fun w => (atW w).weaken (Nat.le_add_left _ _))
    (fun w => (carry_raw B L c z w).symm ▸ (rawCost.conjugate (atW w)))
  exact h.weaken ((Nat.mul_le_mul_right _ (L i).read.out).trans (Nat.le_add_right _ _))

lemma named_basic (t : ℕ) (fit : t≤2*R) (z : F i) :
    Seat.recover (Seat.named z t) ∈ basic B L c i := by
  change Cost _ (basicFee b m) (origin B L c i _)
  rw [observe_here]
  exact Cost.weaken (read_window B L c t fit i z) (Nat.le_add_left _ _)

lemma knows_basic (i : I) : Knows (basic B L c i) :=
  fun z => Cost.weaken (initial_names B L c i z) (Nat.le_add_left _ _)

end
end DFA.Stream

/-! The phase selector implemented over known-model words. All
bits derive from testing words of at most four letters for identity. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Control Selector Sampling Signals
variable {I X : Type} [Fintype X] {R m b : ℕ}
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}
    (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

theorem ready_bits (i : I) :
    BitsReady B (L i) c (Gate (basic B L c i) (powerLimit b*4)) := by
  rintro t ht ⟨⟨j,x⟩,z,w⟩
  let u : Pulse X (viewSize R) := (⟨t+j.val,by unfold viewSize; omega⟩,x)
  let a := Seat.recover (visible B L c (i:=i) u)
  let f := Seat.recover (Seat.named (B:=B) (K:=L i) (c:=c) z.val t)
  let g := Seat.recover (Seat.named (B:=B) (K:=L i) (c:=c) w.val t)
  have ha : Cost (basic B L c i) 1 a := Cost.letter (visible_basic B L c u)
  have hf : Cost (basic B L c i) 1 f := Cost.letter (named_basic B L c t (by omega) _)
  have hg : Cost (basic B L c i) 1 g := Cost.letter (named_basic B L c t (by omega) _)
  have d := (ha.conjugate hf).mul hg.inv
  have good := (L i).test (knows_basic B L c i) (by decide) d
  suffices eq : (fun p : Seat B (L i) c => p.atKey t ((j,x),z,w)) =
      fun p => (a*f*a⁻¹*g⁻¹) p=1 by rw [eq]; exact good
  funext p
  apply propext
  rw [Seat.atKey,key,sign_test]
  simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_eq_one]
  change (MulAut.conj (p.y.a (p.j.val+t+j.val) x) (p.frame t z.val)=p.frame t w.val) ↔ _
  rw [Nat.add_assoc]
  unfold a f g Seat.recover
  rw [← map_mul,← map_inv,← map_mul,(p.frame 0).symm.injective.eq_iff]
  rfl

def decisionFee (b : ℕ) := 2^(2*(b+1))*(4^testDepth (8*b)*(powerLimit b*4))

theorem seat_gate (sx : Fintype.card X≤2^b) (sr : R≤2^b) (i : I)
    (h : Phase R c) (j : Fin h.val) :
    Gate (basic B L c i) (decisionFee b) (fun p => p.isAt h j) := by
  have raw : Fintype.card (Pulse X R)≤2^(b+b) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]; exact Nat.mul_le_mul sr sx
  have size : Fintype.card (Bits (Pulse X R) (L i))≤2^(8*b) := by
    rw [show 8*b=b+b+(3*b+3*b) by omega]
    exact bit_bound _ raw
  have few : R≤2^(8*b) := sr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have depth := locate (ready_bits B L c i) size few h j
  have p := lt_of_lt_of_le (by decide : 0<2) (limit_two b)
  have gate := Signals.circuit (knows_basic B L c i) (Nat.mul_pos p (by decide))
    (L i).model.closed (L i).model.diam depth
  exact gate.weaken (Nat.mul_le_mul_right _ (L i).pieces.out)

end
end DFA.Stream

/-! On a prescribed phase, the two copies of the reference window
give constants and their conjugates by the inner return. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Control Selector Sampling Signals
variable {I X : Type} [Fintype X] {R m b : ℕ}
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}
    (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

def selectedFee (b m : ℕ) := 2^(168*(b+1))*(2+decisionFee b)*basicFee b m

lemma select (sx : Fintype.card X≤2^b) (sr : R≤2^b)
    (h : Phase R c) (j : Fin h.val) (x : Signal B (L i) c)
    (seen : Seat.recover x ∈ basic B L c i)
    (z : Canon B (L i) h.val → F i) (eq : ∀ y, x ⟨h,y,j⟩=z y) :
    Available (arena B L c) (viewSize R) (selectedFee b m)
      (Physical.insertAt (arena B L c) (i,h) j z) := by
  let P (p : Seat B (L i) c) := p.isAt h j
  have gate := seat_gate B L c sx sr i h j
  have low := gate.apply (L i).model.read (Cost.letter seen)
  have le : (L i).e*(2*1+decisionFee b) ≤ 2^(168*(b+1))*(2+decisionFee b) :=
    Nat.mul_le_mul_right _ (L i).read.out
  have code := (low.weaken le).project (origin B L c i)
  have pass : granted P (Seat.recover x)=Seat.recover (granted P x) := by
    funext p
    by_cases test : P p <;> simp [Seat.recover,granted,test]
  change Cost _ _ (origin B L c i (granted P (Seat.recover x))) at code
  rw [pass,observe_here] at code
  unfold P at code
  rw [to_grid h j x z eq] at code
  exact code.bind (by rintro _ ⟨t,ht,rfl⟩; exact ht)

def anchor {c : ℕ} (h : Phase R c) (j : Fin h.val) := h.val-1-j.val

lemma anchor_name (h : Phase R c) (j : Fin h.val) (z : F i) (y : Canon B (L i) h.val) :
    Seat.named z (anchor h j) (⟨h,y,j⟩ : Seat B (L i) c)=z := by
  change B.label i (see y.a R (j.val+anchor h j)) z=z
  rw [show j.val+anchor h j=h.val-1 by unfold anchor; omega,y.label,MulAut.one_apply]

lemma anchor_return (h : Phase R c) (j : Fin h.val) (z : F i) (y : Canon B (L i) h.val) :
    Seat.named z (anchor h j+h.val) (⟨h,y,j⟩ : Seat B (L i) c)=MulAut.conj y.v z := by
  change B.label i (see y.a R (j.val+(anchor h j+h.val))) z=_
  rw [← Nat.add_assoc,show j.val+anchor h j=h.val-1 by unfold anchor; omega,
    y.tr.look,B.natural (y.strong _),y.label,mul_one]

lemma chosen_constants (sx : Fintype.card X≤2^b) (sr : R≤2^b) (i : I)
    (h : Phase R c) (j : Fin h.val) (z : F i) :
    Available (arena B L c) (viewSize R) (selectedFee b m)
      (Physical.insertAt (arena B L c) (i,h) j (fixed _ z)) := by
  have fit := (Splitting.candidate.mp h.property).2.1
  exact select B L c sx sr h j (Seat.named z (anchor h j))
    (named_basic B L c _ (by unfold anchor; omega) z) _ (anchor_name B L c h j z)

def turnFee (b m : ℕ) := 2^(168*(b+1))*selectedFee b m

lemma chosen_turn (sx : Fintype.card X≤2^b) (sr : R≤2^b) (i : I)
    (h : Phase R c) (j : Fin h.val) :
    Available (arena B L c) (viewSize R) (turnFee b m)
      (Physical.insertAt (arena B L c) (i,h) j (fun y => y.v)) := by
  have fit := (Splitting.candidate.mp h.property).2.1
  have named (z : F i) := select B L c sx sr h j (Seat.named z (anchor h j+h.val))
    (named_basic B L c _ (by unfold anchor; omega) z)
    (fun y => MulAut.conj y.v z) (anchor_return B L c h j z)
  have got := read_via (Physical.insertAt (arena B L c) (i,h) j)
    (fun y => y.v) (L i).model.read (chosen_constants B L c sx sr i h j) named
  exact got.weaken (Nat.mul_le_mul_right _ (L i).read.out)

end
end DFA.Stream

/-! From any selected phase an extra turn accesses each raw
letter of every other phase, conjugated by the same known element. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Control Selector Sampling Signals
variable {I X : Type} [Fintype X] {R m b : ℕ}
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

def localFee (b m : ℕ) := 2*turnFee b m+selectedFee b m

lemma from_next (sx : Fintype.card X≤2^b) (sr : R≤2^b) (i : I) (h : Phase R c)
    (j k : Fin h.val) (x : X) :
    Available (arena B L c) (viewSize R) (selectedFee b m)
      (Physical.insertAt (arena B L c) (i,h) j (fun y => MulAut.conj y.v (y.a k.val x))) := by
  have fit := (Splitting.candidate.mp h.property).2.1
  let t := k.val+h.val-j.val
  let z : Pulse X (viewSize R) := (⟨t,by unfold viewSize t; omega⟩,x)
  apply select B L c sx sr h j (visible B L c z) (visible_basic B L c z)
  intro y
  change y.a (j.val+t) x=_
  rw [show j.val+t=k.val+h.val by unfold t; omega,y.tr]

lemma chosen_letter (sx : Fintype.card X≤2^b) (sr : R≤2^b) (i : I)
    (h : Phase R c) (j k : Fin h.val) (x : X) :
    Available (arena B L c) (viewSize R) (localFee b m)
      (Physical.insertAt (arena B L c) (i,h) j (fun y => y.a k.val x)) := by
  have v := chosen_turn B L c sx sr i h j
  have p := from_next B L c sx sr i h j k x
  have got := (Cost.inv v).conjugate p
  rw [← map_inv,← map_mul,← map_inv,← map_mul] at got
  let w : Canon B (L i) h.val → F i := fun y => y.v
  have eq : (fun y : Canon B (L i) h.val => y.a k.val x) =
      w⁻¹ * (fun y => MulAut.conj y.v (y.a k.val x)) * (w⁻¹)⁻¹ := by
    funext y
    simp only [w,Pi.mul_apply,Pi.inv_apply,MulAut.conj_apply,inv_inv,mul_assoc,
      inv_mul_cancel_left,inv_mul_cancel,mul_one]
  exact Eq.mpr (congrArg (fun f => Available (arena B L c) (viewSize R) (localFee b m)
    (Physical.insertAt (arena B L c) (i,h) j f)) eq) got

theorem local_inputs (sx : Fintype.card X≤2^b) (sr : R≤2^b) :
    LocalInputs (arena B L c) (viewSize R) (localFee b m) := by
  rintro ⟨i,h⟩ j
  refine ⟨fun z => ?_,fun k => ?_,fun k x => ?_⟩
  · exact Cost.weaken (chosen_constants B L c sx sr i h j z) (Nat.le_add_left _ _)
  · exact Cost.weaken (chosen_turn B L c sx sr i h j) (by unfold localFee; omega)
  exact chosen_letter B L c sx sr i h j k x

end
end DFA.Stream

/-! Window naming costs are paid once. All other charges for
reading individual signals are polynomial in the model scale. -/
namespace DFA.Stream
noncomputable section
open Physical Bounds
variable {a b f m n l : ℕ}

lemma upper_decision (b : ℕ) : Upper b 294 (decisionFee b) := by
  have len : testDepth (8*b)≤24*(b+1) := by unfold testDepth; omega
  have hi : Upper b 240 (powerLimit b) := ⟨le_rfl⟩
  have p : Upper b 2 (2^(2*(b+1))) := ⟨le_rfl⟩
  exact p.mul ((four_depth len).mul (hi.right 4))

def Linear (b a f n : ℕ) := n≤2^(a*(b+1)+f)

lemma Linear.mul (h : Linear b a f m) (v : Upper b l n) : Linear b (l+a) f (n*m) := by
  unfold Linear
  rw [Nat.add_mul,Nat.add_assoc,pow_add]
  exact Nat.mul_le_mul v.out h

lemma Linear.add (h : Linear b a f m) (v : Linear b l f n) :
    Linear b (max a l+1) f (m+n) := by
  have cap : a*(b+1)+f≤max a l*(b+1)+f :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _
  have cap' : l*(b+1)+f≤max a l*(b+1)+f :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _
  have u := Nat.add_le_add (le_trans h (Nat.pow_le_pow_right (by decide) cap))
    (le_trans v (Nat.pow_le_pow_right (by decide) cap'))
  unfold Linear
  apply u.trans
  rw [← mul_two,← pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma upper_basic (size : m≤2^f) : Linear b 171 f (basicFee b m) := by
  have low : Linear b 0 f m := by simpa [Linear] using size
  have two : Linear b 1 f 2 := (by
    unfold Linear
    exact (show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have p : Upper b 168 (2^(168*(b+1))) := ⟨le_rfl⟩
  exact ((two.add low).mul p).add low

lemma upper_local (size : m≤2^f) : localFee b m≤2^(805*(b+1)+f) := by
  have p : Upper b 168 (2^(168*(b+1))) := ⟨le_rfl⟩
  have selected : Linear b 634 f (selectedFee b m) :=
    (upper_basic size).mul (p.mul ((Upper.const 2).add (upper_decision b)))
  have turn : Linear b 802 f (turnFee b m) := selected.mul p
  exact (turn.mul (Upper.const 2)).add selected

def comparisonPrice (r b f g : ℕ) := 4000000*(r+1)*(b+1)+2*f+2*g

lemma compare_bound (r b f g : ℕ) :
    markPrice r b (805*(b+1)+f) g ≤ comparisonPrice r b f g := by
  unfold markPrice comparisonPrice
  nlinarith only [Nat.zero_le r,Nat.zero_le b,Nat.zero_le (r*b),Nat.zero_le (r^2),
    Nat.zero_le (r^2*b)]

end
end DFA.Stream
