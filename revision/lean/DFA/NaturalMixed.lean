import DFA.NaturalProducts
import DFA.Costs
import DFA.Grid

/-!
# Recognizing a cycle and building the natural mixed identity
-/

/-! Concatenate all possible conditional cycles. Exactly one contributes,
also on inputs with several components or cycles outside the names. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E I : Type} [Fintype E] [DecidableEq E] {n : ℕ}

lemma single_winner (pick : Perm E → I) (u : Perm E → Perm E)
    (test : ∀ i, slots n (fun g => if pick g=i then u g else 1)) (s : Finset I) :
    slots (s.card*n) (fun g => if pick g ∈ s then u g else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [not_mem_empty,↓reduceIte]
    exact idle _
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi,Nat.succ_mul]
    have h := ih.mul (test i)
    convert h using 1
    funext g
    rw [Pi.mul_apply]
    by_cases e : pick g=i
    · simp [e,hi]
    simp [e]

lemma assemble_one [Fintype I] (pick : Perm E → I) (u : Perm E → Perm E)
    (test : ∀ i, slots n (fun g => if pick g=i then u g else 1)) :
    slots (Fintype.card I*n) u := by
  simpa only [card_univ,mem_univ,↓reduceIte] using single_winner pick u test univ

lemma one_cycle (sz : 8≤Fintype.card E) {a b : Perm E} (ha : a.IsThreeCycle)
    (hb : b.IsThreeCycle) (L : ℕ) :
    slots (framePrice (Fintype.card E)) (chosen a b L) := by
  have cap := card_union_le a.support b.support
  rw [ha.card_support,hb.card_support] at cap
  obtain ⟨S,sub,size⟩ := exists_superset_card_eq (cap.trans (by decide : 3+3≤8)) sz
  let x : allowed S := ⟨a,ha.sign,fun _ h => sub (mem_union_left _ h)⟩
  let y : allowed S := ⟨b,hb.sign,fun _ h => sub (mem_union_right _ h)⟩
  exact conditional_cycle size x y (fun h => by
    have e := ha.card_support
    rw [show a=1 from h,support_one,card_empty] at e
    omega) L

lemma fixed_cycle (sz : 8≤Fintype.card E) {a : Perm E} (ha : a.IsThreeCycle) :
    slots (framePrice (Fintype.card E)) (fun _ => a) := by
  convert one_cycle sz ha ha 0 using 1
  funext g
  simp [chosen]

def cyclePrice (k : ℕ) := k^3 * framePrice k

theorem inverse_cycle (sz : 8≤Fintype.card E) {a : Perm E} (ha : a.IsThreeCycle) (L : ℕ) :
    slots (cyclePrice (Fintype.card E)) (fun g => MulAut.conj ((g^L)⁻¹) a) := by
  let T := ↥(cycles E)
  let u : Perm E → Perm E := fun g => MulAut.conj ((g^L)⁻¹) a
  have hu (g) : (u g).IsThreeCycle := by
    rw [← card_support_eq_three_iff]
    exact (card_support_conj (σ:=(g^L)⁻¹) (τ:=a)).trans ha.card_support
  let p : Perm E → T := fun g => ⟨⟨u g,(hu g).mem_alternatingGroup⟩,hu g⟩
  refine slots.pad (assemble_one p u ?_) (Nat.mul_le_mul_right _ (tag_bound sz))
  intro b
  have eq : (fun g => if p g=b then u g else 1) = chosen a b.val.val L := by
    funext g
    have iff : MulAut.conj (g^L) b.val.val=a ↔ p g=b := by
      constructor
      · intro e
        refine Subtype.ext (Subtype.ext ?_)
        change MulAut.conj ((g^L)⁻¹) a=b.val.val
        rw [← e,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
      rintro rfl
      change MulAut.conj (g^L) (MulAut.conj ((g^L)⁻¹) a)=a
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
    rw [chosen,if_congr iff rfl rfl]
    split
    · rename_i e
      exact congrArg (fun z : T => z.val.val) e
    rfl
  convert one_cycle sz ha b.property L using 1
  funext g
  rw [← eq]
  by_cases e : p g=b <;> simp [e]

end
end DFA.Frame

/-! Reuse the short signed reading word with the unknown conjugator
set to g^(-L). Its generators and their inverses can now all be made
in fresh physical intervals. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt Sampling Mixed Control
variable {E G : Type} [Fintype E] [DecidableEq E] [Group G] {d n : ℕ} {S : Set G} {x : G}

lemma from_signed (f : G →* (Perm E → Perm E)) (h : Cost S d x)
    (hs : ∀ z ∈ S, slots n (f z) ∧ slots n (f z⁻¹)) :
    slots (d*n) (f x) := by
  obtain ⟨w,rfl,le,ok⟩ := h
  apply slots.pad _ (Nat.mul_le_mul_right n le)
  clear le
  induction w with
  | nil => rw [List.prod_nil,map_one]; exact idle _
  | cons t w ih =>
    have slot : slots n (f t) := by
      rcases ok t List.mem_cons_self with e|e
      · exact (hs t e).1
      simpa only [inv_inv] using (hs _ e).2
    rw [List.prod_cons,map_mul,List.length_cons,Nat.succ_mul,add_comm]
    exact slot.mul (ih fun z hz => ok z (List.mem_cons_of_mem _ hz))

def ask (E : Type) [Fintype E] [DecidableEq E] (L : ℕ) :
    alternatingGroup E →* (Perm E → Perm E) where
  toFun a g := MulAut.conj ((g^L)⁻¹) a.val
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma ask_slots (sz : 8≤Fintype.card E) (L : ℕ) (a : alternatingGroup E) :
    slots (Fintype.card E * cyclePrice (Fintype.card E)) (ask E L a) := by
  apply from_signed _ (cycle_diameter a)
  intro z hz
  have t : z.val.IsThreeCycle := hz
  exact ⟨inverse_cycle sz t L,inverse_cycle sz t.inv L⟩

def destination {L : ℕ} (even : Even L) (g : Perm E) : alternatingGroup E :=
  ⟨(g^L)⁻¹,mem_alternatingGroup.mpr (by
    obtain ⟨t,rfl⟩ := even
    rw [map_inv,pow_add,map_mul,Int.units_mul_self,inv_one])⟩

def readMap (E : Type) [Fintype E] [DecidableEq E] {L : ℕ} (even : Even L) :
    (alternatingGroup E → alternatingGroup E) →* (Perm E → Perm E) where
  toFun w g := (w (destination even g)).val
  map_one' := rfl
  map_mul' _ _ := rfl

lemma marked_query {L : ℕ} (even : Even L) {w : alternatingGroup E → alternatingGroup E}
    (hw : w ∈ chunk (layers (alternatingGroup E)) 0 2) :
    ∃ t a, readMap E even w = ask E t a := by
  obtain ⟨j,hj,mem⟩ := hw
  obtain ⟨a,rfl⟩ := MonoidHom.mem_range.mp mem
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · refine ⟨0,a,?_⟩
    funext g
    change (MulAut.conj ((destination even g)^(0+0)) a).val =
      MulAut.conj ((g^0)⁻¹) a.val
    rw [Nat.zero_add,pow_zero,pow_zero,inv_one,map_one,map_one,MulAut.one_apply,MulAut.one_apply]
  refine ⟨L,a,?_⟩
  funext g
  change (MulAut.conj ((destination even g)^(0+1)) a).val = MulAut.conj ((g^L)⁻¹) a.val
  rw [Nat.zero_add,pow_one]
  rfl

theorem power_slots (sz : 8≤Fintype.card E) {L : ℕ} (even : Even L)
    (read : ReadCost (alternatingGroup E) d) :
    slots (d * (Fintype.card E * cyclePrice (Fintype.card E)))
      (fun g : Perm E => (g^L)⁻¹) := by
  apply from_signed (readMap E even) read
  intro w hw
  obtain ⟨t,a,e⟩ := marked_query even hw
  rw [map_inv,e,← map_inv]
  exact ⟨ask_slots sz t a,ask_slots sz t a⁻¹⟩

end
end DFA.Frame

/-! Polynomial-in-degree mixed identities at every sufficiently large
even length. The constants are even, move at most eight points and
have identity in the last position. The variable can be odd. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt Sampling Mixed Control Ranking
variable {E : Type} [Fintype E] [DecidableEq E] {L d n : ℕ}

lemma finish_slots (program : slots n (fun g : Perm E => (g^L)⁻¹)) (large : n<L) :
    ∃ c : ℕ → Perm E, (∀ j, small (c j)) ∧ c (L-1)=1 ∧
      ∀ g, Mixed.evaluate g c L=1 := by
  obtain ⟨a,ha,e⟩ := program 1
  let c (i : ℕ) := if i<n then a i else 1
  have last (i) (hi : n ≤ i) : c i=1 := if_neg (not_lt.mpr hi)
  have eq : realize c n=(fun g : Perm E => (g^L)⁻¹) := by
    apply Eq.trans _ e
    apply prod_agree
    intro i hi
    simp only [c,if_pos hi]
  refine ⟨c,?_,last _ (by omega),?_⟩
  · intro j
    by_cases hj : j<n
    · simpa only [c,if_pos hj] using ha j hj
    rw [last _ (by omega)]
    exact ⟨map_one _,by simp⟩
  intro g
  rw [telescope,pad large.le last,eq]
  exact inv_mul_cancel _

def mixedPrice (k : ℕ) := readingPrice k * (k * cyclePrice k)

theorem natural_mixed (size : 8≤d) (even : Even L) (large : mixedPrice d<L) :
    ∃ c : ℕ → Perm (Fin d), (∀ j, sign (c j)=1 ∧ (c j).support.card ≤ 8) ∧
      c (L-1)=1 ∧ ∀ g, Mixed.evaluate g c L=1 := by
  have h := power_slots (E:=Fin d) (by simpa) even (natural_read size)
  rw [Fintype.card_fin] at h
  exact finish_slots h large

lemma eval_underlying (z : alternatingGroup E) (c : ℕ → alternatingGroup E) (n : ℕ) :
    (Mixed.evaluate z c n).val = Mixed.evaluate z.val (fun j => (c j).val) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval_more,eval_more,Subgroup.coe_mul,Subgroup.coe_mul,ih]

theorem alternating_mixed (size : 8≤d) (even : Even L) (large : mixedPrice d<L) :
    ∃ c : ℕ → A d, (∀ j, (c j).val.support.card ≤ 8) ∧ c (L-1)=1 ∧
      ∀ g, Mixed.evaluate g c L=1 := by
  obtain ⟨c,good,last,law⟩ := natural_mixed size even large
  let a (j : ℕ) : A d := ⟨c j,mem_alternatingGroup.mpr (good j).1⟩
  refine ⟨a,fun j => (good j).2,Subtype.ext last,?_⟩
  intro g
  apply Subtype.ext
  rw [eval_underlying]
  exact law g.val

end
end DFA.Frame

/-! A single even duration works for every natural degree through 2^r. -/
namespace DFA.Bounds
noncomputable section
open Sampling Ranking Frame
variable {a b x r y k d : ℕ}

lemma upper_product (u : Upper r a x) (v : Upper r b y) :
    Upper r (3*a+2*b+12) (productCost x y) := by
  have h := u.mul (v.mul ((v.times 2).add (((u.plus.pow 2).times 4).mul (v.times 4).plus)))
  exact h.mono (by omega)

lemma upper_fee (u : Upper r 1 k) (v : Upper r a x) :
    Upper r (41+a) (fee k x) := by
  have h := ((upper_product (u.pow 6) (u.right 4)).mul v).plus
  exact h.mono (by omega)

lemma upper_reading (u : Upper r 1 k) : Upper r 168 (readingPrice k) :=
  u.mul (upper_fee u (u.mul (upper_fee u
    (u.mul (upper_fee u (upper_fee u (Upper.const 1)))))))

lemma upper_frame (u : Upper r 1 k) : Upper r 1458 (framePrice k) := by
  have l : Upper r 146 (logBound k) := (u.mul u).mul (u.plus.pow 72)
  have p : Upper r 8 (polyDiam k) := (u.mul ((u.pow 3).times 2).plus).add (u.right 4)
  have m := (upper_product l p).plus
  exact ((((l.plus.mul (m.times 2)).mul l.plus).times 2).mono (by decide))

lemma upper_mixed (u : Upper r 1 k) : Upper r 1630 (mixedPrice k) :=
  (upper_reading u).mul (u.mul ((u.pow 3).mul (upper_frame u)))

def naturalDuration (r : ℕ) := 2*2^(1630*(r+1))+1

lemma upper_duration (r : ℕ) : Upper r 1633 (naturalDuration r) :=
  ((Upper.mk (a:=1630) (r:=r) le_rfl).times 2).plus

theorem uniform_mixed (low : 8≤d) (high : d≤2^r) :
    ∃ c : ℕ → A d, ∀ g, Mixed.evaluate g c (naturalDuration r+1)=1 := by
  have even : Even (naturalDuration r+1) :=
    ⟨2^(1630*(r+1))+1,by unfold naturalDuration; ring⟩
  have large : mixedPrice d < naturalDuration r+1 := by
    have h := (upper_mixed (Upper.initial high)).out
    unfold naturalDuration
    omega
  obtain ⟨c,_,_,h⟩ := alternating_mixed low even large
  exact ⟨c,h⟩

end
end DFA.Bounds

/-! Reading an arbitrary fixed power by conjugation on a small
stable family. The word bound does not involve the exponent. -/
namespace DFA.Signals
noncomputable section
open Classical Selector Sampling Control Rows Alt Ranking Bounds
variable {G Y : Type} [Group G] {T : Set (Y → G)} {S Z : Set G}
  {m n d b L e u r : ℕ} {x : Y → G}

def powerPrice (L b d e u : ℕ) := e*(1+u*orbitPrice L b d)

theorem power_read [Fintype Z] (test : Tests G b) (bp : 0<b)
    (cl : ClosedTargets S) (diam : Diameter S d)
    (stable : Stable Z) (small : Fintype.card Z≤L) (span : Diameter Z u)
    (read : ReadCost G e) : Powers G (powerPrice L b d e u) := by
  intro Y T m x k pos h p
  have act (z : G) : Cost T (u*(orbitPrice L b d*m)) (action (x^p) z) := by
    apply Cost.bind (Cost.project (span z) (action (x^p)))
    rintro _ ⟨y,hy,rfl⟩
    exact one_orbit k pos h test bp cl diam stable hy small p
  rw [powerPrice,Nat.mul_assoc e]
  apply Cost.bind (read.project (lookupAt (x^p)))
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,l⟩ := observe (x^p) hy
  rw [Nat.add_mul 1,one_mul,Nat.mul_assoc u]
  rcases l with l|l
  · rw [l]
    exact (k.const pos z).weaken (Nat.le_add_right _ _)
  rw [l]
  exact (act z).weaken (Nat.le_add_left _ _)

def naturalPower (n : ℕ) := powerPrice (n^3) (testPrice n) n (readingPrice n) n

theorem natural_power (size : 8≤n) : Powers (A n) (naturalPower n) := by
  have diam : Diameter (cycles (Fin n)) n := by
    simpa only [Fintype.card_fin] using (cycle_diameter (E:=Fin n))
  have cl := cycles_closed (E:=Fin n) (by rw [Fintype.card_fin]; omega)
  have pos : 0<testPrice n := by
    unfold testPrice
    have := fee_pos n 1
    have : 0<n := by omega
    positivity
  intro Y T m x k mp c p
  exact power_read (natural_test size) pos cl diam (fun _ h => cycle_conj h)
    (tag_count (by omega : 5≤n)) diam (natural_read size) k mp c p

lemma upper_test (size : Upper r 1 n) : Upper r 48 (testPrice n) := by
  have one := upper_fee size (Upper.const 1)
  exact size.mul ((four_depth size.clog).mul (one.right 3))

lemma upper_power (size : Upper r 1 n) : Upper r 240 (naturalPower n) := by
  have len := size.pow 3
  have depth : 0+Nat.clog 2 (n^3)+2≤5*(r+1) := by have := len.clog; omega
  have slot := (upper_test size).mul ((len.times 2).add (Upper.const 2))
  have orb := len.mul ((len.times 2).add (size.mul ((four_depth depth).mul slot)))
  exact ((upper_reading size).mul ((Upper.const 1).add (size.mul orb))).mono (by decide)

end
end DFA.Signals

/-! A deterministic factorization of each alternating element
into n² enabled slots. An arbitrary lookup at one slot has
polynomial signed cost in constants and their conjugates. -/
namespace DFA.Signals
noncomputable section
open Classical Selector Sampling Control Rows Lookup Ranking Alt Bounds Schedule Equiv Perm
variable {G : Type} [Group G] {S : Set G} {m n : ℕ} {x y : G} {f h : ℕ → G}

def beside (m : ℕ) (f h : ℕ → G) (i : ℕ) := if i<m then f i else h (i-m)

lemma beside_product (f h : ℕ → G) (m n : ℕ) :
    product (beside m f h) (m+n) = product f m * product h n := by
  induction n with
  | zero =>
    rw [product_zero,mul_one,Nat.add_zero]
    exact prod_agree fun _ hi => if_pos hi
  | succ n ih =>
    rw [← Nat.add_assoc,product_next,ih,product_next,beside,if_neg (by omega),
      Nat.add_sub_cancel_left,mul_assoc]

lemma beside_spells (left : Spells S m f x) (right : Spells S n h y) :
    Spells S (m+n) (beside m f h) (x*y) := by
  refine ⟨fun i hi => ?_,by rw [beside_product,left.2,right.2]⟩
  unfold beside
  split
  · exact left.1 i (by assumption)
  exact right.1 _ (by omega)

def insertPart {t : Perm (Fin n)} (ht : sign t = -1) (i : Fin n) (g : A n) :=
  piece ht (sign (partialPerm g.val i.val)) (step g.val i.val)

lemma read_insert (size : 8≤n) {t : Perm (Fin n)} (ht : sign t= -1) (i : Fin n) :
    Computes (layers01 n) (insertionPrice n) (insertPart ht i) := by
  letI := alt_simple (E:=Fin n) (by simpa)
  have rc := (rank_read size i).weaken
    (Nat.le_mul_of_pos_left (rankPrice n) (by omega : 0<n))
  have c := read_label size ((prefix_sign size i).pair rc.separates)
    (Nat.mul_pos (by omega) (fee_pos _ _)) (by
      rw [Fintype.card_prod,Fintype.card_units_int,Fintype.card_fin]
      exact (Nat.mul_le_mul_right n (by omega : 2≤n)).trans (pair_limit size))
  intro F
  convert c (fun p => F (piece ht p.1 (insertAt i p.2))) using 1
  funext g
  simp only [Function.comp_apply,insertPart,step,dif_pos i.isLt]

lemma all_parts (size : 8≤n) {t : Perm (Fin n)} (ht : sign t= -1)
    (k : ℕ) (le : k≤n) :
    ∃ w : A n → ℕ → A n,
      (∀ g, Spells (cycles (Fin n)) (n*k) (w g) (corrected ht (partialPerm g.val k))) ∧
      ∀ j, Computes (layers01 n) (insertionPrice n) (fun g => w g j) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 1,fun g => ⟨by simp,?_⟩,fun j F => ?_⟩
    · rw [Nat.mul_zero,product_zero,partialPerm]
      apply Subtype.ext
      change (1:Perm (Fin n)) = switch t (sign 1) * 1
      rw [map_one,switch,if_pos rfl,one_mul]
    exact (Cost.letter ((basis size).constants (F 1))).weaken (fee_pos _ _)
  | succ k ih =>
    let i : Fin n := ⟨k,le⟩
    obtain ⟨w,ok,each⟩ := ih (by omega)
    have diam : Diameter (cycles (Fin n)) n := by
      simpa only [Fintype.card_fin] using (cycle_diameter (E:=Fin n))
    choose p hp using fun g => spells_of_cost (diam g)
    refine ⟨fun g => beside n (p (insertPart ht i g)) (w g),fun g => ?_,fun j => ?_⟩
    · rw [Nat.mul_succ,add_comm,corrected_step]
      exact beside_spells (hp _) (ok g)
    by_cases lt : j<n
    · simp only [beside,if_pos lt]
      exact (read_insert size ht i).factor (fun _ _ e => congrArg (fun z => p z j) e)
    simp only [beside,if_neg lt]
    exact each _

theorem spell_slots (size : 8≤n) :
    ∃ f : A n → ℕ → A n, (∀ g, Spells (cycles (Fin n)) (n*n) (f g) g) ∧
      Slots f (insertionPrice n*3) := by
  obtain ⟨t,ht⟩ := odd_perm (by omega : 2 ≤ n)
  obtain ⟨f,hf,price⟩ := all_parts size ht n le_rfl
  refine ⟨f,fun g => by simpa only [corrected_end] using hf g,?_⟩
  intro Y T m x k pos c j F
  exact (lift_layers (price j F) k c).weaken (three_times pos _)

end
end DFA.Signals
