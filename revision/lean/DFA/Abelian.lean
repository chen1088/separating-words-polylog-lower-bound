import DFA.Frames
import DFA.Differences

/-!
# A simultaneous identity on the abelian quotients
-/

/-! A permutation commutator fixes another point of least active
period. Lean composes permutations as functions. The relevant pair
of points is therefore a and z⁻¹ a. -/
namespace DFA.Delta
noncomputable section
open Classical Equiv Perm Function Finset
variable {E : Type} [Fintype E] {s z : Perm E} {a : E} {i k : ℕ}

def Done (s z : Perm E) (a : E) :=
  z a=a ∧ ∀ b, minimalPeriod s b < minimalPeriod s a → z b=b

def settled (s z : Perm E) := univ.filter (Done s z)

def diff (s z : Perm E) (i : ℕ) := MulAut.conj (s^i) z * z⁻¹

lemma along (s : Perm E) (i : ℕ) (x : E) :
    minimalPeriod s ((s^i) x) = minimalPeriod s x := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply,minimalPeriod_apply _,ih]
    rw [injective_iff_periodicPts_eq_univ.mp s.injective]
    exact Set.mem_univ _

omit [Fintype E] in
lemma fixes (h : minimalPeriod s a ∣ i) : (s^i) a=a :=
  isPeriodicPt_iff_minimalPeriod_dvd.mpr h

omit [Fintype E] in
lemma gain (ha : minimalPeriod s a ∣ i) (hb : minimalPeriod s (z⁻¹ a) ∣ i) :
    diff s z i a=a := by
  have fix := fixes hb
  have rev : (s^i)⁻¹ (z⁻¹ a)=z⁻¹ a := ((s^i).injective (by
    rw [Perm.apply_inv_self,fix]))
  simp only [diff,MulAut.conj_apply,Perm.mul_apply,rev,Perm.apply_inv_self,fixes ha]

lemma lower (first : ∀ b, minimalPeriod s b < minimalPeriod s a → z b=b)
    (i : ℕ) : ∀ b, minimalPeriod s b < minimalPeriod s a → diff s z i b=b := by
  intro b hb
  have prev : minimalPeriod s ((s^i)⁻¹ b)=minimalPeriod s b := by
    have e := along s i ((s^i)⁻¹ b)
    rw [Perm.apply_inv_self] at e
    exact e.symm
  have eq := first _ (prev.trans_lt hb)
  have fixed : z⁻¹ b=b := z.injective (by rw [Perm.apply_inv_self,first _ hb])
  simp only [diff,MulAut.conj_apply,Perm.mul_apply,fixed,eq,Perm.apply_inv_self]

lemma progress (ne : z≠1) (size : Fintype.card E ≤ k) (s : Perm E) :
    ∃ i, 0 < i ∧ i ≤ k*k ∧ (settled s z).card < (settled s (diff s z i)).card := by
  obtain ⟨v,hv⟩ := Alt.moved ne
  obtain ⟨a,ha,least⟩ := exists_min_image z.support (minimalPeriod s)
    ⟨v,mem_support.mpr hv⟩
  have first (x) (hx : minimalPeriod s x < minimalPeriod s a) : z x=x :=
    not_mem_support.mp (fun g => (not_le_of_gt hx) (least x g))
  let i := minimalPeriod s a * minimalPeriod s (z⁻¹ a)
  have left : minimalPeriod s a ∣ i := dvd_mul_right _ _
  have right : minimalPeriod s (z⁻¹ a) ∣ i := dvd_mul_left _ _
  have lo := lower first i
  refine ⟨i,Nat.mul_pos (Frame.min_pos _ _) (Frame.min_pos _ _),
    Nat.mul_le_mul (minimalPeriod_le_card.trans size) (minimalPeriod_le_card.trans size),
    card_lt_card ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨fix,below⟩ := (mem_filter.mp hx).2
    have u : minimalPeriod s x ≤ minimalPeriod s a :=
      le_of_not_gt fun bad => mem_support.mp ha (below _ bad)
    refine mem_filter.mpr ⟨mem_univ _,?_,fun b hb => lo _ (hb.trans_le u)⟩
    rcases u.eq_or_lt with e|e
    · have inv : z⁻¹ x=x := z.injective (by rw [Perm.apply_inv_self,fix])
      apply gain <;> simpa only [inv,e] using left
    exact lo _ e
  intro h
  have yes : a∈settled s (diff s z i) := mem_filter.mpr ⟨mem_univ _,gain left right,lo⟩
  exact mem_support.mp ha (mem_filter.mp (h yes)).2.1

end
end DFA.Delta

/-! The differences on sequences in a commutative group commute.
One universal list can therefore be used even if successive useful
step sizes depend on the input. We write the image group multiplicatively. -/
namespace DFA.Delta
noncomputable section
open Classical
variable {A : Type} [CommGroup A]

def step (i : ℕ) (u : ℕ → A) := fun t => u (t+i)*(u t)⁻¹

def run : List ℕ → (ℕ → A) → (ℕ → A)
  | [],u => u
  | i::w,u => run w (step i u)

lemma steps_swap (i j : ℕ) (u : ℕ → A) : step i (step j u) = step j (step i u) := by
  funext t
  simp only [step,mul_inv_rev,inv_inv,Nat.add_assoc,Nat.add_comm i j]
  simp only [mul_assoc,mul_comm,mul_left_comm]

lemma step_one (i : ℕ) : step i (1 : ℕ → A)=1 := by
  funext t
  simp [step]

lemma run_one (p : List ℕ) : run p (1 : ℕ → A)=1 := by
  induction p with
  | nil => rfl
  | cons i w ih => rw [run,step_one,ih]

lemma run_more (p q : List ℕ) (u : ℕ → A) : run (p++q) u=run q (run p u) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p ih => rw [List.cons_append,run,run,ih]

lemma pass (p : List ℕ) (i : ℕ) (u : ℕ → A) : run p (step i u) = step i (run p u) := by
  induction p generalizing u with
  | nil => rfl
  | cons j p ih => rw [run,run,steps_swap j i,ih]

lemma exchange (p q : List ℕ) (u : ℕ → A) : run q (run p u) = run p (run q u) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p ih => rw [run,run,ih,pass]

lemma take_first {i : ℕ} {p q : List ℕ} {u : ℕ → A} (mem : i ∈ p)
    (kill : run q (step i u)=1) : run (p++q) u=1 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  rw [run_more,run_more,run,← pass,exchange (u:=step i u) a b,exchange a q,exchange b q,
    kill,run_one,run_one]

def menu (k : ℕ) := (List.range (k*k)).map Nat.succ

lemma menu_mem {i k : ℕ} (lo : 0 < i) (hi : i≤k*k) : i∈menu k := by
  rcases i with _|i
  · omega
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

def prescription (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => menu k ++ prescription k n

end
end DFA.Delta

/-! An integral finite-difference annihilator on every abelian image.
The kernel of π need not be invariant under the normalizing permutation. -/
namespace DFA.Delta
noncomputable section
open Classical Equiv Perm Finset
variable {H A E : Type} [Group H] [CommGroup A] {k : ℕ}

def signal (α : MulAut H) (π : H →* A) (z : H) := fun t : ℕ => π ((α^t) z)

lemma step_signal (α : MulAut H) (π : H →* A) (z : H) (i : ℕ) :
    step i (signal α π z) = signal α π ((α^i) z * z⁻¹) := by
  funext t
  simp only [step,signal,pow_add,MulAut.mul_apply,map_mul,map_inv]

lemma signal_one (α : MulAut H) (π : H →* A) : signal α π 1=1 := by
  funext t
  simp [signal]

variable [Fintype E] {s : Perm E} {U : Subgroup (Perm E)}

def act (U : Subgroup (Perm E)) (s : Perm E) (hs : s ∈ U.normalizer) :=
  U.normalizerMonoidHom ⟨s,hs⟩

omit [Fintype E] in
lemma action (hs : s ∈ U.normalizer) (z : U) (i : ℕ) :
    (((act U s hs)^i) z).val = MulAut.conj (s^i) z.val := by
  rw [act,← map_pow]
  rfl

lemma rounds (size : Fintype.card E ≤ k) (hs : s ∈ U.normalizer) (π : U →* A) (n : ℕ)
    (z : U) (enough : k ≤ n+(settled s z.val).card) :
    run (prescription k n) (signal (act U s hs) π z)=1 := by
  induction n generalizing z with
  | zero =>
    by_cases e : z=1
    · rw [e,signal_one,run_one]
    obtain ⟨_,_,_,better⟩ := progress (z:=z.val) (fun h => e (Subtype.ext h)) size s
    have hi := better.trans_le (card_le_univ _)
    omega
  | succ n ih =>
    by_cases e : z=1
    · rw [e,signal_one,run_one]
    obtain ⟨i,lo,hi,better⟩ := progress (z:=z.val) (fun h => e (Subtype.ext h)) size s
    rw [prescription]
    apply take_first (menu_mem lo hi)
    rw [step_signal]
    apply ih
    rw [Subgroup.coe_mul,action,Subgroup.coe_inv]
    unfold diff at better
    omega

theorem annihilator (size : Fintype.card E ≤ k) (hs : s ∈ U.normalizer) (π : U →* A) (z : U) :
    run (prescription k k) (signal (act U s hs) π z)=1 :=
  rounds size hs π k z (Nat.le_add_right _ _)

end
end DFA.Delta

/-! A common list of nonnegative coefficient vectors. Each vector is
encoded by a word in r symbols, one for each initial entry of a difference
list. All input dependence is in the values of the r symbols. -/
namespace DFA.Delta
noncomputable section
open Classical NormalWords
variable {A : Type} [CommGroup A] {m d : ℕ}

def encode (hm : 0<m) (b : ℕ → List (Fin d)) (t : ℕ) : List (Fin (m+d)) :=
  if ht : t<m then [Fin.castAdd d ⟨t,ht⟩]
  else encode hm b (t-m) ++ (b (t-m)).map (Fin.natAdd m)
termination_by t
decreasing_by omega

def adjoin (m : ℕ) (u : ℕ → A) (v : Fin d → A) : Fin (m+d) → A :=
  Fin.addCases (motive:=fun _ => A) (fun i => u i.val) v

lemma read_right (m : ℕ) (u : ℕ → A) (v : Fin d → A) (w : List (Fin d)) :
    val (adjoin m u v) (w.map (Fin.natAdd m)) = val v w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,val_cons,val_cons,ih,adjoin,Fin.addCases_right]

lemma read_all (hm : 0<m) (b : ℕ → List (Fin d)) (u : ℕ → A) (v : Fin d → A)
    (h : ∀ t, val v (b t)=step m u t) (t : ℕ) :
    val (adjoin m u v) (encode hm b t)=u t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [encode]
    split
    · rw [val_cons,val_nil,mul_one,adjoin,Fin.addCases_left]
    rename_i hi
    have le : m≤t := by omega
    rw [val_append,ih (t-m) (by omega),read_right,h,step,Nat.sub_add_cancel le,
      mul_comm _ (_ * _),inv_mul_cancel_right]

theorem code (p : List ℕ) (hp : ∀ i∈p, 0 < i) :
    ∃ b : ℕ → List (Fin p.sum), ∀ (G : Type) [CommGroup G] (u : ℕ → G),
      run p u=1 → ∃ v : Fin p.sum → G, ∀ t, val v (b t)=u t := by
  induction p with
  | nil =>
    refine ⟨fun _ => [],?_⟩
    intro G _ u eq
    rw [show u=1 from eq]
    exact ⟨1,fun _ => rfl⟩
  | cons m p ih =>
    obtain ⟨b,hb⟩ := ih fun i hi => hp i (List.mem_cons_of_mem _ hi)
    have pos := hp m List.mem_cons_self
    rw [List.sum_cons]
    refine ⟨encode pos b,?_⟩
    intro G _ u h
    obtain ⟨v,hv⟩ := hb G (step m u) h
    exact ⟨adjoin m u v,read_all pos b u v hv⟩

end
end DFA.Delta

/-! A mask is recorded by the residues, modulo a common exponent, of
the multiplicities in its formal sum of symbols. -/
namespace DFA.Delta
noncomputable section
open Classical NormalWords Finset
variable {G : Type} [CommGroup G] {d M : ℕ}

lemma multiplicity (v : Fin d → G) (w : List (Fin d)) :
    val v w = ∏ i, v i ^ w.count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [val_cons,ih]
    have e (i : Fin d) : v i ^ (a::w).count i =
        v i ^ w.count i * (if a=i then v i else 1) := by
      by_cases h : a=i <;> simp [List.count_cons,h,pow_add]
    simp only [e,prod_mul_distrib,prod_ite_eq,mem_univ,↓reduceIte]
    rw [mul_comm]

def residues (pos : 0<M) (w : List (Fin d)) (i : Fin d) : Fin M :=
  ⟨w.count i % M,Nat.mod_lt _ pos⟩

lemma same_residues (pos : 0<M) (ex : ∀ z : G, z^M=1) (v : Fin d → G)
    {u w : List (Fin d)} (same : residues pos u=residues pos w) :
    val v u = val v w := by
  rw [multiplicity,multiplicity]
  apply prod_congr rfl
  intro i _
  exact pow_eq_pow_iff_modEq.mpr ((show u.count i ≡ w.count i [MOD M] from
    congrArg Fin.val (congrFun same i)).of_dvd (orderOf_dvd_iff_pow_eq_one.mpr (ex _)))

def mask {H : Type} [Group H] (u : ℕ → H) (t : ℕ) : List Bool → H
  | [] => 1
  | a::w => (if a then u t else 1)*mask u (t+1) w

def emit (b : ℕ → List (Fin d)) (t : ℕ) : List Bool → List (Fin d)
  | [] => []
  | a::w => (if a then b t else []) ++ emit b (t+1) w

lemma emit_value {u : ℕ → G} {v : Fin d → G} {b : ℕ → List (Fin d)}
    (ok : ∀ t, val v (b t) = u t) (t : ℕ) (w : List Bool) :
    val v (emit b t w) = mask u t w := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    rw [emit,mask,val_append,ih]
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte,ok,val_nil]

theorem collide (b : ℕ → List (Fin d)) (pos : 0<M) {L : ℕ} (room : M^d<2^L) :
    ∃ p q : List Bool, p≠q ∧ p.length=L ∧ q.length=L ∧
      residues pos (emit b 0 p)=residues pos (emit b 0 q) := by
  let f := fun a : Fin L → Bool => residues pos (emit b 0 (List.ofFn a))
  have no : ¬ Function.Injective f := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
    exact (not_le_of_gt room) le
  unfold Function.Injective at no
  push_neg at no
  obtain ⟨p,q,e,ne⟩ := no
  exact ⟨List.ofFn p,List.ofFn q,List.ofFn_injective.ne ne,List.length_ofFn,List.length_ofFn,e⟩

end
end DFA.Delta

/-! A fixed pair of distinct masks of length at most k^7+1.
Only the alphabet size k and not the permutation assignment or the
target abelian group enters into the choice. -/
namespace DFA.Delta
noncomputable section
open Classical Equiv Perm NormalWords
variable {E : Type} [Fintype E] {k n i : ℕ}

lemma menu_bounds (hi : i∈menu k) : 0 < i ∧ i≤k*k := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact ⟨Nat.succ_pos _,List.mem_range.mp hj⟩

lemma allowed (hi : i∈prescription k n) : 0 < i := by
  induction n with
  | zero => simp [prescription] at hi
  | succ n ih =>
    rw [prescription,List.mem_append] at hi
    exact hi.elim (fun h => (menu_bounds h).1) ih

lemma menu_sum (k : ℕ) : (menu k).sum ≤ k*k*(k*k) := by
  have h := List.sum_le_card_nsmul (menu k) (k*k) fun _ e => (menu_bounds e).2
  simpa only [smul_eq_mul,menu,List.length_map,List.length_range] using h

lemma prescription_sum (k n : ℕ) :
    (prescription k n).sum ≤ n*(k*k*(k*k)) := by
  induction n with
  | zero => simp [prescription]
  | succ n ih =>
    rw [prescription,List.sum_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (menu_sum k)

def span (k : ℕ) := k*k*(prescription k k).sum + 1

theorem span_bound (k : ℕ) : span k ≤ k^7 + 1 := by
  rw [span]
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_left _ (prescription_sum k k)).trans_eq (by
    simp only [pow_succ,pow_zero,one_mul,mul_assoc])

lemma room (k : ℕ) : k.factorial^(prescription k k).sum < 2^(span k) := by
  have h := Frame.one_cost (E:=Fin k)
  rw [Fintype.card_perm,Fintype.card_fin] at h
  refine (Nat.pow_le_pow_left h _).trans_lt ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem universal (k : ℕ) :
    ∃ p q : List Bool, p≠q ∧ p.length=span k ∧ q.length=span k ∧
      ∀ (G : Type) [CommGroup G] (u : ℕ → G),
        (∀ z : G, z^k.factorial=1) → run (prescription k k) u=1 →
        mask u 0 p = mask u 0 q := by
  obtain ⟨b,h⟩ := code (prescription k k) (fun _ => allowed)
  obtain ⟨p,q,ne,l,r,eq⟩ := collide b (Nat.factorial_pos _) (room k)
  refine ⟨p,q,ne,l,r,?_⟩
  intro G _ u ex ok
  obtain ⟨v,hv⟩ := h G u ok
  rw [← emit_value hv,← emit_value hv]
  exact same_residues _ ex _ eq

lemma order_bound (size : Fintype.card E≤k) {U : Subgroup (Perm E)} (z : U) : z^k.factorial=1 := by
  have h : Fintype.card (Perm E) ∣ k.factorial := by
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial size
  obtain ⟨n,hn⟩ := h
  apply Subtype.ext
  rw [Subgroup.coe_pow,hn,pow_mul,pow_card_eq_one,one_pow]
  rfl

end
end DFA.Delta

/-! Convert the common residue collision to actual words. The
variables a x and a y are arbitrary permutations, possibly equal. -/
namespace DFA.Delta
noncomputable section
open Classical Equiv Perm NormalWords
variable {H G E X : Type} [Group H] [Group G]

lemma mask_map (π : H →* G) (u : ℕ → H) (t : ℕ) (w : List Bool) :
    π (mask u t w)=mask (π ∘ u) t w := by
  induction w generalizing t with
  | nil => exact map_one π
  | cons i w ih =>
    rw [mask,mask,map_mul,ih]
    cases i <;> simp

def pair (x y : X) (b : Bool) := if b then y else x

lemma pair_inj {x y : X} (ne : x≠y) : Function.Injective (pair x y) := by
  rintro (_|_) (_|_) h <;> simp [pair,ne,ne.symm] at *

variable [Fintype E] (a : X → Perm E) (x y : X)

def sequence (t : ℕ) : differences a x :=
  (act _ (a x) (diff_normal _ _ (letter_mem _ x)) ^ t)
    ⟨a y * (a x)⁻¹,diff_letter a x y⟩

lemma sequence_val (t : ℕ) :
    (sequence a x y t).val = (a x)^t * (a y*(a x)⁻¹) * ((a x)^t)⁻¹ := by
  rw [sequence,action,MulAut.conj_apply]

lemma next (t : ℕ) (i : Bool) :
    (a x)^t * a (pair x y i) =
      ((if i then sequence a x y t else 1) : differences a x).val * (a x)^(t+1) := by
  cases i
  · simp [pair,pow_succ]
  simp only [pair,↓reduceIte,sequence_val,pow_succ,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

lemma expand (t : ℕ) (w : List Bool) :
    (a x)^t * val a (w.map (pair x y)) =
      (mask (sequence a x y) t w).val * (a x)^(t+w.length) := by
  induction w generalizing t with
  | nil => simp [mask]
  | cons i w ih =>
    rw [List.map_cons,val_cons,← mul_assoc,next,mul_assoc,ih,mask,Subgroup.coe_mul,
      mul_assoc,List.length_cons,show t+(w.length+1)=t+1+w.length by omega]

lemma actual (w : List Bool) :
    val a (w.map (pair x y)) =
      (mask (sequence a x y) 0 w).val * (a x)^w.length := by
  simpa using expand a x y 0 w

lemma compare_masks (p q : List Bool) (eq : p.length=q.length) :
    val a (q.map (pair x y)) * (val a (p.map (pair x y)))⁻¹ =
      (mask (sequence a x y) 0 q * (mask (sequence a x y) 0 p)⁻¹).val := by
  rw [actual,actual,eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
    Subgroup.coe_mul,Subgroup.coe_inv]

end
end DFA.Delta

/-! One literal comparison, chosen before the point set, permutation
assignment or homomorphism, kills all abelian images of the difference
group. Compose with the common positive normal replacement. -/
namespace DFA.Delta
noncomputable section
open Classical Equiv Perm NormalWords
variable {I X G E : Type} [Group G] {k : ℕ}

/-- Test arbitrary homomorphisms, including those not onto. -/
def AbelianZero (H : Subgroup G) (w : G) :=
  ∀ (A : Type) [CommGroup A] (π : H →* A) (hw : w∈H), π ⟨w,hw⟩=1

theorem abelian_pair (k : ℕ) {x y : X} (ne : x≠y) :
    ∃ u v : List X, u≠v ∧ u.length=v.length ∧ u.length≤k^7+1 ∧
      ∀ (E : Type) [Fintype E], Fintype.card E ≤ k →
        ∀ a : X → Perm E, AbelianZero (differences a x) (val a v * (val a u)⁻¹) := by
  obtain ⟨p,q,d,l,r,same⟩ := universal k
  have eq := l.trans r.symm
  refine ⟨p.map (pair x y),q.map (pair x y),(List.map_injective_iff.mpr (pair_inj ne)).ne d,
    by simpa only [List.length_map] using eq,by rw [List.length_map,l]; exact span_bound _,?_⟩
  intro E _ size a A _ π hw
  have ex : ∀ z : π.range, z^k.factorial=1 := by
    intro z
    obtain ⟨u,rfl⟩ := π.rangeRestrict_surjective z
    rw [← map_pow,order_bound size,map_one]
  have good := same π.range (π.rangeRestrict ∘ sequence a x y) ex
    (annihilator size (diff_normal a x (letter_mem a x)) π.rangeRestrict
      ⟨_,diff_letter a x y⟩)
  rw [← mask_map,← mask_map] at good
  have e : (⟨val a (q.map (pair x y)) * (val a (p.map (pair x y)))⁻¹,hw⟩ : differences a x) =
      mask (sequence a x y) 0 q * (mask (sequence a x y) 0 p)⁻¹ :=
    Subtype.ext (compare_masks a x y p q eq)
  rw [e,map_mul,map_inv,mul_inv_eq_one]
  exact congrArg Subtype.val good.symm

/-- The same replacement alphabet works on the full prescribed family.
The new difference subgroup is normal in the old one. -/
theorem abelian_replacement [Fintype X] [Fintype E] (k R q : ℕ)
    (size : Fintype.card E≤k) (hc : Fintype.card (Perm E)≤2^R) (T : Finset I)
    (ht : T.card≤2^q) (a : I → X → Perm E) {x y : X} (ne : x≠y) :
    ∃ letters : Fin (trials R q+1) → List X, Function.Injective letters ∧
      (∀ j, (letters j).length = (letters 0).length) ∧
      (letters 0).length ≤ trials R q * (budget (Fintype.card X) R + (k^7+1)) ∧
      ∀ i ∈ T, let H := differences (a i) x
               let U := differences (val (a i) ∘ letters) 0
               U ≤ H ∧ H ≤ U.normalizer ∧
               ∀ (A : Type) [CommGroup A], Kills H U A := by
  obtain ⟨u,v,d,eq,l,kill⟩ := abelian_pair k ne
  obtain ⟨letters,inj,same,h,works⟩ := quotient_replacement R q hc T ht a x u v d eq
  refine ⟨letters,inj,same,h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left l _)),?_⟩
  intro i hi
  obtain ⟨small,stable,all⟩ := works i hi
  exact ⟨small,stable,fun A _ => all A (fun π _ => kill E size (a i) A π)⟩

end
end DFA.Delta
