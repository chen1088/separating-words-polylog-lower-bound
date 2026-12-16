import DFA.OrbitMixing
import DFA.SupportSplit
import DFA.Tests

/-!
# From a small support to short expressions for all even permutations
-/

/-! A commutator reduces the support whenever two supports have a
sufficiently small intersection. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {u v : Perm E}

def bracket (u v : Perm E) := (v*u)⁻¹ * (u*v)

lemma bracket_even (u v : Perm E) : bracket u v ∈ alternatingGroup E := by
  rw [mem_alternatingGroup,bracket,map_mul,map_inv,map_mul,map_mul,
    mul_comm (sign v),inv_mul_cancel]

omit [Fintype E] [DecidableEq E] in
lemma bracket_ne {x : E} (mv : v x ≠ x) (keep : v (u x) = u x) :
    bracket u v ≠ 1 := by
  intro eq
  rw [bracket,inv_mul_eq_one] at eq
  exact mv (u.injective ((DFunLike.congr_fun eq x).symm.trans keep))

lemma bracket_moved (x : E) :
    x ∈ (bracket u v).support ↔ u (v x) ≠ v (u x) := by
  rw [mem_support,bracket,Perm.mul_apply]
  change (v*u).symm ((u*v) x) ≠ x ↔ _
  rw [Ne,Equiv.symm_apply_eq]
  rfl

lemma bracket_size (u v : Perm E) :
    (bracket u v).support.card ≤ 3*(u.support ∩ v.support).card := by
  let W := u.support ∩ v.support
  have sub : (bracket u v).support ⊆ W ∪ W.map u.symm.toEmbedding ∪ W.map v.symm.toEmbedding := by
    intro x hx
    have bad := (bracket_moved x).mp hx
    by_cases a : x ∈ u.support
    · by_cases b : x ∈ v.support
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨a,b⟩))
      have e : v x = x := not_not.mp (mt mem_support.mpr b)
      rw [e] at bad
      exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨u x,
        mem_inter.mpr ⟨apply_mem_support.mpr a,mem_support.mpr bad.symm⟩,u.symm_apply_apply x⟩))
    have e : u x = x := not_not.mp (mt mem_support.mpr a)
    rw [e] at bad
    have b : x ∈ v.support := mem_support.mpr (fun eq => bad (by rw [eq,e]))
    exact mem_union_right _ (mem_map.mpr ⟨v x,
      mem_inter.mpr ⟨mem_support.mpr bad,apply_mem_support.mpr b⟩,v.symm_apply_apply x⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  rw [card_map,card_map]
  change W.card+W.card+W.card ≤ 3*W.card
  omega

lemma even_triple (even : u ∈ alternatingGroup E) (ne : u ≠ 1)
    (small : u.support.card ≤ 3) : u.IsThreeCycle := by
  have h := two_le_card_support_of_ne_one ne
  have no : u.support.card ≠ 2 := by
    intro eq
    have s := (card_support_eq_two.mp eq).sign_eq
    rw [mem_alternatingGroup.mp even] at s
    exact (by decide : (1:ℤˣ) ≠ -1) s
  exact card_support_eq_three_iff.mp (by omega)

lemma meet_once (eq : (u.support ∩ v.support).card = 1) : (bracket u v).IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_eq_one.mp eq
  have own : x ∈ u.support ∧ x ∈ v.support :=
    mem_inter.mp (by rw [hx]; exact mem_singleton_self _)
  have avoid : v (u x) = u x := by
    by_contra bad
    have hit : u x ∈ u.support ∩ v.support :=
      mem_inter.mpr ⟨apply_mem_support.mpr own.1,mem_support.mpr bad⟩
    rw [hx,mem_singleton] at hit
    exact mem_support.mp own.1 hit
  apply even_triple (bracket_even _ _) (bracket_ne (mem_support.mp own.2) avoid)
  exact (bracket_size u v).trans (by rw [eq])

end
end DFA.DiameterProof

/-! Counting the successes in a finite set of indicators, conditional
on a prescribed event of positive probability. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset
variable {X I : Type} {M : Law X} {C : X → Prop} {A B : ℕ}

theorem conditional_choice (p : 0 < mass M C) (f : X → ℕ)
    (le : (A:ℚ) * M.avg (fun g => bit (C g)*f g) ≤ (B:ℚ) * mass M C) :
    ∃ g, M.ok g ∧ C g ∧ A*f g ≤ B := by
  by_contra! h
  have b : ((B:ℚ)+1)*mass M C ≤ (A:ℚ) * M.avg (fun g => bit (C g)*f g) := by
    unfold mass
    rw [← M.scale,← M.scale]
    apply M.mono
    intro g hg
    by_cases c : C g
    · rw [bit_true c,mul_one,one_mul]
      exact_mod_cast Nat.succ_le_of_lt (h g hg c)
    simp only [bit_false c,mul_zero,zero_mul,le_refl]
  linarith

lemma sum_on_event (M : Law X) (C : X → Prop) (P : I → X → Prop)
    (s : Finset I) [∀ x, DecidablePred (fun i => P i x)] :
    M.avg (fun g => bit (C g) * ((s.filter fun i => P i g).card : ℚ)) =
      ∑ i ∈ s, mass M (fun g => C g ∧ P i g) := by
  unfold mass
  rw [← M.sum]
  apply M.congr
  intro g _
  by_cases hit : C g
  · simp only [hit,bit_true,true_and,one_mul]
    exact (sum_bits s _).symm
  simp [hit,bit]

end
end DFA.DiameterProof

/-! The expected size of an intersection when the images of two
points have already been fixed. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Finset
variable {E : Type} [Fintype E] {M : Law (Perm E)} {x w y z : E}

lemma third_cap (h : Samples M 3) (xw : x ≠ w) (xy : x ≠ y)
    (xz : x ≠ z) (wz : w ≠ z) (b : E) :
    let n : ℚ := Fintype.card E
    let q := mass M (fun g => g x=x ∧ g w=y ∧ g z=b)
    n^2*((n-2)*((n-1)*n))*q ≤ n^2+1 := by
  by_cases ne : x ≠ b ∧ y ≠ b
  · exact (h.three_points le_rfl xw xz wz xy ne.1 ne.2).2
  have no (g : Perm E) : ¬ (g x=x ∧ g w=y ∧ g z=b) := by
    rintro ⟨a,c,d⟩
    exact ne ⟨fun e => xz (g.injective (a.trans (e.trans d.symm))),
      fun e => wz (g.injective (c.trans (e.trans d.symm)))⟩
  simp only [mass,bit_false (no _),M.fixed,mul_zero]
  positivity

lemma overlap_expected [DecidableEq E] (h : Samples M 3) (xw : x ≠ w) (xy : x ≠ y)
    (S : Finset E) (outside : w ∉ S) (big : 2 ≤ Fintype.card E) :
    let n : ℚ := Fintype.card E
    let f (g : Perm E) := ((S.erase x).filter fun z => g z ∈ S).card
    n^2*((n-2)*((n-1)*n))*M.avg (fun g => bit (g x=x ∧ g w=y) * f g)
      ≤ (S.card:ℚ)^2*(n^2+1) := by
  let n : ℚ := Fintype.card E
  let d := n^2*((n-2)*((n-1)*n))
  have pn : 2 ≤ n := by unfold n; exact_mod_cast big
  have pd : 0 ≤ d := by
    have : 0 ≤ n-2 := by linarith
    have : 0 ≤ n-1 := by linarith
    unfold d
    positivity
  let C (g : Perm E) := g x=x ∧ g w=y
  have row (z) (hz : z ∈ S.erase x) :
      d * mass M (fun g => C g ∧ g z ∈ S) ≤ S.card*(n^2+1) := by
    obtain ⟨zx,zin⟩ := mem_erase.mp hz
    have wz : w ≠ z := fun e => outside (e.symm ▸ zin)
    have le := mass_sum_bound (s:=S) (M:=M) (P:=fun g => C g ∧ g z ∈ S)
      (fun b g => g x=x ∧ g w=y ∧ g z=b)
      (fun g _ p => ⟨g z,p.2,p.1.1,p.1.2,rfl⟩)
    apply (mul_le_mul_of_nonneg_left le pd).trans
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun b _ => third_cap h xw xy zx.symm wz b)
  have eq := sum_on_event M C (fun z (g : Perm E) => g z ∈ S) (S.erase x)
  change d * _ ≤ (S.card:ℚ)^2*(n^2+1)
  rw [eq,mul_sum]
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul,pow_two (S.card:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le : (S.erase x).card ≤ S.card)) (by positivity)

end
end DFA.DiameterProof

/-! A useful conjugate fixing one chosen point and avoiding one other.
The argument works for a distribution on a short ball. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Finset

lemma ratio (n : ℚ) (hn : 1000 ≤ n) :
    99*n*(n^2+1) ≤ 100*(n-2)*(n^2-1) := by
  have e : 0 ≤ n^2-200*n-199 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ n by linarith) e]

lemma extra_cost {n s p a : ℚ} (hn : 1000 ≤ n)
    (h : n^2-1 ≤ n^2*((n-1)*n)*p)
    (l : n^2*((n-2)*((n-1)*n))*a ≤ s^2*(n^2+1)) :
    0 < p ∧ 99*n*a ≤ 100*s^2*p := by
  have v : 0 < n := by linarith
  have d : 0 < n-2 := by linarith
  have e : 0 < n-1 := by linarith
  constructor
  · apply pos_of_mul_pos_right (lt_of_lt_of_le (by nlinarith) h)
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < n^2*((n-2)*((n-1)*n)) by positivity)
  have left := mul_le_mul_of_nonneg_left l (show 0 ≤ 99*n by positivity)
  have mid := mul_le_mul_of_nonneg_left (ratio n hn) (sq_nonneg s)
  have right := mul_le_mul_of_nonneg_left h (show 0 ≤ s^2*(100*(n-2)) by positivity)
  linarith only [left,mid,right]

variable {E : Type} [Fintype E] {M : Law (Perm E)} {x w y : E}

theorem overlap_choice [DecidableEq E] (h : Samples M 3) (xw : x ≠ w) (xy : x ≠ y)
    (S : Finset E) (outside : w ∉ S) (big : 1000 ≤ Fintype.card E) :
    ∃ g, M.ok g ∧ (g x=x ∧ g w=y) ∧
      99*Fintype.card E*((S.erase x).filter fun z => g z ∈ S).card ≤ 100*S.card^2 := by
  have le := extra_cost (show (1000:ℚ) ≤ Fintype.card E by exact_mod_cast big)
    (h.two_points (by decide) xw xy).1 (overlap_expected h xw xy S outside (by omega))
  apply conditional_choice le.1 (fun g => ((S.erase x).filter fun z => g z ∈ S).card)
  push_cast
  exact le.2

end
end DFA.DiameterProof

/-! A short nonidentity commutator reducing the support by a fixed
factor until a 3-cycle is reached. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)} {u : Perm E}

lemma contraction {s n b : ℕ} (hn : 2000000 ≤ n) (small : 40*s ≤ 13*n)
    (cap : 99*n*b ≤ 100*s^2) : b = 0 ∨ 100*(3*(1+b)) ≤ 99*s := by
  by_cases z : b = 0
  · exact .inl z
  right
  have big : 1000 ≤ s := by
    by_contra! no
    have a := Nat.le_mul_of_pos_right (99*n) (by omega : 0<b)
    have h := Nat.pow_le_pow_left no.le 2
    nlinarith
  have w : 3960*b ≤ 1300*s := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    nlinarith only [cap,Nat.mul_le_mul_right s small]
  omega

lemma intersection_cost (g u : Perm E) {x : E} (fix : g x = x) :
    (u.support ∩ (g*u*g⁻¹).support).card ≤
      1 + ((u.support.erase x).filter fun z => g z ∈ u.support).card := by
  rw [support_conj]
  let T := (u.support.erase x).filter fun z => g z ∈ u.support
  have sub : u.support ∩ u.support.map g.toEmbedding ⊆ insert x (T.map g.toEmbedding) := by
    intro y hy
    obtain ⟨m,f⟩ := mem_inter.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp f
    by_cases h : a=x
    · exact mem_insert.mpr (.inl (h ▸ fix))
    exact mem_insert_of_mem (mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨h,ha⟩,m⟩,rfl⟩)
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  rw [card_map,Nat.add_comm]

theorem reduce_support (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (ne : u ≠ 1) (small : 40*u.support.card ≤ 13*Fintype.card E) :
    ∃ g, Sampling.Cost S (Fintype.card E^49) g ∧
      let a := bracket u (g*u*g⁻¹)
      a ≠ 1 ∧ (a.IsThreeCycle ∨ 100*a.support.card ≤ 99*u.support.card) := by
  obtain ⟨x,hx⟩ := Alt.moved ne
  obtain ⟨w,_,hw⟩ := exists_mem_not_mem_of_card_lt_card
    (show u.support.card < (univ : Finset E).card by rw [card_univ]; omega)
  have xw : x ≠ w := fun h => hw (h ▸ mem_support.mpr hx)
  obtain ⟨M,cost,h⟩ := rich.samples (k:=3) (by omega)
  obtain ⟨g,hg,⟨fix,v⟩,cap⟩ := overlap_choice h xw hx.symm u.support hw (by omega)
  let a := g*u*g⁻¹
  have moves : a x ≠ x := by
    apply mem_support.mp
    rw [show a=g*u*g⁻¹ from rfl,support_conj]
    exact mem_map.mpr ⟨x,mem_support.mpr hx,fix⟩
  have still : a (u x) = u x := by
    have uw : u w = w := not_not.mp (mt mem_support.mpr hw)
    rw [←v]
    simp [a,uw]
  have nontriv := bracket_ne moves still
  refine ⟨g,cost _ hg,nontriv,?_⟩
  have reduce := (bracket_size u a).trans (Nat.mul_le_mul_left 3 (intersection_cost g u fix))
  rcases contraction big small cap with z|l
  · left
    exact even_triple (bracket_even _ _) nontriv (reduce.trans (by rw [z]))
  right
  exact (Nat.mul_le_mul_left _ reduce).trans l

end
end DFA.DiameterProof

/-! Turning one short 3-cycle into short expressions for every even
permutation, using only transitivity on ordered triples. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {t u : Perm E} {l : ℕ}

theorem Rich.transfer_cycle (h : Rich S) (big : 5 ≤ Fintype.card E)
    (ht : t.IsThreeCycle) (cost : Sampling.Cost S l t) (hu : u.IsThreeCycle) :
    Sampling.Cost S (2*Fintype.card E^3+l) u := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (ht.trans hu.symm))
  let a : (t.support : Type) ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,b,ag⟩ := h.represent a (a.trans g.toEmbedding)
    (by rw [Fintype.card_coe,ht.card_support]; exact big)
  rw [Fintype.card_coe,ht.card_support] at b
  rw [← Alt.conjugate_agree t p g (fun x hx => ag ⟨x,hx⟩)]
  exact b.conjugate cost

theorem Rich.from_cycle (h : Rich S) (big : 5 ≤ Fintype.card E)
    (ht : t.IsThreeCycle) (cost : Sampling.Cost S l t)
    (even : u ∈ alternatingGroup E) :
    Sampling.Cost S (Fintype.card E*(2*Fintype.card E^3+l)) u := by
  have v := Alt.cycle_spelling (Fintype.card E) u (mem_alternatingGroup.mp even) (card_le_univ _)
  exact v.bind (fun _ hu => h.transfer_cycle big ht cost hu)

end
end DFA.DiameterProof

/-! Word length arithmetic for the support reduction. -/
namespace DFA.DiameterProof
variable {n i l : ℕ}

def attempts (n : ℕ) := 100*(Nat.log 2 n+1)
def charge (n l i : ℕ) := 8^i * (n^49+l)

lemma attempts_enough (n : ℕ) : 99^attempts n*n < 100^attempts n := by
  let k := Nat.log 2 n+1
  have h : n < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide : 0<99))).trans_le
  unfold attempts
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide : 99^100*2 ≤ 100^100) k

lemma charge_mono : Monotone (charge n l) :=
  fun _ _ le => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)

lemma next_charge (n l i : ℕ) :
    4*(n^49+charge n l i) ≤ charge n l (i+1) := by
  have a : n^49 ≤ charge n l i := (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<8)))
  rw [show charge n l (i+1) = 8*charge n l i by unfold charge; rw [pow_succ',mul_assoc]]
  omega

lemma power_cost {m j : ℕ} (h : 2^j ≤ n^2) :
    8^(m*j) ≤ n^(2*(3*m)) := by
  have eq : 8^(m*j) = (2^j)^(3*m) := by
    calc
      8^(m*j) = 2^(3*(m*j)) := (pow_mul 2 3 (m*j)).symm
      _ = 2^(j*(3*m)) := congrArg (fun t : ℕ => (2:ℕ)^t) (by ring)
      _ = _ := pow_mul _ _ _
  exact eq.le.trans ((Nat.pow_le_pow_left h (3*m)).trans_eq (pow_mul n 2 (3*m)).symm)

lemma initial_charge (hn : 2 ≤ n) (p : 0 < l) :
    n^49+l ≤ n^50*l := by
  have pn : 0 < n := by omega
  have a := Nat.le_mul_of_pos_right (n^49) p
  have b := Nat.le_mul_of_pos_left l (Nat.pow_pos pn : 0<n^49)
  have d := Nat.mul_le_mul_right (n^49*l) hn
  rw [show 50=49+1 from rfl,pow_succ' n 49,mul_assoc]
  omega

lemma supply {m v : ℕ} (hn : 2 ≤ n) (p : 0 < l)
    (big : 3 ≤ m+50) (lim : v ≤ n^m*(n^50*l)) :
    n*(2*n^3+v) ≤ n^(1+(2+(m+50)))*l := by
  have pn : 0 < n := by omega
  rw [←mul_assoc,←pow_add] at lim
  have u : n^3 ≤ n^(m+50)*l := (Nat.pow_le_pow_right pn big).trans
    (Nat.le_mul_of_pos_right _ p)
  rw [pow_add n 1,pow_add n 2,pow_one,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  have a := Nat.mul_le_mul_right (n^(m+50)*l) (Nat.pow_le_pow_left hn 2)
  omega

set_option exponentiation.threshold 700 in
lemma support_length (hn : 2 ≤ n) (p : 0 < l) :
    n*(2*n^3+charge n l (attempts n)) ≤ n^653*l := by
  have h : 2^(Nat.log 2 n+1) ≤ n^2 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hn
  exact supply (m:=2*(3*100)) hn p (by decide)
    (Nat.mul_le_mul (power_cost (m:=100) h) (initial_charge hn p))

end DFA.DiameterProof

/-! Polynomial cost starting from a permutation moving at most 13/40
of the points, independently of the generating set. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {u : Perm E} {l : ℕ}

lemma find_cycle (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (cost : Sampling.Cost S l u) (ne : u ≠ 1)
    (small : 40*u.support.card ≤ 13*Fintype.card E) :
    ∃ t : Perm E, t.IsThreeCycle ∧
      Sampling.Cost S (charge (Fintype.card E) l (attempts (Fintype.card E))) t := by
  let n := Fintype.card E
  have run (i : ℕ) :
      ∃ a : Perm E, a ≠ 1 ∧ Sampling.Cost S (charge n l i) a ∧
        (a.IsThreeCycle ∨ (40*a.support.card ≤ 13*n ∧ 100^i*a.support.card ≤ 99^i*n)) := by
    induction i with
    | zero =>
      exact ⟨u,ne,cost.weaken (by simp [charge]),.inr ⟨small,by simpa [n] using card_le_univ u.support⟩⟩
    | succ i ih =>
      obtain ⟨a,nz,c,r⟩ := ih
      rcases r with done|⟨lo,lim⟩
      · exact ⟨a,nz,c.weaken (charge_mono (Nat.le_succ _)),.inl done⟩
      obtain ⟨g,cg,live,less⟩ := reduce_support rich big nz lo
      let b := g*a*g⁻¹
      have cb : Sampling.Cost S (2*n^49+charge n l i) b := cg.conjugate c
      have pay : Sampling.Cost S (charge n l (i+1)) (bracket a b) :=
        ((cb.mul c).inv.mul (c.mul cb)).weaken
          (le_trans (by omega : _ ≤ 4*(n^49+charge n l i)) (next_charge _ _ _))
      refine ⟨bracket a b,live,pay,?_⟩
      rcases less with triple|sm
      · exact .inl triple
      change 100*(bracket a b).support.card ≤ 99*a.support.card at sm
      right
      constructor
      · omega
      calc
        _ = 100^i * (100*(bracket a b).support.card) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ 100^i*(99*a.support.card) := Nat.mul_le_mul_left _ sm
        _ = 99*(100^i*a.support.card) := by ring
        _ ≤ 99*(99^i*n) := Nat.mul_le_mul_left _ lim
        _ = _ := by rw [pow_succ' 99,mul_assoc]
  obtain ⟨t,nz,c,trip⟩ := run (attempts n)
  refine ⟨t,trip.resolve_right ?_,c⟩
  intro bad
  have bot := Nat.le_mul_of_pos_right (100^attempts n)
    (lt_trans (by decide) (one_lt_card_support_of_ne_one nz))
  exact (not_le.mpr (attempts_enough n)) (bot.trans bad.2)

set_option exponentiation.threshold 700 in
theorem small_support (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (pos : 0<l) (cost : Sampling.Cost S l u) (ne : u ≠ 1)
    (small : 40*u.support.card ≤ 13*Fintype.card E) :
    ∀ v ∈ alternatingGroup E, Sampling.Cost S (Fintype.card E^653*l) v := by
  obtain ⟨t,ht,c⟩ := find_cycle rich big cost ne small
  intro v hv
  exact (rich.from_cycle (by omega) ht c hv).weaken (support_length (by omega) pos)

end
end DFA.DiameterProof
