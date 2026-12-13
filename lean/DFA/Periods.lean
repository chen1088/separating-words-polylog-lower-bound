import DFA.Splitting
import DFA.RowControl
import DFA.Grid

/-!
# Decomposition of the periods with bounded width
-/

/-! Lift a nonzero quadratic residue through powers of an odd
prime. This will let us keep the actual degree of a pulse polynomial
small even for periods containing prime powers. -/
namespace DFA.Splitting
noncomputable section
variable {p d x n : ℕ}

lemma solve_correction (pos : 0<p) (cop : p.Coprime x) (z : ℕ) :
    ∃ t, p ∣ z+x*t := by
  obtain ⟨u,h⟩ := Schedule.reciprocal pos cop
  let k := p*z-z
  have eq : z+k=p*z := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ pos)
  have c := (h.mul_right k).add_left z
  rw [Nat.mul_assoc,one_mul,eq] at c
  exact ⟨u*k,(c.dvd_iff dvd_rfl).mpr (dvd_mul_right p z)⟩

lemma lift_square_step (prime : p.Prime) (odd : 2<p) (unit : ¬p ∣ d)
    (dp : p ∣ n) {z : ℕ} (eq : x^2=d+n*z) :
    ∃ y b : ℕ, y^2=d+n*p*b := by
  have nn : ¬ p∣x := by
    intro e
    apply unit
    have r := pow_dvd_pow_of_dvd e 2
    have w : p ∣ x^2 := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) r
    rw [eq] at w
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left dp z)).mp w
  have c : p.Coprime (2*x) :=
    (prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt odd) (Nat.le_of_dvd (by decide) h))).mul_right
      (prime.coprime_iff_not_dvd.mpr nn)
  obtain ⟨t,ht⟩ := solve_correction prime.pos c z
  obtain ⟨b,hb⟩ := dvd_add ht (dvd_mul_of_dvd_left dp (t^2))
  refine ⟨x+n*t,b,?_⟩
  calc
    _ = x^2+n*(2*x*t+n*t^2) := by ring
    _ = d+n*(z+2*x*t+n*t^2) := by rw [eq]; ring
    _ = _ := by rw [hb]; ring

theorem lift_unit (prime : p.Prime) (odd : 2<p) (unit : ¬p ∣ d)
    (hit : d%p∈squares p) (e : ℕ) : d%(p^e)∈squares (p^e) := by
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hit
  have v := prime.pos
  have base : ∃ y z : ℕ, y^2=d+p*z := by
    let y := p*d+a
    have ge : d≤y := (Nat.le_mul_of_pos_left d v).trans (Nat.le_add_right _ _)
    have le : d≤y^2 := ge.trans (Nat.le_self_pow (by decide) y)
    have same : y ≡ a [MOD p] := Nat.mul_add_mod _ _ _
    have h : d ≡ y^2 [MOD p] := ((same.pow 2).trans ha).symm
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' le).mp h
    exact ⟨y,z,by rw [← hz,Nat.add_sub_of_le le]⟩
  have lift (k : ℕ) : ∃ y z : ℕ, y^2=d+p^(k+1)*z := by
    induction k with
    | zero => rw [pow_one]; exact base
    | succ k ih =>
      obtain ⟨y,z,he⟩ := ih
      rw [pow_succ p (k+1)]
      exact lift_square_step prime odd unit (dvd_pow_self _ (Nat.succ_ne_zero k)) he
  obtain ⟨y,z,hy⟩ := lift e
  have a : p^e ∣ p^(e+1)*z := dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (Nat.le_succ _)) _
  have m := (Nat.modEq_zero_iff_dvd.mpr a).add_left d
  rw [Nat.add_zero,← hy] at m
  rw [← show y^2%(p^e)=d%(p^e) from m]
  exact in_squares _ _ (pow_pos v _)

end
end DFA.Splitting

/-! Pay for repeated primes in a fixed coefficient, independent
of the index. A vanishing discriminant divides this coefficient.
For the remaining primes use a unit square root. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {p C D h r e z : ℕ} {w : List ℕ} {H : Finset ℕ}

theorem recur_full {f : ℕ → ℕ} (periodic : Modular f) (pos : ∀ i, 0<f i) (hh : 0<h)
    (large : ∀ p∈h.primeFactors, h≤p^e)
    (has : ∀ p∈h.primeFactors, ∃ x, p^e ∣ f x) : Recurs f h := by
  choose! a ha using has
  let b := fun p : ℕ => p^e
  have diff : Set.Pairwise (↑h.primeFactors) (Function.onFun Nat.Coprime b) :=
    fun _ hp _ hq u => (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr u).pow_left e).pow_right e
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a b h.primeFactors
    (fun _ hp => (pow_pos (Nat.pos_of_mem_primeFactors hp) _).ne') diff
  have dvd : h ∣ f x := by
    apply (Nat.factorization_le_iff_dvd hh.ne' (pos x).ne').mp
    intro p
    by_cases yes : p∈h.primeFactors
    · have d : p^e ∣ f x := ((periodic (hx p yes)).dvd_iff dvd_rfl).mpr (ha p yes)
      exact (Nat.factorization_le_of_le_pow (large _ yes)).trans
        (((Nat.prime_of_mem_primeFactors yes).pow_dvd_iff_le_factorization (pos x).ne').mp d)
    have eq : h.factorization p=0 := by
      rw [Nat.factorization_eq_zero_iff]
      rw [Nat.mem_primeFactors] at yes
      tauto
    rw [eq]
    exact Nat.zero_le _
  exact ⟨fun y => periodic (show h+y ≡ y [MOD h] from Nat.add_mod_left _ _),
    x%h,Nat.mod_lt _ hh,((periodic (Nat.mod_modEq x h)).dvd_iff dvd_rfl).mpr dvd⟩

def factor (D : ℕ) (w : List ℕ) := (w.map (affine D)).prod

lemma factor_pos (D : ℕ) (w : List ℕ) : 0<factor D w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons z w ih => exact Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) ih

def adjusted (C D e : ℕ) (w : List ℕ) (i : ℕ) := (factor D w)^e*poly C D w i

lemma lifted_hit (prime : p.Prime) (odd : 2<p) (ok : ready C D w) (mem : z∈w)
    (hit : affine D z%p∈squares p) (e : ℕ) : ∃ i, p^e ∣ adjusted C D e w i := by
  by_cases zero : p ∣ affine D z
  · have divides : p ∣ factor D w := dvd_trans zero (List.dvd_prod (List.mem_map_of_mem mem))
    exact ⟨0,dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd divides e) _⟩
  obtain ⟨i,hi⟩ := solve (pow_pos prime.pos _) ok mem (lift_unit prime odd zero hit e)
  exact ⟨i,dvd_mul_of_dvd_right hi _⟩

lemma adjusted_blocked (prime : p.Prime) (ok : ready C D w) (miss : blocks D w p)
    (e i : ℕ) : ¬p ∣ adjusted C D e w i := by
  intro d
  rcases prime.dvd_mul.mp d with df|d
  · have pf : p ∣ factor D w := prime.dvd_of_dvd_pow df
    obtain ⟨_,t,hs⟩ := (Nat.prime_iff.mp prime).dvd_prod_iff.mp pf
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp t
    apply miss z hz
    rw [Nat.dvd_iff_mod_eq_zero.mp hs]
    simpa using in_squares p 0 prime.pos
  exact obstruction prime ok miss i d

end
end DFA.Splitting

/-! A fixed multiplier absorbs every prime at which one
of the shifts vanishes. Only the squarefree list of quadratics
varies with the pulse index. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {p C D h r e z : ℕ} {w : List ℕ} {H : Finset ℕ}

lemma adjusted_mod (ok : ready C D w) : Modular (adjusted C D e w) :=
  fun h => (poly_mod ok h).mul_left _

lemma adjusted_pos (ok : ready C D w) (i : ℕ) : 0<adjusted C D e w i :=
  Nat.mul_pos (pow_pos (factor_pos _ _) _) (poly_pos ok i)

lemma adjusted_inc (ok : ready C D w) (len : 0<w.length) : StrictMono (adjusted C D e w) :=
  fun _ _ l => Nat.mul_lt_mul_of_pos_left (poly_strict ok len l) (pow_pos (factor_pos _ _) _)

theorem adjusted_includes (env : Periods r H) (len : 0<w.length) (short : 2^w.length≤16*r)
    (ok : ready C (common H) w) (yes : h∈success H w) :
    Recurs (adjusted C (common H) (r/w.length+1) w) h := by
  obtain ⟨hh,clear⟩ := mem_filter.mp yes
  apply recur_full (adjusted_mod ok) (adjusted_pos ok) (env.pos _ hh)
    (fun _ hp => tick_power env hh short len hp)
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have odd : 2<p := lt_of_not_ge fun h =>
    env.rough _ hh _ (by omega) pr (Nat.dvd_of_mem_primeFactors hp)
  by_cases heavy : p∈popular H
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil w (List.ne_nil_of_length_pos len)
    exact lifted_hit pr odd ok hz (forced (common_mem heavy) pr.pos _) _
  have h := clear p (mem_sdiff.mpr ⟨hp,heavy⟩)
  unfold blocks failAt at h
  push_neg at h
  obtain ⟨z,hz,hit⟩ := h
  exact lifted_hit pr odd ok hz hit _

theorem adjusted_excludes (ok : ready C (common H) w) (no : h∈rejected H w) (i : ℕ) :
    ¬h ∣ adjusted C (common H) e w i := by
  have bad := (mem_filter.mp no).2
  unfold Clear at bad
  push_neg at bad
  obtain ⟨p,rareP,block⟩ := bad
  have hp := (mem_sdiff.mp rareP).1
  intro d
  exact adjusted_blocked (Nat.prime_of_mem_primeFactors hp) ok block _ i
    (dvd_trans (Nat.dvd_of_mem_primeFactors hp) d)

end
end DFA.Splitting

/-! Index-dependent logarithmic width grows only with the
logarithm of the period bit bound. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r s i j C D : ℕ} {w : List ℕ} {H : Finset ℕ} {F : ℕ → ℕ}

def narrowWidth (r s : ℕ) := 512*(r+1)^2+2*(Nat.log 2 (r+1)+5)*s

def Narrow (r : ℕ) (F : ℕ → ℕ) := ∀ s i, i≤2^s → F i≤2^narrowWidth r s

lemma narrow_width (r s : ℕ) : narrowWidth r s ≤ width r s := by
  have h : 2*(Nat.log 2 (r+1)+5)≤512*(r+1) := by
    have := Nat.log_le_self 2 (r+1)
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right s h) _).trans
    (le_of_eq (by unfold width; ring))

lemma Narrow.short (hn : Narrow r F) (pos : ∀ i, 0<F i) (inc : StrictMono F) :
    Short r F :=
  ⟨pos,inc,fun s i hi => (hn s i hi).trans (Nat.pow_le_pow_right (by decide) (narrow_width r s))⟩

lemma degree_log (small : 2^j≤16*r) : j≤Nat.log 2 (r+1)+5 := by
  have more : 2^j≤2^(Nat.log 2 (r+1)+1+4) := by
    rw [pow_add,mul_comm]
    exact small.trans (Nat.mul_le_mul_left 16 ((Nat.le_succ _).trans
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp more

lemma factor_bound (ok : ready C D w) : factor D w≤C^w.length := by
  induction w with
  | nil => simp [factor]
  | cons z w ih =>
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul ok.parts.1.le (ih ok.parts.2)

theorem adjusted_narrow (ok : ready (start r) D w) (small : 2^w.length≤16*r) :
    Narrow r (adjusted (start r) D (r/w.length+1) w) := by
  intro s i hi
  have sum : start r+i≤2^(12*r+2+s+1) := add_power le_rfl hi
  have b := (poly_cap (start r) D w i).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left sum 2) _)
  have a := Nat.pow_le_pow_left (factor_bound ok) (r/w.length+1)
  apply (Nat.mul_le_mul a b).trans
  rw [start,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Nat.mul_assoc (12*r+2+s+1) 2 w.length]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (degree small))
    (Nat.mul_le_mul_left _ (degree_log small))).trans
  unfold narrowWidth
  nlinarith [Nat.mul_le_mul_left (12*r+3) (Nat.log_le_self 2 (r+1)),Nat.zero_le (r*r)]

theorem multiples_narrow (env : Periods r H) : Narrow r (multiples r H) := by
  intro s i hi
  have cap : fresh r i ≤ 2^(2*(r+s+1)+5) := nth_upper (add_power le_rfl hi)
  apply (Nat.mul_le_mul (anchor_bound env) cap).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold narrowWidth
  nlinarith [Nat.zero_le (Nat.log 2 (r+1)*s),Nat.zero_le (r*r)]

end
end DFA.Splitting

namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {P M R r s N : ℕ} {H : Finset ℕ} {F : ℕ → ℕ}

theorem narrow_row (space : P≤M*2^(2*r+8)) (u : Narrow r F) (small : N≤2^s) :
    P*F N+2*M ≤ M*2^(narrowWidth r s+2*r+10) := by
  apply (Nat.add_le_add_right (Nat.mul_le_mul space (u _ _ small)) _).trans
  rw [Nat.mul_assoc,← pow_add,Nat.mul_comm 2 M,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  let b := 2*r+8+narrowWidth r s
  rw [show narrowWidth r s+2*r+10=b+2 by unfold b; omega,pow_add 2 b]
  have h := Nat.one_le_two_pow (n:=b)
  change 2^b+2≤2^b*4
  omega

end
end DFA.Splitting

namespace DFA.Physical
noncomputable section
open Schedule Splitting Rows
variable {X G : Type} [Group G] {h r M p N k P : ℕ} {F : ℕ → ℕ}
  {A Q : Tape X} {B : ℕ → Tape X}

variable {Z : ℕ → Tape X}

lemma narrow_bound {b : ℕ} (good : Short r F) (n : Narrow r F) (big : 8*M<p)
    (spaced : p≤M*2^(2*r+8)) (few : N≤2^k) (small : P≤2^b)
    (lZ : ∀ t, (Z t).length=M) (lA : A.length=M) (lB : ∀ i, (B i).length=M) :
    (pack p F N P Z A B).length ≤ M*2^(narrowWidth r k+2*r+10+b) := by
  rw [pack_length good big lZ lA lB,pow_add _ _ b,← Nat.mul_assoc]
  exact Nat.mul_le_mul ((fits good big N).trans
    ((Nat.le_add_right _ _).trans (narrow_row spaced n few))) small

end
end DFA.Physical

/-! Retain the arithmetic information used in the construction
of the two types of split. No new counting argument is needed. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r d h : ℕ} {S H : Finset ℕ}

lemma narrow_rare (env : Periods r H) (few : 2*(low H 0).card<H.card) :
    ∃ S T F, Fork r H S T F ∧ Narrow r F ∧ Smaller H S ∧ Smaller H T := by
  obtain ⟨w,len,cap,small,bound⟩ := random_cut env few
  obtain ⟨eq,dis⟩ := partition H w
  have add : (success H w).card+(rejected H w).card=H.card :=
    (card_union_of_disjoint dis).symm.trans (congrArg card eq)
  obtain ⟨left,red⟩ := reduction env.nonempty.card_pos add bound
  rw [mul_right_comm 512] at bound
  obtain ⟨right,l⟩ := reduction env.nonempty.card_pos ((add_comm _ _).trans add) bound
  have ok := translate env small
  refine ⟨success H w,rejected H w,adjusted (start r) (common H) (r/w.length+1) w,?_,adjusted_narrow ok cap,l,red⟩
  exact ⟨card_pos.mp left,card_pos.mp right,eq,(adjusted_narrow ok cap).short (adjusted_pos ok) (adjusted_inc ok len),
    fun _ h => adjusted_includes env len cap ok h,fun _ h i => adjusted_excludes ok h i⟩

theorem narrow_branch (env : Periods r H) : Leaf r H ∨
    ∃ S T F, Fork r H S T F ∧ Narrow r F ∧ (Leaf r S ∨ Smaller H S) ∧ Smaller H T := by
  by_cases small : 2*(low H 0).card<H.card
  · obtain ⟨S,T,F,h,x,l,e⟩ := narrow_rare env small
    exact .inr ⟨S,T,F,h,x,.inr l,e⟩
  have sub : low H 0⊆H := filter_subset _ _
  by_cases full : low H 0=H
  · exact .inl (full ▸ low_leaf env)
  have left : 0<(low H 0).card := by have := env.nonempty.card_pos; omega
  have l := card_lt_card (show low H 0 ⊂ H from ssubset_of_subset_of_ne sub full)
  have a := card_sdiff_add_card_eq_card sub
  refine .inr ⟨low H 0,H \ low H 0,multiples r H,?_,multiples_narrow env,.inl (low_leaf env),?_⟩
  · exact ⟨card_pos.mp left,card_pos.mp (by omega),union_sdiff_of_subset sub,
      multiples_short env,fun _ hh => low_recurs env hh,fun _ hh i => other_avoids env hh i⟩
  unfold Smaller
  omega

inductive NarrowTree (r : ℕ) : Finset ℕ → ℕ → Prop
  | leaf {H d} (h : Leaf r H) : NarrowTree r H d
  | fork {H S T F d} (f : Fork r H S T F) (x : Narrow r F)
      (a : NarrowTree r S d) (b : NarrowTree r T d) : NarrowTree r H (d+1)

lemma narrow_depth (d : ℕ) (env : Periods r H) (fit : H.card*511^d<512^d) : NarrowTree r H d := by
  induction d generalizing H with
  | zero =>
    rw [pow_zero,pow_zero,mul_one] at fit
    have := env.nonempty.card_pos
    omega
  | succ d ih =>
    rcases narrow_branch env with all|⟨S,T,F,f,x,first,second⟩
    · exact .leaf all
    apply NarrowTree.fork f x
    · rcases first with h|h
      · exact .leaf h
      exact ih (env.sub (by rw [← f.cover]; exact subset_union_left) f.left) (reduce_allowance fit h)
    exact ih (env.sub (by rw [← f.cover]; exact subset_union_right) f.right)
      (reduce_allowance fit second)

theorem narrow_tree (env : Periods r H) : NarrowTree r H (512*(r+1)) := narrow_depth _ env (fits env)

end
end DFA.Splitting
