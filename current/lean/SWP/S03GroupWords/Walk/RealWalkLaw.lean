import SWP.S03GroupWords.Walk.ShortLaw
import SWP.S02Identities.RealEndpoint

/-! # Total variation of real laws on the numbered finite group -/

namespace SWP.RealWalk
open SWP.PositiveWalk SWP.Probability
open SWP.Probability.StopLaw (Atom)
variable {a B n d : Nat} {G : FinGroup n} {S : Fin a → Fin n} {p q r : Fin n → ℝ} {δ : ℝ}

def Law (p : Fin n → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def tv (p q : Fin n → ℝ) := (∑ i, |p i - q i|) / 2

def shift (G : FinGroup n) (g : Fin n) (p : Fin n → ℝ) := fun x => p (G.mul (G.inv g) x)

def Tolerance (G : FinGroup n) (S : Fin a → Fin n) (p : Fin n → ℝ) (δ : ℝ) :=
  ∀ i, tv (shift G (S i) p) p ≤ δ

theorem reindex (e : FinBij n) (f : Fin n → ℝ) :
    ∑ i, f (e.toFun i) = ∑ i, f i :=
  Equiv.sum_comp (⟨e.toFun,e.invFun,e.right_inv,e.left_inv⟩ : Fin n ≃ Fin n) f

theorem triangle_tv (p q r : Fin n → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ => abs_sub_le (p i) (q i) (r i))) (by norm_num)

theorem invariant (G : FinGroup n) (g : Fin n) (p q : Fin n → ℝ) :
    tv (shift G g p) (shift G g q) = tv p q :=
  congrArg (· / 2) (reindex (mulLeftBij G (G.inv g)) (fun i => |p i - q i|))

theorem shift_one (G : FinGroup n) (p : Fin n → ℝ) : shift G G.one p = p := by
  funext i
  rw [shift,inv_one,G.one_mul]

theorem shift_mul (G : FinGroup n) (x y : Fin n) (p : Fin n → ℝ) :
    shift G (G.mul x y) p = shift G x (shift G y p) := by
  funext i
  simp only [shift,inv_mul_rev,G.mul_assoc]

theorem inverse_tv (G : FinGroup n) (g : Fin n) (p : Fin n → ℝ) :
    tv (shift G (G.inv g) p) p = tv (shift G g p) p := by
  rw [← invariant G g,← shift_mul,G.mul_inv,shift_one]
  unfold tv
  exact congrArg (· / 2) (Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _))

theorem Tolerance.word (h : Tolerance G S p δ) (w : SignedWord a) :
    tv (shift G (evalWord G S w) p) p ≤ w.length * δ := by
  induction w with
  | nil => simp [evalWord,shift_one,tv]
  | cons l w ih =>
    have hl : tv (shift G (evalLetter G S l) p) p ≤ δ := by
      unfold evalLetter
      split
      · exact h _
      rw [inverse_tv]
      exact h _
    rw [evalWord_cons,shift_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (triangle_tv _ (shift G (evalLetter G S l) p) _).trans (add_le_add ?_ hl)
    rw [invariant]
    exact ih

theorem Tolerance.positive (h : Tolerance G S p δ) (w : PositiveWord a) :
    tv (shift G (evalPositive G S w) p) p ≤ w.length * δ := by
  induction w with
  | nil => simp [evalPositive,shift_one,tv]
  | cons i w ih =>
    rw [evalPositive,shift_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (triangle_tv _ (shift G (S i) p) _).trans (add_le_add ?_ (h i))
    rw [invariant]
    exact ih

section
variable (E : Fin n → Prop) [DecidablePred E]

/-! ## Averaging a finite cover by translates of an event -/

noncomputable def mass (p : Fin n → ℝ) : ℝ := ∑ i, if E i then p i else 0

theorem mass_nonneg (m : Law p) : 0 ≤ mass E p := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact m.1 i
  exact le_rfl

theorem mass_bound (p q : Fin n → ℝ) : mass E p ≤ mass E q + 2 * tv p q := by
  rw [mass,mass,tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact (sub_le_iff_le_add'.mp (le_abs_self _))
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem mass_shift (G : FinGroup n) (g : Fin n) (p : Fin n → ℝ) :
    mass E (shift G g p) = ∑ i, if E (G.mul g i) then p i else 0 := by
  rw [mass,← reindex (mulLeftBij G g)]
  apply Finset.sum_congr rfl
  intro i _
  change (if E (G.mul g i) then p (G.mul (G.inv g) (G.mul g i)) else 0) = _
  rw [← G.mul_assoc,G.inv_mul,G.one_mul]

theorem cover {bs : Finset (Fin n)} (m : Law p)
    (hit : ∀ x, ∃ b ∈ bs, E (G.mul b x)) :
    1 ≤ ∑ b ∈ bs, mass E (shift G b p) := by
  simp only [mass_shift]
  rw [Finset.sum_comm,← m.2]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨b,hb,h⟩ := hit i
  exact (ite_eq_left h (t:=p i) (e:=0)).symm.le.trans
    (Finset.single_le_sum (f:=fun g => if E (G.mul g i) then p i else 0)
      (fun _ _ => by split; exact m.1 i; exact le_rfl) hb)

/-- Only the number of prefixes, their lengths and the covering
property enter this estimate. -/
theorem Tolerance.mass_le (m : Law p) (low : 0 ≤ δ) (h : Tolerance G S p δ)
    (bs : List (Fin n)) (size : bs.length ≤ B+1)
    (short : ∀ b ∈ bs, ∃ w : PositiveWord a, w.length ≤ B ∧ evalPositive G S w = b)
    (hit : ∀ x, ∃ b ∈ bs, E (G.mul b x)) :
    1 ≤ ((B:ℝ)+1) * (mass E p + 2 * (B*δ)) := by
  have cap : (bs.toFinset.card : ℝ) ≤ (B:ℝ)+1 := by
    exact_mod_cast bs.toFinset_card_le.trans size
  have nonneg := mass_nonneg E m
  calc
    1 ≤ ∑ b ∈ bs.toFinset, mass E (shift G b p) :=
      cover E m (by simpa only [List.mem_toFinset] using hit)
    _ ≤ ∑ _b ∈ bs.toFinset, (mass E p + 2 * (B*δ)) := by
      apply Finset.sum_le_sum
      intro b mem
      obtain ⟨w,cost,rfl⟩ := short b (List.mem_toFinset.mp mem)
      apply (mass_bound E _ _).trans
      have le : tv (shift G (evalPositive G S w) p) p ≤ B*δ :=
        (h.positive w).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cost) low)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le (by norm_num))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cap (by positivity)

end

/-! ## The uniform approximation bound for an arbitrary real probability law -/

theorem Law.pointwise (m : Law p) (G : FinGroup n) (i : Fin n) :
    (n : ℝ) * |p i - 1 / n| ≤ ∑ g, |shift G g p i - p i| := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt
  have avg : (∑ g, shift G g p i) = 1 := (reindex (invMulBij G i) p).trans m.2
  have e : (∑ g, (shift G g p i - p i)) = 1 - n * p i := by
    rw [Finset.sum_sub_distrib,avg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have eq : |∑ g, (shift G g p i - p i)| = (n : ℝ) * |p i - 1 / n| := by
    rw [e,abs_sub_comm]
    have eq : (n : ℝ) * p i - 1 = n * (p i - 1 / n) := by
      rw [mul_sub,mul_one_div_cancel (show (n : ℝ) ≠ 0 by positivity)]
    rw [eq,abs_mul,abs_of_pos (show 0 < (n : ℝ) by positivity)]
  rw [← eq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Corollary 3.2 for any real probability law on G. -/
theorem uniform (m : Law p) (tol : Tolerance G S p δ) (nonneg : 0 ≤ δ)
    (diam : SignedDiameterLe G S d) :
    tv p (fun _ => 1 / n) ≤ d * δ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  calc
    (n : ℝ) * tv p (fun _ => 1 / n) = (∑ i, (n : ℝ) * |p i - 1 / n|) / 2 := by
      rw [tv,← Finset.mul_sum,mul_div_assoc]
    _ ≤ (∑ i, ∑ g, |shift G g p i - p i|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => m.pointwise G i)) (by norm_num)
    _ = ∑ g, tv (shift G g p) p := by rw [Finset.sum_comm,Finset.sum_div]; rfl
    _ ≤ ∑ _g : Fin n, (d : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro g _
      obtain ⟨w,len,rfl⟩ := diam g
      exact (tol.word w).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) nonneg)
    _ = (n : ℝ) * (d * δ) := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-! ## Normalization of the finite positive-word measure -/

theorem cast_sum (v : Fin n → Nat) : (sumFin n v : ℝ) = ∑ i, (v i : ℝ) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ,Nat.cast_add,ih,Fin.sum_univ_castSucc]

theorem cast_distance (u v : Nat) : (ndist u v : ℝ) = |(u : ℝ) - v| := by
  rcases le_total u v with h|h
  · rw [ndist,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [ndist,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

noncomputable def normalize (D : Nat) (m : Fin n → Nat) : Fin n → ℝ :=
  fun x => (m x : ℝ) / D

theorem normalized {D : Nat} (pos : 0 < D) {m : Fin n → Nat} (total : sumFin n m = D) :
    Law (normalize D m) := by
  refine ⟨fun i => by unfold normalize; positivity,?_⟩
  unfold normalize
  rw [← Finset.sum_div,← cast_sum,total,div_self (by positivity)]

theorem tv_normalize (D : Nat) (v w : Fin n → Nat) :
    tv (normalize D v) (normalize D w) = (tvNum v w : ℝ) / (2 * D) := by
  unfold tv normalize tvNum
  rw [cast_sum,mul_comm (2:ℝ),← div_div]
  simp only [cast_distance,← sub_div,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ D by positivity),Finset.sum_div]

theorem tolerance_of_weights {D v : Nat} {m : Fin n → Nat}
    (pos : 0 < D) (mass : sumFin n m = D) (tol : Tolerates G S m 1 v)
    (hv : 0 < v) (le : 1 ≤ v * δ) : Tolerance G S (normalize D m) δ := by
  intro i
  change tv (normalize D (translate G (S i) m)) (normalize D m) ≤ δ
  rw [tv_normalize,div_le_iff₀ (by positivity)]
  have h := tol i
  rw [mass,mul_one] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < v by positivity)
  calc
    (tvNum (translate G (S i) m) m : ℝ) * v ≤ 2 * D := by exact_mod_cast h
    _ ≤ (2 * D) * ((v:ℝ) * δ) := le_mul_of_one_le_right (by positivity) le
    _ = δ * (2 * D) * v := by ring

/-! ## Escape from a subgroup for arbitrary real laws with the specified tolerance -/

theorem escape_arithmetic (x y : ℝ) (hx : 0 ≤ x)
    (h : 1 ≤ (x+1) * (y + 2 * (x * (1 / (4 * (x+1)^2))))) :
    1 / (2 * (x+1)) ≤ y := by
  have low : 0 < x+1 := by positivity
  have err : (x+1) * (2 * (x * (1 / (4 * (x+1)^2)))) ≤ 1/2 := by
    field_simp
    linarith
  rw [mul_add] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Lemma 3.3. The law may have arbitrary real weights and the fixed
left multiplier z is unrestricted. -/
theorem escape (U : Fin n → Prop) [DecidablePred U] (z w : Fin n)
    (sub : FiniteSubgroup G U) (gen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g)
    (size : n ≤ 2^B) (miss : ∃ g, ¬ U (conjugate G g w))
    (m : Law p) (tol : Tolerance G S p (1/(4*((B:ℝ)+1)^2))) :
    1 / (2 * ((B:ℝ)+1)) ≤ mass (shiftedBad G U z w) p := by
  let V := conjugatedU G U z
  obtain ⟨d,st,hd,normal⟩ := exists_bounded_normal_core G S V B (generates_of_signed G S gen)
    (conjugatedU_subgroup G U z sub) size
  let bs := st.words.map (evalPositive G S)
  have smaller : ∀ x, st.I x → V x := by
    have root : G.one ∈ bs := mem_map_intro st.root (evalPositive G S)
    exact core_sub_of_one G V st.I bs root st.core
  obtain ⟨g,hg⟩ := miss
  have outside : ¬ V (conjugate G (G.mul (G.inv z) g) w) := by
    unfold V conjugatedU
    rw [bad_conjugate_moved G U z w g]
    exact hg
  have avoid := avoid_conjugates_of_normal G V st.I smaller w _ outside normal
  have hits := escape_cover_of_core G V st.I w avoid bs st.core
  apply escape_arithmetic _ _ (by positivity)
  refine Tolerance.mass_le _ m (by positivity) tol bs ?_ ?_ ?_
  · unfold bs
    rw [List.length_map,st.count]
    exact Nat.add_le_add_right hd 1
  · intro b mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ⟨v,(st.short v hv).trans hd,rfl⟩
  intro x
  obtain ⟨b,mem,h⟩ := hits x
  exact ⟨b,mem,(shifted_bad_iff G U z w _).mp h⟩

/-! ## One positive-word law for every real tolerance -/

/-- Use tolerance 1/v. Rounding the reciprocal costs a factor of at most
four in the word length. -/
theorem reciprocal (low : 0 < δ) (high : δ < 1) :
    ∃ v : Nat, 0 < v ∧ 1 ≤ v * δ ∧ v * δ ≤ 2 := by
  let v := ⌈1 / δ⌉₊
  have lower : 1 / δ ≤ v := Nat.le_ceil _
  have upper : (v : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have vp : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) lower
  refine ⟨v,by exact_mod_cast vp,(div_le_iff₀ low).mp lower,?_⟩
  have h := mul_lt_mul_of_pos_right upper low
  rw [add_mul,div_mul_cancel₀ _ low.ne',one_mul] at h
  linarith

/-- Lemma 3.1. One finite weighted list of words is chosen before any
group or assignment. Its normalized pushforward is a probability law
with total variation at most δ under each generator. -/
theorem short_law (a B : Nat) (low : 0 < δ) (high : δ < 1) :
    ∃ xs : List (Atom a), 0 < Sampling.wsum Prod.snd xs ∧
      (∀ x ∈ xs, (x.1.length : ℝ) < 8 * ((a : ℝ)+1) * ((B : ℝ)+1) / δ^2 ∧ 0 < x.2) ∧
      ∀ (n : Nat) (G : FinGroup n) (S : Fin a → Fin n), n ≤ 2^B →
        let p := normalize (Sampling.wsum Prod.snd xs) (ShortLaw.values xs G S)
        Law p ∧ Tolerance G S p δ := by
  obtain ⟨v,pos,lo,hi⟩ := reciprocal low high
  obtain ⟨xs,D,cost,all⟩ := short_positive_word_law a B (by decide : 0 < 1) pos
  refine ⟨xs,D,?_,?_⟩
  · intro x mem
    obtain ⟨len,weight⟩ := cost x mem
    refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_,weight⟩
    rw [mul_one,mul_one] at len
    have limit : ((v:ℝ)*δ)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) hi 2
    calc
      (x.1.length : ℝ) * δ^2 < (2 * ((a:ℝ)+1) * ((B:ℝ)+1) * (v*v:ℝ)) * δ^2 :=
        mul_lt_mul_of_pos_right (by exact_mod_cast len) (by positivity)
      _ = 2 * ((a:ℝ)+1) * ((B:ℝ)+1) * ((v:ℝ)*δ)^2 := by ring
      _ ≤ 2 * ((a:ℝ)+1) * ((B:ℝ)+1) * 2^2 :=
        mul_le_mul_of_nonneg_left limit (by positivity)
      _ = _ := by ring
  intro n G S card
  obtain ⟨mass,tol⟩ := all n G S card
  exact ⟨normalized D mass,tolerance_of_weights D mass tol pos lo⟩

end SWP.RealWalk
