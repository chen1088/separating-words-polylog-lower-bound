import DFA.Fractions

/-!
# Inverting the shorter identity length

All rounding, transfer, balancing and inversion losses are explicit.
The input concerns only permutation identities at powers of two.
-/

namespace DFA.Revision
open Real LogEstimates
noncomputable section
universe u

/-- The gain when the degree is 2^r. -/
def gain (r : ℕ) := Nat.log 2 (r+1) + 1

lemma gain_pos (r : ℕ) : 1 ≤ gain r := by unfold gain; omega

lemma gain_le (r : ℕ) : gain r ≤ r+1 := Nat.log_lt_self _ (by omega)

lemma gain_mono {a b : ℕ} (h : a ≤ b) : gain a ≤ gain b :=
  Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ h))

lemma gain_up {a b c d : ℕ} (h : a+1 ≤ c*(b+1)^d) :
    gain a ≤ (c+d)*gain b := by
  have u : c < 2^c := Nat.lt_two_pow_self
  have v : b+1 ≤ 2^gain b := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have z := h.trans_lt (Nat.mul_lt_mul_of_lt_of_le u (Nat.pow_le_pow_left v d)
    (by positivity))
  rw [← pow_mul,← pow_add] at z
  rw [add_mul,Nat.mul_comm d]
  exact (Nat.log_lt_of_lt_pow (by omega) z).trans_le
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right c (gain_pos b)) _)

/-- The dyadic formulation does not divide by a rounded real logarithm. -/
def Short (f : ℕ → ℕ) : Prop :=
  ∃ C N : ℕ, ∀ r ≥ N, ∃ b : ℕ, f (2^r) ≤ 2^b ∧ b * gain r ≤ C*(r+1)^3

def Inverted (f : ℕ → ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N,
    (Nat.log 2 n+1)*gain (Nat.log 2 n) ≤ C*(Nat.log 2 (f n))^3

/-- Include the extra bit for balancing in the transfer. -/
theorem transfer (h : Short hS) : Short (fun k => 2*hT k) := by
  obtain ⟨C,N,H⟩ := h
  refine ⟨461+C,N+1,?_⟩
  intro r hr
  obtain ⟨b,len,cost⟩ := H r (by omega)
  have t := (pair_shortest_transfer (Inverse.two_le (by omega : 1 ≤ r))).2
  rw [Nat.clog_pow _ _ (by decide), ← pow_mul] at t
  refine ⟨1+r*(460*r+126)+b,?_,?_⟩
  · rw [pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left 2 (t.trans (Nat.mul_le_mul_left _ len))
  · rw [add_mul,add_mul 461]
    refine Nat.add_le_add ?_ cost
    apply (Nat.mul_le_mul (show 1+r*(460*r+126) ≤ 461*(r+1)^2 by nlinarith)
      (gain_le r)).trans
    rw [mul_assoc,←pow_succ]

/-- Use the next power of two above the number of states needed by
the computable balanced pair. This avoids an inverse rounding convention. -/
theorem invert (h : Short (fun k => 2*hT k)) : Inverted Search.states := by
  obtain ⟨C,N,H⟩ := h
  let B := N+1
  refine ⟨(C+3)*(C*27),2*hT (2^B)+2,?_⟩
  intro n hn
  have hn' : 2 ≤ n := by omega
  let j := Nat.log 2 (Search.states n)
  have lo : 2^B < Search.states n := lt_of_lt_of_le
    (separation_threshold.mpr (by omega : hT (2^B) ≤ n/2)) (Search.bounds hn').1
  have bj : B ≤ j := Nat.le_log_of_pow_le (by decide) lo.le
  have no : n < 2*hT (2^(j+1)) := by
    by_contra! le
    have low : 2^(j+1) < Search.states n := lt_of_lt_of_le
      (separation_threshold.mpr (by omega : hT (2^(j+1)) ≤ n/2)) (Search.bounds hn').1
    exact (not_le.mpr low) (Nat.lt_pow_succ_log_self (by decide) _).le
  obtain ⟨b,ub,p⟩ := H (j+1) (by omega)
  have a : Nat.log 2 n+1 ≤ b := Nat.log_lt_of_lt_pow (by omega) (no.trans_le ub)
  have cap := a.trans ((Nat.le_mul_of_pos_right b (gain_pos (j+1))).trans p)
  have g := gain_up cap
  apply (Nat.mul_le_mul a g).trans
  rw [mul_left_comm b, mul_assoc (C+3)]
  apply Nat.mul_le_mul_left
  apply p.trans
  rw [mul_assoc C,show (27:ℕ)=3^3 by decide,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j+1+1 ≤ 3*j) _)


/-- Constant changes of logarithmic scale preserve both logarithms. -/
lemma Inverted.rescale {f : ℕ → ℕ} (h : Inverted f) (t : ℕ → ℕ)
    (large : ∀ b, ∃ N, ∀ n ≥ N, b ≤ t n)
    (a : ℕ) (fit : ∀ n, Nat.log 2 n + 1 ≤ a*(Nat.log 2 (t n)+1)) :
    Inverted (fun n => f (t n)) := by
  obtain ⟨C,B,u⟩ := h
  obtain ⟨N,v⟩ := large B
  refine ⟨a*(a+1)*C,N,?_⟩
  intro n hn
  have g := gain_up (d:=1) (by simpa using fit n :
    Nat.log 2 n + 1 ≤ a*(Nat.log 2 (t n)+1)^1)
  apply (Nat.mul_le_mul (fit n) g).trans
  rw [mul_mul_mul_comm, mul_assoc (a*(a+1))]
  exact Nat.mul_le_mul_left _ (u _ (v _ hn))

lemma lower_real {n s C : ℕ} (hn : 256 ≤ n)
    (h : (Nat.log 2 n+1)*gain (Nat.log 2 n) ≤ C*(Nat.log 2 s)^3) :
    log n * log (log n) ≤ (8*((C:ℝ)+1))*log s^3 := by
  have r := round_down (by omega : 0<n)
  obtain ⟨l,ll⟩ := large hn
  have r' : log (log n) ≤ ↑(gain (Nat.log 2 n)) := by
    have e := round_down (show 0 < Nat.log 2 n+1 by omega)
    rw [Nat.cast_add,Nat.cast_one] at e
    unfold gain
    push_cast
    exact (log_le_log (by linarith) r).trans e
  have b : ((Nat.log 2 n:ℝ)+1)*gain (Nat.log 2 n) ≤ (C:ℝ)*(Nat.log 2 s:ℝ)^3 := by
    exact_mod_cast h
  apply ((mul_le_mul r r' (by linarith) (by positivity)).trans b).trans
  apply (mul_le_mul (show (C:ℝ) ≤ (C:ℝ)+1 by linarith)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (lower s) 3) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem Inverted.real_bound {f : ℕ → ℕ} (h : Inverted f) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (f n : ℝ) := by
  obtain ⟨C,N,u⟩ := h
  let D := 8*((C:ℝ)+1)
  have pd : 0 < D := by unfold D; positivity
  refine ⟨D⁻¹ ^ (1/3:ℝ),by positivity,N+256,?_⟩
  intro n hn
  have big : 256 ≤ n := by omega
  obtain ⟨l,ll⟩ := large big
  have pl : 0 < log n * log (log n) := mul_pos (by linarith) (by linarith)
  have h' := u n (by omega)
  have pos : 0 < f n := by
    by_contra! bad
    rw [show f n=0 by omega] at h'
    simp [gain] at h'
  apply (le_log_iff_exp_le (by positivity)).mp
  have est : D⁻¹ * (log n * log (log n)) ≤ log (f n)^3 := by
    rw [inv_mul_le_iff₀ pd]
    exact lower_real big h'
  rw [← Real.mul_rpow (inv_nonneg.mpr pd.le) pl.le]
  apply (Real.rpow_le_rpow (by positivity) est (by norm_num : (0:ℝ)≤1/3)).trans_eq
  simpa using Real.pow_rpow_inv_natCast (log_natCast_nonneg (f n)) (by decide : 3 ≠ (0:ℕ))

theorem witnesses (h : Short hS) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (Fintype.card σ:ℝ) := by
  obtain ⟨c,p,N,H⟩ := (invert (transfer h)).real_bound
  refine ⟨c,p,N+2,?_⟩
  intro n hn
  have two : 2 ≤ n := by omega
  obtain ⟨d,l,r,same⟩ := Search.pair_valid two
  refine ⟨_,_,d,l,r,same,?_⟩
  intro σ _ A sep
  exact (H n (by omega)).trans (by exact_mod_cast Search.le_card A two sep)

theorem ranks (h : Short hS) (α : ℝ) (lo : 0≤α) (hi : α<1) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b=y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, (z.length:ℝ) ≤ α*(log n/log 2) →
        exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (wordRank A z:ℝ) := by
  obtain ⟨a,ha,fit⟩ := Cubic.choose_margin hi
  have lower := (invert (transfer h)).rescale (fun n => 2^ShortWords.scale a n) (by
    intro b
    obtain ⟨N,H⟩ := ShortWords.scale_large a b
    exact ⟨N,fun n hn => (H n hn).trans Nat.lt_two_pow_self.le⟩) (a+2) (by
    intro n
    rw [Nat.log_pow (by decide : 1<2)]
    exact Nat.lt_mul_div_succ _ (by omega))
  obtain ⟨c,pos,B,low⟩ := lower.real_bound
  obtain ⟨N,high⟩ := ShortWords.available ha
  obtain ⟨M,H⟩ := ShortWords.scale_large a a
  refine ⟨c,pos,B+N+M+1,?_⟩
  intro n hn
  obtain ⟨big,len⟩ := high n (by omega)
  obtain ⟨x,y,ne,hx,hy,same,force⟩ := ShortWords.fixed_budget.{u} big len
  refine ⟨x,y,ne,hx,hy,same,?_⟩
  intro σ _ A sep z hz
  have ok := hz.trans (Cubic.fraction_room lo fit (by omega : 0<n) (H n (by omega)))
  exact (low n (by omega)).trans (by exact_mod_cast force σ A sep z (by exact_mod_cast ok))

end
end DFA.Revision

namespace DFA.Revision
noncomputable section
open Real LogEstimates
universe u

lemma length_real {k b C : ℕ} (big : 256 ≤ k)
    (p : b*gain (Nat.clog 2 k) ≤ C*(Nat.clog 2 k+1)^3) :
    ((2^b:ℕ):ℝ) ≤ exp ((27*((C:ℝ)+1))*log k ^ 3 / log (log k)) := by
  let r := Nat.clog 2 k
  have ub : log k ≤ (r:ℝ) := by
    apply (real_le (by omega : 0<k) (Nat.le_pow_clog (by decide : 1<2) _)).trans
    exact (mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg _)).trans_eq (mul_one _)
  obtain ⟨l,ll⟩ := large big
  have u : log (log k) ≤ (gain r:ℝ) := by
    have e := round_down (show 0 < r+1 by omega)
    rw [Nat.cast_add,Nat.cast_one] at e
    unfold gain
    push_cast
    exact (log_le_log (by linarith) (by linarith)).trans e
  have h : (b:ℝ)*gain r ≤ (C:ℝ)*((r:ℝ)+1)^3 := by exact_mod_cast p
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  apply (le_div_iff₀ (by linarith : 0 < log (log k))).mpr
  apply ((mul_le_mul ((mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg b)).trans_eq
    (mul_one _)) u (by linarith) (by positivity)).trans h).trans
  apply (mul_le_mul (show (C:ℝ) ≤ (C:ℝ)+1 by linarith)
    (pow_le_pow_left₀ (by positivity) (ceil_le big).1 3) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem balanced_identities (h : Short hS) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      (x.length:ℝ) ≤ exp (C * log k ^ 3 / log (log k)) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y := by
  obtain ⟨C,N,H⟩ := transfer h
  refine ⟨27*((C:ℝ)+1),by positivity,2^N+256,?_⟩
  intro k hk
  let r := Nat.clog 2 k
  have kr : k ≤ 2^r := Nat.le_pow_clog (by decide) _
  have big : N ≤ r := by
    have e := Nat.clog_mono_right 2 (show 2^N ≤ k by omega)
    rwa [Nat.clog_pow _ _ (by decide)] at e
  obtain ⟨b,len,p⟩ := H r big
  obtain ⟨x,y,ne,lx,ly,same,good⟩ := balanced (2^r)
  refine ⟨x,y,ne,lx.trans ly.symm,same,?_,fun _ _ A hA => good.eval_eq A (hA.trans kr)⟩
  rw [lx]
  exact le_trans (by exact_mod_cast len : ((2*hT (2^r):ℕ):ℝ) ≤ ((2^b:ℕ):ℝ))
    (length_real ((Nat.le_add_left 256 _).trans hk) p)

theorem identity_lengths (h : Short hS) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N,
      hS k ≤ hT k ∧ (hT k : ℝ) ≤ exp (C * log k ^ 3 / log (log k)) := by
  classical
  obtain ⟨C,pos,N,H⟩ := balanced_identities.{0} h
  refine ⟨C,pos,N+2,?_⟩
  intro k hk
  obtain ⟨x,y,ne,len,_,size,acts⟩ := H k (by omega)
  have law : TransformationLaw k x y := by
    apply law_iff_automata.mpr
    intro M
    rw [mem_accepts,mem_accepts,acts (Fin k) M (Fintype.card_fin k).le]
  have least : hT k ≤ x.length :=
    Nat.find_min' (transformation_exists k) ⟨x,y,ne,rfl,len.symm,law⟩
  exact ⟨(pair_shortest_transfer (k:=k) (by omega)).1,
    le_trans (by exact_mod_cast least : (hT k:ℝ) ≤ (x.length:ℝ)) size⟩

end
end DFA.Revision
