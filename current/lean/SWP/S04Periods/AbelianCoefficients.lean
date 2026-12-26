import SWP.S04Periods.AbelianAction
import SWP.S04Periods.AbelianRecurrence

/-! # Corollary 4.5. Annihilation of every abelian sequence -/

namespace SWP.Abelian

open SWP.PositiveWalk Polynomial

def before {k : Nat} (f : Fin k → Fin k) (a b : Fin k) : Prop :=
  cycleLen f a < cycleLen f b ∨
    (cycleLen f a = cycleLen f b ∧ a.val < b.val)

theorem cycleLen_walk {k : Nat} {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (a : Fin k) (t : Nat) :
    cycleLen f (walk f a t) = cycleLen f a := by
  rw [walk_eq_iterate]
  exact Function.minimalPeriod_apply_iterate (periodic_of_injective hf a) t

theorem act_replaceZ {n k : Nat} {G : FinGroup n} (A : FiniteAction G k)
    (x : Fin n) (i : Nat) (z : Fin n) (p : Fin k) :
    A.act (replaceZ G x i z) p =
      A.act (G.inv z)
        (A.act (powG G x i)
          (A.act z (A.act (G.inv (powG G x i)) p))) := by
  unfold replaceZ conjPow conjBy
  rw [A.act_mul, A.act_mul, A.act_mul]

theorem replaceZ_fixes_minimal {n k : Nat} {G : FinGroup n}
    (A : FiniteAction G k) (x z : Fin n) (a : Fin k)
    (_hza : A.act z a ≠ a)
    (hmin : ∀ b : Fin k,
      before (A.act x) b a → A.act z b = b) :
    let i := cycleLen (A.act x) a * cycleLen (A.act x) (A.act z a)
    1 ≤ i ∧ i ≤ k * k ∧
      A.act (replaceZ G x i z) a = a ∧
      (∀ b : Fin k, before (A.act x) b a →
        A.act (replaceZ G x i z) b = b) := by
  intro i
  let f := A.act x
  have hf : ∀ a b : Fin k, f a = f b → a = b :=
    fun a b h => act_injective A x h
  let ra := cycleLen f a
  let rb := cycleLen f (A.act z a)
  have hra1 : 1 ≤ ra := cycleLen_pos hf a
  have hrb1 : 1 ≤ rb := cycleLen_pos hf (A.act z a)
  have hraK : ra ≤ k := cycleLen_le hf a
  have hrbK : rb ≤ k := cycleLen_le hf (A.act z a)
  have hra_pos : 0 < ra := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hra1
  have hrb_pos : 0 < rb := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hrb1
  have hi_pos : 0 < i := Nat.mul_pos hra_pos hrb_pos
  have hi1 : 1 ≤ i := Nat.succ_le_of_lt hi_pos
  have hiK : i ≤ k * k := Nat.mul_le_mul hraK hrbK
  have hgA : A.act (powG G x i) a = a := by
    rw [act_powG A x i a]
    change walk f a (ra * rb) = a
    exact walk_mul_cycle (cycleLen_fix hf a) rb
  have hgB : A.act (powG G x i) (A.act z a) = A.act z a := by
    rw [act_powG A x i (A.act z a)]
    change walk f (A.act z a) (ra * rb) = A.act z a
    rw [Nat.mul_comm ra rb]
    exact walk_mul_cycle (cycleLen_fix hf (A.act z a)) ra
  have hgiA : A.act (G.inv (powG G x i)) a = a := by
    have h := act_inv_left A (powG G x i) a
    rw [hgA] at h
    exact h
  have hgiB : A.act (G.inv (powG G x i)) (A.act z a) = A.act z a := by
    have h := act_inv_left A (powG G x i) (A.act z a)
    rw [hgB] at h
    exact h
  have hz'a : A.act (replaceZ G x i z) a = a := by
    rw [act_replaceZ A x i z a, hgiA, hgB]
    exact act_inv_left A z a
  refine ⟨hi1, hiK, hz'a, ?_⟩
  intro b hb
  have hbefore := hb
  rcases hb with hcl | ⟨hceq, hval⟩
  · -- shorter cycle: the inverse image c is also fixed
    let c := A.act (G.inv (powG G x i)) b
    have hc_cycle : cycleLen f c = cycleLen f b := by
      have hgc : A.act (powG G x i) c = b :=
        act_inv_right A (powG G x i) b
      have hwalk : walk f c i = b := by
        rw [← hgc]
        exact (act_powG A x i c).symm
      have hw := cycleLen_walk hf c i
      rw [hwalk] at hw
      exact hw.symm
    have hc_before : before f c a := by
      left
      rw [hc_cycle]
      exact hcl
    have hc_fixed : A.act z c = c := hmin c hc_before
    have hgb : A.act (powG G x i) c = b :=
      act_inv_right A (powG G x i) b
    rw [act_replaceZ A x i z b]
    change A.act (G.inv z)
      (A.act (powG G x i) (A.act z c)) = b
    rw [hc_fixed, hgb]
    have hzb : A.act z b = b := hmin b hbefore
    have h := act_inv_left A z b
    rw [hzb] at h
    exact h
  · -- same cycle length: g fixes b
    have hgb : A.act (powG G x i) b = b := by
      rw [act_powG A x i b]
      change walk f b (ra * rb) = b
      have hbcycle : cycleLen f b = ra := hceq
      rw [← hbcycle]
      exact walk_mul_cycle (cycleLen_fix hf b) rb
    have hgib : A.act (G.inv (powG G x i)) b = b := by
      have h := act_inv_left A (powG G x i) b
      rw [hgb] at h
      exact h
    rw [act_replaceZ A x i z b, hgib]
    change A.act (G.inv z)
      (A.act (powG G x i) (A.act z b)) = b
    rw [hmin b hbefore, hgb]
    have hzb : A.act z b = b := hmin b hbefore
    have h := act_inv_left A z b
    rw [hzb] at h
    exact h

/-! ## Order and measure lemmas for the adaptive replacement -/

theorem before_irrefl {k : Nat} (f : Fin k → Fin k) (a : Fin k) : ¬ before f a a := by
  simp [before]

theorem before_trans {k : Nat} {f : Fin k → Fin k} {a b c : Fin k}
    (h1 : before f a b) (h2 : before f b c) : before f a c := by
  unfold before at *
  omega

theorem before_total {k : Nat} {f : Fin k → Fin k} {a b : Fin k}
    (hne : a ≠ b) : before f a b ∨ before f b a := by
  unfold before
  omega

noncomputable instance decBefore {k : Nat} (f : Fin k → Fin k) (a b : Fin k) :
    Decidable (before f a b) := by unfold before; infer_instance

/-- Size of the final segment starting at `a` in the cycle-length order. -/
noncomputable def afterCount {k : Nat} (f : Fin k → Fin k) (a : Fin k) : Nat :=
  (Finset.univ.filter (fun p => ¬ before f p a)).card

theorem afterCount_le {k : Nat} (f : Fin k → Fin k) (a : Fin k) :
    afterCount f a ≤ k := by
  simpa [afterCount] using Finset.card_filter_le Finset.univ (fun p => ¬ before f p a)

theorem afterCount_pos {k : Nat} (f : Fin k → Fin k) (a : Fin k) :
    1 ≤ afterCount f a :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, before_irrefl f a⟩⟩

theorem afterCount_lt {k : Nat} {f : Fin k → Fin k} {a c : Fin k}
    (h : before f a c) : afterCount f c < afterCount f a := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha =>
      (Finset.mem_filter.mp hx).2 (before_trans ha h)⟩
  · intro sub
    have ha := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, before_irrefl f a⟩)
    exact (Finset.mem_filter.mp ha).2 h

theorem exists_first_moved {k : Nat} {f g : Fin k → Fin k}
    (h : ∃ p : Fin k, g p ≠ p) :
    ∃ a : Fin k, g a ≠ a ∧ ∀ b : Fin k, before f b a → g b = b := by
  let moved := Finset.univ.filter (fun p => g p ≠ p)
  have mem (p) : p ∈ moved ↔ g p ≠ p := by simp [moved]
  obtain ⟨p, hp⟩ := h
  obtain ⟨a, ha, max⟩ := moved.exists_max_image (afterCount f) ⟨p, (mem p).mpr hp⟩
  refine ⟨a, (mem a).mp ha, fun b hb => ?_⟩
  by_contra ne
  exact (afterCount_lt hb).not_ge (max b ((mem b).mpr ne))

theorem replaceZ_mem {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {x : Fin n} (hK : SubgroupP G K)
    (hxnorm : ∀ y, K y → K (conjBy G x y))
    {z : Fin n} (hz : K z) (i : Nat) :
    K (replaceZ G x i z) :=
  hK.mul_mem _ _ (hK.inv_mem z hz) (subgroup_conjPow_mem hxnorm hz i)

theorem conjPow_one_elem {n : Nat} {G : FinGroup n} (x : Fin n) :
    ∀ t : Nat, conjPow G x t G.one = G.one := by
  intro t
  induction t with
  | zero => exact conjPow_zero G x G.one
  | succ t ih =>
    rw [conjPow_succ G x t G.one, ih]
    exact conjBy_one_elem G x

theorem conjSeq_one {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {A : Type} {H : AddGroup A} (φ : MapHom G K A H) (x : Fin n) :
    ∀ t : Nat, conjSeq φ x G.one t = H.zero := by
  intro t
  unfold conjSeq
  rw [conjPow_one_elem x t]
  exact φ.map_one

section Annihilator
variable {n k : Nat} {G : FinGroup n} {K : Fin n → Prop} {A : Type} [H : AddCommGroup A]
  (actF : FiniteAction G k) (hK : SubgroupP G K) (φ : MapHom G K A H) (x : Fin n)
  (hxnorm : ∀ y, K y → K (conjBy G x y))

include actF hK hxnorm in
/-- One factor of the common product fixes the first moved point and
preserves all earlier ones. The remaining factors commute with the inductive
annihilator because we multiply in the polynomial ring before evaluation. -/
theorem kill_power (m : Nat) (z : Fin n) (hz : K z)
    (bound : ∀ a, actF.act z a ≠ a → afterCount (actF.act x) a ≤ m) :
    aeval (shift A) (differences k ^ m) (conjSeq φ x z) = 0 := by
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    by_cases moved : ∃ a, actF.act z a ≠ a
    · obtain ⟨a, ha, fix⟩ := exists_first_moved (f := actF.act x) moved
      obtain ⟨pos, le, fixes, keeps⟩ := replaceZ_fixes_minimal actF x z a ha fix
      let i := cycleLen (actF.act x) a * cycleLen (actF.act x) (actF.act z a)
      let w := replaceZ G x i z
      have size := bound a ha
      cases m with
      | zero => exact (Nat.not_lt_of_ge size (afterCount_pos _ _)).elim
      | succ m =>
        have kills := ih m (Nat.lt_succ_self m) w (replaceZ_mem hK hxnorm hz i) (by
          intro c hc
          have ne : a ≠ c := by rintro rfl; exact hc fixes
          have later := (before_total (f := actF.act x) ne).resolve_right (fun e => hc (keeps c e))
          exact Nat.le_of_lt_succ ((afterCount_lt later).trans_le size))
        have step : aeval (shift A) (X ^ i - 1 : ℤ[X]) (conjSeq φ x z) = conjSeq φ x w := by
          funext t
          rw [difference]
          exact diff_conjSeq_eq hK φ hxnorm hz i t
        obtain ⟨q, hq⟩ := factor_dvd (k := k) (i := i) pos le
        have fac : differences k ^ (m+1) = q * (differences k ^ m * (X ^ i - 1)) := by
          rw [pow_succ, hq]
          ac_rfl
        rw [fac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, step, kills, map_zero]
    · have one := actF.faithful z (fun p => Classical.byContradiction fun h => moved ⟨p,h⟩)
      rw [one, show conjSeq φ x G.one = 0 from funext (conjSeq_one φ x), map_zero]

include actF hK hxnorm in
theorem abel_annihilator (z : Fin n) (hz : K z) :
    aeval (shift A) (recurrence k) (conjSeq φ x z) = 0 :=
  kill_power actF hK φ x hxnorm k z hz (fun a _ => afterCount_le _ a)

include actF hK hxnorm in
/-- Corollary 4.5. The same integer coefficients work for every action,
subgroup, homomorphism, normalizing element and starting element. -/
theorem universal_coefficients (z : Fin n) (hz : K z) (hk : 2 ≤ k) (t : Nat) :
    conjSeq φ x z t = ∑ i : Fin (polyRecOrder k), coefficient k i t • conjSeq φ x z i :=
  recover hk _ (abel_annihilator actF hK φ x hxnorm z hz) t

end Annihilator

end SWP.Abelian
