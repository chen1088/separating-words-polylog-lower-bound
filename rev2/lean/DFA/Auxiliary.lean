import DFA.Offsets

/-!
# A progression for each period on the avoiding side

All entries are congruent modulo a divisor of the period and that
common residue is nonzero. The same progression has a return at
every period in the other child. No guesses about repeated outputs
enter the choice of progression.
-/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r p h D z i u : ℕ} {H S B : Finset ℕ}

def FlatFor (h : ℕ) (F : ℕ → ℕ) :=
  ∃ w, w ∣ h ∧ ¬w ∣ F 0 ∧ ∀ i, F i ≡ F 0 [MOD w]

def Auxiliary (r : ℕ) (S : Finset ℕ) (h : ℕ) :=
  ∃ F, Short r F ∧ (∀ k∈S, Returns F k (2^r*k)) ∧ FlatFor h F

def progression (D p i : ℕ) := D*(1+p*i)

lemma progression_short (env : Periods r H) (live : 0<p) (small : p≤2^r) :
    Short r (progression (core H) p) := by
  have pos := core_pos env
  refine ⟨fun i => Nat.mul_pos pos (by omega),?_,?_⟩
  · intro i j ij
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ij live) _) pos
  intro s i hi
  have k := Nat.mul_le_mul small hi
  rw [← pow_add] at k
  have b := add_power (by decide : 1≤2^0) k
  apply (Nat.mul_le_mul (core_bound env) b).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma progression_returns (pos : 0<h) (cop : (residual D h).Coprime p) (r : ℕ) :
    Returns (progression D p) h (2^r*h) := by
  refine ⟨fun i => (((add_period r h i).mul_left p).add_left 1).mul_left D,?_⟩
  let d := residual D h
  have dp : 0<d := residual_pos pos D
  obtain ⟨x,eq⟩ := Schedule.reciprocal dp cop
  let j := (x*(d-1))%d
  have bound := (Nat.mod_lt (x*(d-1)) dp).trans_le
    ((Nat.le_of_dvd pos (residual_dvd D h)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)))
  refine ⟨j,bound,(residual_iff pos D _).mpr ?_⟩
  have k : p*j ≡ d-1 [MOD d] := by
    apply ((Nat.mod_modEq _ d).mul_left p).trans
    rw [← mul_assoc]
    exact (eq.mul_right _).trans (by rw [one_mul])
  have l := k.add_left 1
  rw [Nat.add_sub_of_le dp] at l
  exact (l.dvd_iff dvd_rfl).mpr dvd_rfl

lemma auxiliary (env : Periods r H) (sub : S⊆H) (mem : h∈H) (hp : p.Prime)
    (div : p ∣ residual (core H) h) (ok : ∀ k∈S, ¬p ∣ residual (core H) k) :
    Auxiliary r S h := by
  let D := core H
  have le := (env.large_prime mem hp div).2
  refine ⟨progression D p,progression_short env hp.pos le,
    fun k hk => progression_returns (env.pos k (sub hk))
      (hp.coprime_iff_not_dvd.mpr (ok k hk)).symm _,?_⟩
  let w := p^(D.factorization p+1)
  have d : w ∣ h := survives hp (env.pos h mem) (core_pos env) div
  have a : progression D p 0 = D := by simp [progression]
  refine ⟨w,d,by rw [a]; exact missing hp (core_pos env),?_⟩
  intro i
  have m : w ∣ D*(p*i) := by
    rw [← Nat.mul_assoc]
    unfold w
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (Nat.ordProj_dvd _ _) dvd_rfl) _
  rw [a,progression,Nat.mul_add,Nat.mul_one]
  simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr m).add_left D

lemma cut_aux (env : Periods r H) (sub : B ⊆ blocksAt r z) (hh : h∈marked H B) :
    Auxiliary r (H \ marked H B) h := by
  obtain ⟨mem,p,hp,d⟩ := mem_filter.mp hh
  refine auxiliary env sdiff_subset mem (mem_filter.mp (sub hp)).2.1 d ?_
  rintro k hk f
  obtain ⟨a,b⟩ := mem_sdiff.mp hk
  exact b (mem_filter.mpr ⟨a,p,hp,f⟩)

lemma heavy_aux (env : Periods r H) (hh : h∈H \ heavy H) : Auxiliary r (heavy H) h := by
  obtain ⟨p,hp,d⟩ := surviving_prime env hh
  refine auxiliary env (filter_subset _ _) (mem_sdiff.mp hh).1 hp d ?_
  intro k hk
  obtain ⟨mem,dv⟩ := mem_filter.mp hk
  have e := (residual_iff (env.pos _ mem) (core H) 1).mp (by simpa using dv)
  exact fun f => hp.not_dvd_one (dvd_trans f e)

end
end DFA.Splitting
