import SWP.S08OrbitComparisons.Root.Trials.Point

/-! # Uniform mixed trials for every split -/
namespace SWP.RootMix

open SWP.PositiveWalk
open SWP.OneSplit (branch)
open SWP.RootBatch (Builds Naming)

def degree (C h s z e v : Nat) := max (Choice.count C z) (trialDegree C h s z e v)

theorem build (C h s z e v : Nat) : Builds C h s z e v (degree C h s z e v) := by
  classical
  intro K n l q r t L G steps O M lab S E I J A tag cut early a u
  let own := branch J A tag cut true
  obtain ⟨b,len,menu,valid,hit⟩ := u.menu
  choose refs price both using fun i => paired u (valid i)
  have all (c : Choice lab own b) :
      ∃ T, Result S I J A own a (c.accepts menu refs S) L (trialDegree C h s z e v) T := by
    obtain ⟨w,ready,_⟩ := both c.seed
    exact one_trial u (valid c.seed) (price c.seed) ready
      (Nat.succ_pos c.clock.val) c.clock.isLt c.region c.point
  choose T ok using all
  have back (j : Fin b) (x) (hx : own x) {m d} {T : FinGroup m} (u : Naming (O x) T d) :
      Row.ReturnBound u.act (evalPositive G S (refs j)) K (menu j).p := by
    obtain ⟨_,_,ret⟩ := both j
    exact ret x hx u
  obtain ⟨k,bound,⟨index⟩⟩ := Choice.bound lab own len
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) u.big
  refine ⟨k,Nat.le_trans bound (Nat.pow_le_pow_right pos (le_max_left _ _)),
    fun h => T (index.symm h),fun _ => (ok _).1,
    fun _ => (ok _).2.1.increase pos (le_max_right _ _),?_⟩
  intro x hx
  obtain ⟨c,yes⟩ := Choice.cover (lab:=lab) u.big hit back hx
  refine ⟨index c,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact (ok c).2.2 x yes

end SWP.RootMix
