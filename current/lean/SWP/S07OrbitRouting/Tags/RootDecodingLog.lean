import SWP.S07OrbitRouting.Tags.PrimeSchedule
import SWP.S02Identities.RealDiameterInput

/-! # Lemma 7.3 for the actual list of decoded levels -/
namespace SWP.RootSchedule

open SWP.PositiveWalk
open SWP.Schedule (Model)
open SWP.FirstTag (PrimeLabels)
open SWP.OrbitBudget (Fee)
open SWP.Earlier (picked paid)
open SWP.Earlier.RootSlots (forget assigned_indexed)
variable {n : Nat} {lab : Nat → Model → Nat} {L C : Nat} {G : FinGroup n} {ys zs : List Fee}

/-- Sum of the logarithms of the degrees decoded at one level. -/
noncomputable def levelLog : Successive.Level → ℝ
  | .derived => 0
  | .alt xs | .second xs => (xs.map fun v => Real.log v.degree).sum

private theorem decode_log {vs : List Earlier.Item} (pr : Earlier.Primes L vs) (M : Nat) :
    0 < Earlier.product (picked L M vs) ∧
    ((Earlier.decode L M vs).map (fun v => Real.log v.degree)).sum ≤
      Real.log (Earlier.product (picked L M vs)) := by
  induction vs with
  | nil => simp [Earlier.product,picked,Earlier.decode]
  | cons item vs ih =>
    obtain ⟨v,p⟩ := item
    obtain ⟨pos,le⟩ := ih (fun w q m => pr w q (.tail _ m))
    rw [Earlier.decode,picked]
    split
    next h =>
      have lt : 0 < v.degree := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
      have bound := (pr v p (.head _) h.1).2
      have hp := lt.trans_le bound
      refine ⟨Nat.mul_pos hp pos,?_⟩
      rw [Earlier.product,List.map_cons,List.sum_cons,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast bound)) le
    exact ⟨pos,le⟩

private theorem run_log {ss : List Earlier.Slot} (pr : Earlier.Assigned L ss) (M : Nat) :
    0 < Earlier.product (paid L M ss) ∧
    ((ss.map (Earlier.read L M)).map levelLog).sum ≤ Real.log (Earlier.product (paid L M ss)) := by
  induction ss with
  | nil => simp [Earlier.product,paid]
  | cons slot ss ih =>
    cases slot with
    | derived =>
      simpa only [paid,List.map_cons,List.sum_cons,Earlier.read,levelLog,zero_add] using ih pr
    | alt vs | second vs =>
      obtain ⟨x,h⟩ := decode_log pr.1 M
      obtain ⟨y,g⟩ := ih pr.2
      rw [paid,Earlier.product_append]
      refine ⟨Nat.mul_pos x y,?_⟩
      rw [List.map_cons,List.map_cons,List.sum_cons,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      exact add_le_add h g

/-- All decoded occurrences count, even if one model appears at several levels.
The assigned type primes are distinct across the schedule and divide M. -/
theorem decoding_log {K M : Nat}
    (labels : PrimeLabels lab (ModelList.plan ys zs K) (DyadicCalendar.ceilLog K) C)
    (ls : ModelList.Lists G ys zs) (pos : 0 < M) :
    (((forget lab (scheduledSlots ys zs K)).map
      (Earlier.read (DyadicCalendar.ceilLog K) M)).map levelLog).sum ≤ Real.log M := by
  have assigned := assigned_indexed labels _ scheduled_eligible
  have uniq := paid_nodup (M:=M) labels ls _ scheduled_eligible
    (slotRounds_sources _) (slotRounds_source_unique ls _) (slotRounds_fresh ls _)
    (slotRounds_nodup _)
  have q := Earlier.charges assigned M
  have dv := Earlier.divides (distinct_of_nodup _ uniq) q.prime q.common
  obtain ⟨positive,le⟩ := run_log assigned M
  exact le.trans (Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast Nat.le_of_dvd pos dv))

end SWP.RootSchedule
