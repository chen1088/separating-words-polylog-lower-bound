import SWP.S02Identities.StoppedPaths

/-! A single list of stopped words, independent of the transition table.
    Overflow has no atom: all estimates below use strictly stopped mass. -/

namespace SWP.Probability.StopLaw

section
variable {N K : Nat}

abbrev Atom (K : Nat) := List (Fin K) × Nat

def mass (f : List (Fin K) → Nat) (xs : List (Atom K)) :=
  Sampling.wsum (fun a => a.2 * f a.1) xs

def branches {A : Type} : (n : Nat) → (Fin n → List A) → List A
  | 0, _ => []
  | n+1, g => branches n (fun i => g i.castSucc) ++ g (Fin.last n)

theorem branches_sum (f : List (Fin K) → Nat) (n : Nat) (g : Fin n → List (Atom K)) :
    mass f (branches n g) = sumFin n (fun i => mass f (g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branches, sumFin_succ]
    exact (Sampling.wsum_append _ _ _).trans (congrArg (fun v => v + mass f (g (Fin.last n)))
      (ih (fun i => g i.castSucc)))

def prepend (c : Nat) (i : Fin K) (a : Atom K) : Atom K := (i :: a.1, c * a.2)

theorem prepend_sum (c : Nat) (i : Fin K) (xs : List (Atom K)) (f : List (Fin K) → Nat) :
    mass f (xs.map (prepend c i)) = c * mass (fun u => f (i :: u)) xs := by
  induction xs with
  | nil => exact (Nat.mul_zero c).symm
  | cons a xs ih =>
    change c * a.2 * f (i :: a.1) + mass f (xs.map (prepend c i)) =
      c * (a.2 * f (i :: a.1) + mass (fun u => f (i :: u)) xs)
    rw [ih, Nat.mul_assoc, Nat.mul_add]

def law (D K : Nat) : Nat → List (Atom K)
  | 0 => [([],1)]
  | r+1 => ([],D^(r+1)*K^(r+1)) ::
    branches K (fun i => (law D K r).map (prepend (D-1) i))

theorem mass_zero (D : Nat) (f : List (Fin K) → Nat) : mass f (law D K 0) = f [] := by
  change 1 * f [] + 0 = f []
  rw [Nat.one_mul]
  rfl

theorem mass_succ (D r : Nat) (f : List (Fin K) → Nat) :
    mass f (law D K (r+1)) = D^(r+1)*K^(r+1)*f [] +
      (D-1)*sumFin K (fun i => mass (fun u => f (i :: u)) (law D K r)) := by
  rw [law]
  change D^(r+1)*K^(r+1)*f [] + mass f (branches K (fun i => (law D K r).map (prepend (D-1) i))) = _
  rw [branches_sum, ← sumFin_mul_const]
  apply congrArg (fun v => D^(r+1)*K^(r+1)*f [] + v)
  exact sumFin_congr fun i => prepend_sum _ i _ _

theorem endpoint (D : Nat) (step : Fin N → Fin K → Fin N) (h : Nat) (s t : Fin N) :
    mass (fun w => if stepWord step s w = t then 1 else 0) (law D K h) = G D step h s t := by
  induction h generalizing s with
  | zero => rw [mass_zero]; rfl
  | succ r ih =>
    rw [mass_succ,G]
    have e : D^(r+1)*K^(r+1)*(if stepWord step s [] = t then 1 else 0) =
        (if s = t then D^(r+1)*K^(r+1) else 0) := by
      rw [stepWord]
      by_cases eq : s = t
      · rw [ite_eq_left eq,ite_eq_left eq,Nat.mul_one]
      · rw [ite_eq_right eq,ite_eq_right eq,Nat.mul_zero]
    rw [e]
    refine congrArg (fun v => (if s = t then D^(r+1)*K^(r+1) else 0) + (D-1)*v) ?_
    exact sumFin_congr fun i => ih (step s i)

/-- The same word acts on every starting point. No independence is needed. -/
theorem simultaneous (D : Nat) (step : Fin N → Fin K → Fin N)
    (H : Fin N → Prop) [DecidablePred H] (h : Nat) (f : Fin N → Fin N) :
    mass (fun w => if 0 < entryBadCount H (fun s => stepWord step (f s) w) then 1 else 0)
      (law D K h) = entryBadWeight D step H h f := by
  let test := fun (g : Fin N → Fin N) (w : List (Fin K)) =>
    if 0 < entryBadCount H (fun s => stepWord step (g s) w) then 1 else 0
  let result := fun (r : Nat) => ∀ g : Fin N → Fin N,
    mass (test g) (law D K r) = entryBadWeight D step H r g
  have base : result 0 := fun g => mass_zero D (test g)
  have next (r : Nat) (ih : result r) : result (r+1) := by
    intro g
    have e : D^(r+1)*K^(r+1)*(if 0 < entryBadCount H g then 1 else 0) =
        (if 0 < entryBadCount H g then D^(r+1)*K^(r+1) else 0) := by
      by_cases eq : 0 < entryBadCount H g
      · rw [ite_eq_left eq,ite_eq_left eq,Nat.mul_one]
      · rw [ite_eq_right eq,ite_eq_right eq,Nat.mul_zero]
    have rest : sumFin K (fun i => mass (fun u => test g (i :: u)) (law D K r)) =
        sumFin K (fun i => entryBadWeight D step H r (fun s => step (g s) i)) :=
      sumFin_congr fun i => ih (fun s => step (g s) i)
    exact (mass_succ D r (test g)).trans
      ((congrArg (fun x => x + (D-1) * sumFin K (fun i => mass (fun u => test g (i :: u)) (law D K r))) e).trans
        (congrArg (fun v => (if 0 < entryBadCount H g then D^(r+1)*K^(r+1) else 0) + (D-1)*v) rest))
  exact Nat.rec (motive := result) base next h f

/-- Total mass of genuine stops. Witness it by the single-state table,
    so the identity holds independently of any table to be sampled. -/
theorem total (D K h : Nat) (hD : 1 ≤ D) :
    Sampling.wsum Prod.snd (law D K h) + (D-1)^(h+1)*K^h = denom D K h := by
  let p : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
  let step : Fin 1 → Fin K → Fin 1 := fun _ _ => p
  have uniq (q : Fin 1) : q = p := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ q.isLt))
  have same : Sampling.wsum Prod.snd (law D K h) = G D step h p p := by
    rw [← endpoint]
    unfold mass
    apply Sampling.wsum_congr
    intro a _
    change a.2 = a.2 * (if stepWord step p a.1 = p then 1 else 0)
    rw [ite_eq_left (uniq (stepWord step p a.1)), Nat.mul_one]
  have ht := sumFin_G_add_overflow step hD h p
  rw [sumFin_succ,sumFin_zero,Nat.zero_add,uniq (Fin.last 0),overflow_weight] at ht
  rw [same]
  exact ht

theorem total_le (D K h : Nat) (hD : 1 ≤ D) :
    Sampling.wsum Prod.snd (law D K h) ≤ denom D K h :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (total D K h hD))

theorem total_pos (D K h : Nat) (hD : 1 ≤ D) (hK : 1 ≤ K) :
    0 < Sampling.wsum Prod.snd (law D K h) := by
  cases h with
  | zero => exact Nat.zero_lt_succ _
  | succ r =>
    rw [law, Sampling.wsum_cons]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hD) (Nat.pow_pos hK)) (Nat.le_add_right _ _)

theorem bounded (D K h : Nat) : ∀ a, a ∈ law D K h → a.1.length ≤ h := by
  have members {A : Type} (n : Nat) (g : Fin n → List A) (P : A → Prop)
      (ok : ∀ i a, a ∈ g i → P a) : ∀ a, a ∈ branches n g → P a := by
    induction n with
    | zero => intro a ha; cases ha
    | succ n ih =>
      intro a ha
      rw [branches] at ha
      rcases List.mem_append.mp ha with l | r
      · exact ih (fun i => g i.castSucc) (fun i => ok i.castSucc) a l
      · exact ok _ _ r
  induction h with
  | zero =>
    intro a ha
    rw [law] at ha
    cases ha with
    | head => exact Nat.le_refl _
    | tail _ ht => cases ht
  | succ r ih =>
    intro a ha
    rw [law] at ha
    cases ha with
    | head => exact Nat.zero_le _
    | tail _ ht =>
      apply members K (fun i => (law D K r).map (prepend (D-1) i)) (fun b => b.1.length ≤ r+1) _ a ht
      intro i b hb
      have inv (xs : List (Atom K)) (y : Atom K) (hy : y ∈ xs.map (prepend (D-1) i)) :
          ∃ c, c ∈ xs ∧ prepend (D-1) i c = y := by
        induction xs with
        | nil => cases hy
        | cons x tail ind =>
          cases hy with
          | head => exact ⟨x, List.Mem.head _, rfl⟩
          | tail _ ht =>
            obtain ⟨c,hc,e⟩ := ind ht
            exact ⟨c,List.Mem.tail _ hc,e⟩
      obtain ⟨c,hc,eq⟩ := inv _ _ hb
      rw [← eq]
      exact Nat.succ_le_succ (ih c hc)

end

section
open SWP.Sampling
variable {N K : Nat}

/-- The entry event only concerns images at stopping, not the entire history. -/
def entry (step : Fin N → Fin K → Fin N) (H : Fin N → Prop) [DecidablePred H]
    (a : Atom K) : Bool :=
  if 0 < entryBadCount H (fun s => stepWord step s a.1) then false else true

def transferTest (step : Fin N → Fin K → Fin N) (s t : Fin N) (a : Atom K) : Bool :=
  if stepWord step s a.1 = t then true else false

theorem entry_failure (D h : Nat) (step : Fin N → Fin K → Fin N)
    (H : Fin N → Prop) [DecidablePred H] :
    failureWeight Prod.snd (law D K h) (entry step H) =
      entryBadWeight D step H h (fun s => s) := by
  rw [← simultaneous]
  unfold failureWeight masked mass
  apply wsum_congr
  intro a _
  change (match notBool (entry step H a) with | true => a.2 | false => 0) =
    a.2 * (if 0 < entryBadCount H (fun s => stepWord step s a.1) then 1 else 0)
  unfold entry
  by_cases e : 0 < entryBadCount H (fun s => stepWord step s a.1)
  · rw [ite_eq_left e,ite_eq_left e,Nat.mul_one]; rfl
  · rw [ite_eq_right e,ite_eq_right e,Nat.mul_zero]; rfl

theorem transfer_mass (D h : Nat) (step : Fin N → Fin K → Fin N) (s t : Fin N) :
    masked Prod.snd (transferTest step s t) (law D K h) = G D step h s t := by
  rw [← endpoint]
  unfold masked mass
  apply wsum_congr
  intro a _
  change (match transferTest step s t a with | true => a.2 | false => 0) =
    a.2 * (if stepWord step s a.1 = t then 1 else 0)
  unfold transferTest
  by_cases e : stepWord step s a.1 = t
  · rw [ite_eq_left e,ite_eq_left e,Nat.mul_one]
  · rw [ite_eq_right e,ite_eq_right e,Nat.mul_zero]

private theorem cancelTwo {a b : Nat} (h : 2*a ≤ 2*b) : a ≤ b := by
  rw [Nat.two_mul,Nat.two_mul] at h
  cases Nat.le_total a b with
  | inl le => exact le
  | inr le => exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.add_le_add_right le a) h)

private theorem good_half {G B O W T : Nat} (sum : G+B=W) (totalW : W+O=T)
    (overflowLow : 2*O ≤ T) (badLow : 8*B ≤ T) : W ≤ 2*G := by
  have ow : O ≤ W := by
    rw [Nat.two_mul, ← totalW, Nat.add_comm W O] at overflowLow
    exact Nat.le_of_add_le_add_left overflowLow
  have tw : T ≤ 2*W := by
    rw [← totalW, Nat.two_mul]
    exact Nat.add_le_add_left ow W
  have le : 2*B ≤ W := by
    apply cancelTwo
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right B (by decide : 2*2 ≤ 8)) (Nat.le_trans badLow tw)
  have bg : B ≤ G := by
    rw [Nat.two_mul, ← sum, Nat.add_comm G B] at le
    exact Nat.le_of_add_le_add_left le
  rw [← sum,Nat.two_mul]
  exact Nat.add_le_add_left bg G

theorem entry_half (D : Nat) (step : Fin N → Fin K → Fin N) (hD : 2 ≤ D) (hK : 1 ≤ K)
    (H : Fin N → Prop) [DecidablePred H]
    (light : ∀ t, ¬ H t → 8*(N*N)*G D step (D*D) t t < denom D K (D*D)) :
    wsum Prod.snd (law D K (D*D)) ≤ 2 * masked Prod.snd (entry step H) (law D K (D*D)) := by
  have hd := Nat.le_trans (Nat.le_succ 1) hD
  have over := overflow_polynomial_horizon (fun (_ : Fin 1) (_ : Fin K) => (⟨0,Nat.zero_lt_succ 0⟩ : Fin 1)) D 2 hD hD ⟨0,Nat.zero_lt_succ 0⟩
  rw [overflow_weight] at over
  apply good_half (failureWeight_partition _ _ _) (total D K _ hd) over
  rw [entry_failure]
  exact simultaneous_entry_heavy_le step hd hK _ H light

theorem D_large (hN : 1 ≤ N) (hK : 1 ≤ K) : 2 ≤ stopDenominator N K :=
  Nat.le_trans (by decide : 2 ≤ 32768 * 1 * 1)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_pos hN)) (Nat.pow_pos hK))

def heavy (step : Fin N → Fin K → Fin N) (h : Nat) (t : Fin N) : Prop :=
  denom (stopDenominator N K) K h ≤ 8*(N*N)*G (stopDenominator N K) step h t t

instance heavyDec (step : Fin N → Fin K → Fin N) (h : Nat) : DecidablePred (heavy step h) :=
  fun _ => by unfold heavy; infer_instance

/-- The distribution, horizon, and success parameter are independent of the table. -/
def horizon (N K : Nat) := stopDenominator N K * stopDenominator N K

def support (N K : Nat) := law (stopDenominator N K) K (horizon N K)

def scale (N : Nat) := 16 * (N*N)

theorem scale_two (hN : 1 ≤ N) : 2 ≤ scale N :=
  Nat.le_trans (by decide : 2 ≤ 16*(1*1)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hN))

theorem entry_bound (step : Fin N → Fin K → Fin N) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    wsum Prod.snd (support N K) ≤ scale N * masked Prod.snd
      (entry step (heavy step (horizon N K))) (support N K) := by
  refine Nat.le_trans (entry_half (stopDenominator N K) step (D_large hN hK) hK _ ?_)
    (Nat.mul_le_mul_right _ (scale_two hN))
  intro t h
  exact Nat.lt_of_not_ge h

theorem nearby_bound (step : Fin N → Fin K → Fin N) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (s t z : Fin N) (hs : heavy step (horizon N K) s) (ht : heavy step (horizon N K) t)
    (u v : List (Fin K)) (hu : u.length ≤ 3) (hv : v.length ≤ 3)
    (hus : stepWord step s u = z) (hvt : stepWord step t v = z) :
    wsum Prod.snd (support N K) ≤ scale N * masked Prod.snd (transferTest step s t) (support N K) := by
  unfold support
  rw [transfer_mass]
  exact Nat.le_trans (total_le _ _ _ (Nat.le_trans (Nat.le_succ 1) (D_large hN hK)))
    (nearby_transfer step hN hK _ s t z hs ht u v hu hv hus hvt)

/-- Requirements use the same indexed letters, but may use different tables. -/
inductive Request (N K : Nat) : (Atom K → Bool) → Prop where
  | enter (step : Fin N → Fin K → Fin N) :
      Request N K (entry step (heavy step (horizon N K)))
  | move (step : Fin N → Fin K → Fin N) (s t z : Fin N)
      (hs : heavy step (horizon N K) s) (ht : heavy step (horizon N K) t)
      (u v : List (Fin K)) (hu : u.length ≤ 3) (hv : v.length ≤ 3)
      (hus : stepWord step s u = z) (hvt : stepWord step t v = z) :
      Request N K (transferTest step s t)

theorem request_bound (hN : 1 ≤ N) (hK : 1 ≤ K) {r : Atom K → Bool}
    (hr : Request N K r) :
    wsum Prod.snd (support N K) ≤ scale N * masked Prod.snd r (support N K) := by
  cases hr with
  | enter step => exact entry_bound step hN hK
  | move step s t z hs ht u v hu hv hus hvt =>
    exact nearby_bound step hN hK s t z hs ht u v hu hv hus hvt

/-- No walk estimates are premises. From a finite list of valid tests, obtain
    one list of short words satisfying them all. The sample count is independent
    of K except for whatever dependence occurs in the number of tests. -/
theorem common_samples (hN : 1 ≤ N) (hK : 1 ≤ K) (rs : List (Atom K → Bool))
    (valid : ∀ r, r ∈ rs → Request N K r) (k : Nat) (hj : rs.length < 2^k) :
    ∃ samples : List (Atom K), samples.length = 16*(N*N)*k ∧
      (∀ a, a ∈ samples → a.1.length ≤ horizon N K) ∧ Covers rs samples := by
  have hD := Nat.le_trans (Nat.le_succ 1) (D_large hN hK)
  obtain ⟨samples,len,mem,cov,_⟩ := weighted_cover Prod.snd (support N K) rs (scale N) k
    (scale_two hN) (total_pos _ _ _ hD hK) (fun r hr => request_bound hN hK (valid r hr)) hj
  exact ⟨samples,len,fun a ha => bounded _ _ _ a (mem a ha),cov⟩

end

end SWP.Probability.StopLaw
