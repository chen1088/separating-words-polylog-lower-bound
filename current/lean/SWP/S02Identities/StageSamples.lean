import SWP.S02Identities.FullGrowth
import SWP.S02Identities.Invariance
import SWP.S02Identities.StopLaw

/-! Decode a sampled index word to a move over the current stage alphabet.
    The decoder is fixed before choosing a transition table. -/
namespace SWP.Probability.StopLaw
open SWP.Sweep SWP.ConcreteSweep SWP.Width
variable {Γ : Type} {K N : Nat}

def indexedStep (letters : Fin K → List Γ) (t : Fin N → Γ → Fin N) :=
  fun (s : Fin N) (i : Fin K) => Act t s (letters i)

theorem decode_run (letters : Fin K → List Γ) (t : Fin N → Γ → Fin N)
    (s : Fin N) (w : List (Fin K)) :
    Act t s (w.map letters).flatten = stepWord (indexedStep letters t) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    change Act t s (letters i ++ (w.map letters).flatten) = stepWord (indexedStep letters t) (Act t s (letters i)) w
    rw [Act_append,ih]

private theorem mapped {A B : Type} {a : A} {xs : List A} (h : a ∈ xs) (f : A → B) :
    f a ∈ xs.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail (f b) ih

private theorem preimage {A B : Type} {xs : List A} {b : B} {f : A → B} (h : b ∈ xs.map f) :
    ∃ a, a ∈ xs ∧ f a = b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨x,List.Mem.head _,rfl⟩
    | tail _ ht =>
      obtain ⟨a,ha,e⟩ := ih ht
      exact ⟨a,List.Mem.tail _ ha,e⟩

def decode (letters : Fin K → List Γ) (a : Atom K) : MoveWord Γ := a.1.map letters

def stageList (st : Stage Γ) (letters : Fin K → List Γ) (legal : ∀ i, letters i ∈ st.A)
    (xs : List (Atom K)) : SweepList st where
  moves := xs.map (decode letters)
  movesInA := by
    intro v hv b hb
    obtain ⟨a,_,rfl⟩ := preimage hv
    obtain ⟨i,_,rfl⟩ := preimage (show b ∈ a.1.map letters from hb)
    exact legal i

theorem stage_lengths (st : Stage Γ) (letters : Fin K → List Γ) (legal : ∀ i, letters i ∈ st.A)
    (xs : List (Atom K)) (h : ∀ a, a ∈ xs → a.1.length ≤ horizon N K) :
    (stageList st letters legal xs).moves.length = xs.length ∧
    ∀ v, v ∈ (stageList st letters legal xs).moves → v.length ≤ horizon N K := by
  refine ⟨List.length_map _,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := preimage (show v ∈ xs.map (decode letters) from hv)
  change (a.1.map letters).length ≤ _
  rw [List.length_map]
  exact h a ha

/-- Translate at most three old graph moves to the indexed words used in
    the probability bound. Reflexive steps consume no letters. -/
theorem one_more {st : Stage Γ} (letters : Fin K → List Γ)
    (onto : ∀ w, w ∈ st.A → ∃ i, letters i = w) (t : Fin N → Γ → Fin N)
    {s p q : Fin N} {n : Nat} (e : One (Edge t st.A) p q)
    (prev : ∃ u : List (Fin K), u.length ≤ n ∧ stepWord (indexedStep letters t) s u = p) :
    ∃ u : List (Fin K), u.length ≤ n+1 ∧ stepWord (indexedStep letters t) s u = q := by
  obtain ⟨u,hu,ep⟩ := prev
  rcases e with rfl | ⟨w,hw,ew⟩
  · exact ⟨u,Nat.le_succ_of_le hu,ep⟩
  obtain ⟨i,rfl⟩ := onto w hw
  have app (v : List (Fin K)) (x : Fin N) : stepWord (indexedStep letters t) x (v ++ [i]) =
      Act t (stepWord (indexedStep letters t) x v) (letters i) := by
    induction v generalizing x with
    | nil => rfl
    | cons j v ih => exact ih (indexedStep letters t x j)
  refine ⟨u ++ [i],?_,?_⟩
  · rw [List.length_append]; exact Nat.succ_le_succ hu
  · rw [app,ep]; exact ew.symm

theorem three_word {st : Stage Γ} (letters : Fin K → List Γ)
    (onto : ∀ w, w ∈ st.A → ∃ i, letters i = w) (t : Fin N → Γ → Fin N)
    {s z : Fin N} (h : Three (Edge t st.A) s z) :
    ∃ u : List (Fin K), u.length ≤ 3 ∧ stepWord (indexedStep letters t) s u = z := by
  obtain ⟨b,⟨a,ha,hb⟩,hz⟩ := h
  exact one_more letters onto t hz (one_more letters onto t hb
    (one_more letters onto t ha ⟨[],Nat.le_refl 0,rfl⟩))

open SWP.Sampling

private theorem hit_all (step : Fin N → Fin K → Fin N) (H : Fin N → Prop) [DecidablePred H]
    (a : Atom K) (e : entry step H a = true) (s : Fin N) : H (stepWord step s a.1) := by
  by_cases hs : H (stepWord step s a.1)
  · exact hs
  · have le := le_sumFin (fun i => if H (stepWord step i a.1) then 0 else 1) s
    change (if H (stepWord step s a.1) then 0 else 1) ≤
      entryBadCount H (fun i => stepWord step i a.1) at le
    rw [ite_eq_right hs] at le
    unfold entry at e
    rw [ite_eq_left (show 0 < entryBadCount H (fun i => stepWord step i a.1) from le)] at e
    cases e

private theorem hit_pair (step : Fin N → Fin K → Fin N) (s t : Fin N) (a : Atom K)
    (e : transferTest step s t a = true) : stepWord step s a.1 = t := by
  by_cases he : stepWord step s a.1 = t
  · exact he
  · unfold transferTest at e
    rw [ite_eq_right he] at e
    cases e

abbrev IndexedTable (N : Nat) (Γ : Type) := Fin N → Γ → Fin N

def checkPair (st : Stage Γ) (lab : Fin K → List Γ) (t : IndexedTable N Γ)
    (p : Fin N × Fin N) : Atom K → Bool :=
  let step := indexedStep lab t
  let H := heavy step (horizon N K)
  if H p.1 ∧ H p.2 ∧ nearbyBool (Catalog.points N) st t p.1 p.2 = true then
    transferTest step p.1 p.2 else entry step H

def testsFor (st : Stage Γ) (lab : Fin K → List Γ) (t : IndexedTable N Γ) : List (Atom K → Bool) :=
  entry (indexedStep lab t) (heavy (indexedStep lab t) (horizon N K)) ::
    (allPairs (Catalog.points N)).map (checkPair st lab t)

theorem tests_valid {st : Stage Γ} (lab : Fin K → List Γ)
    (onto : ∀ w, w ∈ st.A → ∃ i, lab i = w) (t : IndexedTable N Γ) :
    ∀ r, r ∈ testsFor st lab t → Request N K r := by
  intro r hr
  unfold testsFor at hr
  cases hr with
  | head => exact .enter _
  | tail _ hm =>
    obtain ⟨⟨s,q⟩,_,rfl⟩ := preimage hm
    let step := indexedStep lab t
    let H := heavy step (horizon N K)
    change Request N K (if H s ∧ H q ∧ nearbyBool (Catalog.points N) st t s q = true then
      transferTest step s q else entry step H)
    by_cases h : H s ∧ H q ∧ nearbyBool (Catalog.points N) st t s q = true
    · rw [ite_eq_left h]
      obtain ⟨z,hs,hq⟩ := (nearbyBool_true_iff _ (@Catalog.point N) st t s q).mp h.2.2
      obtain ⟨u,hu,es⟩ := three_word lab onto t hs
      obtain ⟨v,hv,eq⟩ := three_word lab onto t hq
      exact .move step s q z h.1 h.2.1 u v hu hv es eq
    · rw [ite_eq_right h]
      exact .enter _

/-- Both fields refer to the *same* heavy set, avoiding choice of a new
    witness between the graph and probability parts. -/
def GoodAt (st : Stage Γ) (sl : SweepList st) (t : IndexedTable N Γ) : Prop :=
  ∃ c : TableCover t st sl N, ∀ s, c.H s → ∀ z, Two (Edge t st.A) s z → Path (Edge t st.A) z s

theorem realized (hN : 1 ≤ N) (hK : 1 ≤ K) {st : Stage Γ} (lab : Fin K → List Γ)
    (legal : ∀ i, lab i ∈ st.A) (onto : ∀ w, w ∈ st.A → ∃ i, lab i = w)
    (t : IndexedTable N Γ) (xs : List (Atom K)) (cov : Covers (testsFor st lab t) xs) :
    GoodAt st (stageList st lab legal xs) t := by
  let step := indexedStep lab t
  let H := heavy step (horizon N K)
  let sl := stageList st lab legal xs
  obtain ⟨a,ha,ea⟩ := cov (entry step H) (List.Mem.head _)
  have lands (s : Fin N) : H (Act t s (decode lab a).flatten) := by
    unfold decode
    rw [decode_run]
    exact hit_all step H a ea s
  obtain ⟨i,hi,hit⟩ := exists_split_lands t H sl.moves (mapped ha (decode lab)) lands
  have sends : ∀ s q z, H s → H q → Three (Edge t st.A) s z → Three (Edge t st.A) q z →
      ∃ v, v ∈ sl.moves ∧ Act t s v.flatten = q := by
    intro s q z hs hq us uq
    have near := (nearbyBool_true_iff _ (@Catalog.point N) st t s q).mpr ⟨z,us,uq⟩
    have mem : (s,q) ∈ allPairs (Catalog.points N) := by
      exact (mem_allPairs _ _).mpr ⟨Catalog.point s,Catalog.point q⟩
    obtain ⟨b,hb,eb⟩ := cov (checkPair st lab t (s,q)) (List.Mem.tail _ (mapped mem _))
    change (if H s ∧ H q ∧ nearbyBool (Catalog.points N) st t s q = true then
      transferTest step s q else entry step H) b = true at eb
    rw [ite_eq_left (show H s ∧ H q ∧ nearbyBool (Catalog.points N) st t s q = true from ⟨hs,hq,near⟩)] at eb
    refine ⟨decode lab b,mapped hb (decode lab),?_⟩
    unfold decode
    rw [decode_run]
    exact hit_pair step s q b eb
  refine ⟨⟨i,hi,H,hit,sends⟩,?_⟩
  intro x hx z hz
  exact back_of_heavy t st lab (fun y => y) step onto legal (fun _ _ => rfl)
    (fun _ _ e => e) hN hK (horizon N K) x z hx hz

/-- A uniform list over a family of tables, with explicit cost. -/
theorem family (hN : 1 ≤ N) (hK : 1 ≤ K) (st : Stage Γ) (lab : Fin K → List Γ)
    (legal : ∀ i, lab i ∈ st.A) (onto : ∀ w, w ∈ st.A → ∃ i, lab i = w)
    (tables : List (IndexedTable N Γ)) (k : Nat) (size : tables.length * (N*N + 1) < 2^k) :
    ∃ sl : SweepList st, sl.moves.length = 16*(N*N)*k ∧
      (∀ v, v ∈ sl.moves → v.length ≤ horizon N K) ∧ ∀ t, t ∈ tables → GoodAt st sl t := by
  let rs := expand tables (testsFor st lab)
  have valid (r : Atom K → Bool) (hr : r ∈ rs) : Request N K r := by
    obtain ⟨t,_,ht⟩ := mem_expand_elim hr
    exact tests_valid lab onto t r ht
  have count (ts : List (IndexedTable N Γ)) :
      (expand ts (testsFor st lab)).length = ts.length * (N*N+1) := by
    induction ts with
    | nil => exact (Nat.zero_mul _).symm
    | cons t ts ih =>
      change (testsFor st lab t ++ expand ts (testsFor st lab)).length = (ts.length+1)*(N*N+1)
      rw [List.length_append,ih,Nat.succ_mul,Nat.add_comm (testsFor st lab t).length]
      unfold testsFor
      rw [List.length_cons, List.length_map,SWP.allPairs_length,
        SWP.catalog_points_length]
  have bound : rs.length < 2^k := by unfold rs; rw [count]; exact size
  obtain ⟨xs,len,short,cov⟩ := common_samples hN hK rs valid k bound
  obtain ⟨cnt,lim⟩ := stage_lengths st lab legal xs short
  refine ⟨stageList st lab legal xs,cnt.trans len,lim,?_⟩
  intro t ht
  exact realized hN hK lab legal onto t xs (fun r hr => cov r (mem_expand_intro ht hr))

/-- An enumeration by exactly as many indices as the list has entries. -/
private theorem indexList {A : Type} (xs : List A) :
    ∃ lab : Fin xs.length → A, (∀ i, lab i ∈ xs) ∧ ∀ w, w ∈ xs → ∃ i, lab i = w := by
  induction xs with
  | nil =>
    refine ⟨fun i => (Nat.not_lt_zero _ i.isLt).elim,?_,?_⟩
    · intro i; exact (Nat.not_lt_zero _ i.isLt).elim
    · intro w hw; cases hw
  | cons x xs ih =>
    obtain ⟨v,mem,onto⟩ := ih
    refine ⟨Catalog.snoc v x,?_,?_⟩
    · intro i
      unfold Catalog.snoc
      by_cases h : i.val < xs.length
      · rw [dite_eq_left h]; exact List.Mem.tail _ (mem _)
      · rw [dite_eq_right h]; exact List.Mem.head _
    · intro w hw
      cases hw with
      | head =>
        refine ⟨⟨xs.length,Nat.lt_succ_self _⟩,?_⟩
        unfold Catalog.snoc
        exact dite_eq_right (Nat.lt_irrefl xs.length)
      | tail _ hm =>
        obtain ⟨i,hi⟩ := onto w hm
        refine ⟨Catalog.up i,?_⟩
        unfold Catalog.snoc
        rw [dite_eq_left (show (Catalog.up i).val < xs.length from i.isLt)]
        exact hi

private theorem table_size (n g : Nat) :
    (n^n)^g * (n*n+1) < 2 ^ SWP.requirementExponent n g := by
  have scale : (n^n)^g ≤ 2^(g*(n*n)) := by
    have e := Nat.pow_le_pow_left (Nat.pow_le_pow_left (SWP.Growth.le_two_pow n) n) g
    rw [← Nat.pow_mul 2 n n,← Nat.pow_mul 2 (n*n) g,Nat.mul_comm (n*n) g] at e
    exact e
  have b := Nat.mul_le_mul scale (SWP.Growth.le_two_pow (n*n+1))
  rw [← Nat.pow_add, ← Nat.add_assoc] at b
  let a := g*(n*n)+n*n+1
  have lt : 2^a < 2^(a+1) := by
    rw [Nat.pow_succ 2 a,Nat.mul_comm (2^a) 2,Nat.two_mul]
    exact Nat.add_le_add_left (Nat.pow_pos (Nat.zero_lt_succ 1)) (2^a)
  exact Nat.lt_of_le_of_lt b lt

/-- `lem:common-list`, finite labelled vertices. One list is chosen before all
    tables. Both the split and the heavy predicate may depend on the table. -/
theorem common_list [DecidableEq Γ] (N : Nat) (hN : 1 ≤ N) (st : Stage Γ)
    (alphabet : ∀ a : Γ, a ∈ st.letters) :
    ∃ sl : SweepList st,
      sl.moves.length = 16*(N*N)*SWP.requirementExponent N st.letters.length ∧
      (∀ v, v ∈ sl.moves → v.length ≤ horizon N st.A.length) ∧
      ∀ t : IndexedTable N Γ, GoodAt st sl t := by
  obtain ⟨lab,legal,onto⟩ := indexList st.A
  obtain ⟨i,_⟩ := onto st.R st.rIn
  have hk : 1 ≤ st.A.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let tables : List (IndexedTable N Γ) := SWP.tableEnum st.letters
  have sz : tables.length * (N*N+1) < 2 ^ SWP.requirementExponent N st.letters.length := by
    unfold tables
    rw [SWP.tableEnum_length]
    exact table_size _ _
  obtain ⟨sl,len,short,good⟩ := family hN hk st lab legal onto tables _ sz
  refine ⟨sl,len,short,?_⟩
  intro t
  obtain ⟨u,hu,e⟩ := SWP.tableEnum_total st.letters alphabet t
  obtain ⟨c,back⟩ := good u hu
  exact ⟨SWP.tableCover_congr (fun x a => (e x a).symm) st sl N c,
    SWP.back_congr (fun x a => (e x a).symm) st c.H back⟩
end SWP.Probability.StopLaw
