import SWP.S06FactorActions.Dictionaries.FinalUpdate

/-! # Event averaging with short representatives for left translations -/

namespace SWP.LocalActions
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Probability (sumFin sumFin_congr)
open SWP.Probability.StopLaw (Atom)
open SWP.Section (Hom index numbered_cosets)
open SWP.Stabilize (Reps)
open SWP.Affine (gp)
open SWP.CosetWords (Whole SignedGenerates diam)
variable {n m a b f r D u v h j k t q e w N B R p : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin 2 → Fin n} {H : Fin n → Prop} {x y : Fin n} {π : Fin n → Fin m} {z : Fin m}
set_option exponentiation.threshold 1000

theorem average (G : FinGroup n) (μ : Fin n → Nat) (E : Fin n → Prop) [DecidablePred E] :
    sumFin n (fun g => eventMass μ (translateEvent G g E)) = sumFin n μ * coreCard E := by
  unfold eventMass
  rw [Probability.sumFin_swap,← Probability.sumFin_mul_right_const]
  apply sumFin_congr
  intro x
  let V := fun g => E (G.mul g x)
  let _ : DecidablePred V := fun g => inferInstanceAs (Decidable (E (G.mul g x)))
  have eq : coreCard E = coreCard V := card_reindex (mulRightBij G x) (fun _ => Iff.rfl)
  rw [eq,← Enlarge.constant (μ x) V]
  apply sumFin_congr
  intro g
  by_cases h : V g
  · rw [ite_eq_left (show translateEvent G g E x from h),ite_eq_left h]
  rw [ite_eq_right (show ¬translateEvent G g E x from h),ite_eq_right h]

def Quick (G : FinGroup n) (S : Fin 2 → Fin n) (E : Fin n → Prop) (D : Nat) :=
  ∀ g, ∃ w : SignedWord 2, w.length ≤ D ∧
    ∀ x, E (G.mul g x) ↔ E (G.mul (evalWord G S w) x)

theorem change (G : FinGroup n) (S : Fin 2 → Fin n) (E : Fin n → Prop) [DecidablePred E]
    (quick : Quick G S E D) (μ : Fin n → Nat) (tol : Tolerates G S μ 1 v) (g) :
    eventMass μ (translateEvent G g E) * v ≤ eventMass μ E * v + 2*sumFin n μ*D := by
  obtain ⟨w,len,eq⟩ := quick g
  let y := evalWord G S w
  have same : eventMass μ (translateEvent G g E) = eventMass (translate G y μ) E := by
    rw [eventMass_translate]
    apply sumFin_congr
    intro x
    by_cases h : E (G.mul g x)
    · rw [ite_eq_left (show translateEvent G g E x from h),
        ite_eq_left (show translateEvent G y E x from (eq x).mp h)]
    rw [ite_eq_right (show ¬translateEvent G g E x from h),
      ite_eq_right (show ¬translateEvent G y E x from fun e => h ((eq x).mpr e))]
  rw [same]
  have bound := translate_eval_le G S μ 1 v tol y w rfl
  rw [Nat.mul_one] at bound
  apply Nat.le_trans (Nat.mul_le_mul_right v (eventMass_le _ _ _))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans bound (Nat.mul_le_mul_left _ len)) _

theorem sample (G : FinGroup n) (S : Fin 2 → Fin n) (E : Fin n → Prop) [DecidablePred E]
    (quick : Quick G S E D) (μ : Fin n → Nat) (tol : Tolerates G S μ 1 (4*R*D))
    (pd : 0 < D) (pr : 0 < R) (size : n ≤ R * coreCard E) :
    sumFin n μ ≤ 2*R*eventMass μ E := by
  let v := 4*R*D
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) pr) pd
  have le := Probability.sumFin_const_le (change G S E quick μ tol)
  rw [Probability.sumFin_mul_right_const,average,Nat.mul_right_comm,
    Nat.mul_add] at le
  have pe : 2*R*(n*(2*sumFin n μ*D)) = n*(sumFin n μ*v) := by
    rw [Nat.mul_left_comm (2*R) n,← Nat.mul_assoc (2*R),
      ← Nat.mul_assoc (2*R),Nat.mul_right_comm (2*R*2),Nat.mul_comm _ (sumFin n μ),
      Nat.mul_right_comm 2 R]
  have pn := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt
  have h := Enlarge.transfer pn size le (Nat.le_of_eq pe)
  rw [← Nat.mul_assoc (2*R)] at h
  exact Nat.le_of_mul_le_mul_right h p

/-! ## Nonempty binary samples and events invariant under a short-index subgroup -/

def tip : Fin 2 := ⟨0,by decide⟩
def endWord (x : Atom 2) := x.1 ++ [tip]

theorem end_length {x : Atom 2} (hx : x ∈ Enlarge.samples 2 B D R) :
    (endWord x).length ≤ Enlarge.horizon 2 B D R := by
  rw [endWord,List.length_append]
  exact (ShortLaw.support hx).1

theorem frequency (G : FinGroup n) (S : Fin 2 → Fin n) (E : Fin n → Prop)
    [DecidablePred E] (quick : Quick G S E D) (order : n ≤ 2^B)
    (pd : 0 < D) (pr : 0 < R) (size : n ≤ R * coreCard E) :
    wsum Prod.snd (Enlarge.samples 2 B D R) ≤ 2*R*
      wsum (fun x => if E (evalPositive G S (endWord x)) then x.2 else 0)
        (Enlarge.samples 2 B D R) := by
  let y := evalPositive G S [tip]
  let E' (g) := E (G.mul g y)
  let _ : DecidablePred E' := fun g => inferInstanceAs (Decidable (E (G.mul g y)))
  have eq : coreCard E = coreCard E' := card_reindex (mulRightBij G y) (fun _ => Iff.rfl)
  have fast : Quick G S E' D := by
    intro g
    obtain ⟨w,len,h⟩ := quick g
    refine ⟨w,len,fun x => ?_⟩
    unfold E'
    rw [G.mul_assoc,G.mul_assoc]
    exact h _
  let N := Enlarge.horizon 2 B D R
  have tol := ShortLaw.tolerates (N:=N) (u:=1) (v:=4*R*D) G S order
    (by rw [Nat.one_mul,Nat.mul_one]; exact Nat.le_refl _)
  have h := sample G S E' fast _ tol pd pr (eq ▸ size)
  rw [sumFin_congr (ShortLaw.values_eq 2 N G S),sumFin_averageInducedNum,
    Compression.pullback] at h
  rw [Enlarge.samples,ShortLaw.total_mass]
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  apply wsum_le
  intro x _
  rw [endWord,word_eval_append]

section
open SWP.SimultaneousLinear (Bounded budget)
variable [DecidablePred H]

/-! ## A short representative preserving every local reading after right multiplication -/

theorem representatives (group : FiniteSubgroup G H) (gen : SignedGenerates G S)
    (fit : index G Whole H ≤ b) : Reps G H (Bounded G S) b := by
  obtain ⟨f,cos,onto⟩ := numbered_cosets group
  have pick (j) : ∃ w, f (evalWord G S w) = j ∧
      (j = f G.one → evalWord G S w = G.one) := by
    by_cases eq : j = f G.one
    · exact ⟨[],eq.symm,fun _ => rfl⟩
    obtain ⟨x,rfl⟩ := onto j
    obtain ⟨w,rfl⟩ := gen x
    exact ⟨w,rfl,fun e => (eq e).elim⟩
  obtain ⟨u,hu⟩ := CosetWords.finite_selection _ pick
  obtain ⟨v,hv,len⟩ := CosetWords.short_transversal G S cos
    (T:=u) ⟨(hu _).2 rfl,fun _ => (hu _).1⟩
  intro x
  exact ⟨_,⟨v (f x),Nat.le_trans (len _) (Nat.le_trans (Nat.sub_le _ _) fit),rfl⟩,
    (cos _ _).mp (hv.2 x).symm⟩

def liftCost (b D : Nat) := D*(b+1+b)+b

theorem lift (group : FiniteSubgroup G H) (gen : SignedGenerates G S)
    (fit : index G Whole H ≤ b) (ep : Onto G H T π) (dia : diam T ≤ D) :
    Reps G (fiber H π T.one) (Bounded G S) (liftCost b D) := by
  have h := budget G S
  have r := representatives group gen fit
  have generators := SimultaneousLinear.schreier h group (SimultaneousLinear.generated gen) r
  apply SimultaneousLinear.lift_reps h r
  intro x hx
  obtain ⟨y,hy,eq,len⟩ := Stabilize.diameter_lift h group generators ep (π x)
  have hom : Hom G H T π := ep.mul
  refine ⟨y,h.up len (Nat.mul_le_mul_right _ dia),group.2.1 _ _ hx (group.2.2 _ hy),?_⟩
  rw [hom _ _ hx (group.2.2 _ hy),hom.inv group hy,eq,T.mul_inv]

def Reads (H : Fin n → Prop) (π : Fin n → Fin m) (E : Fin m → Prop) (x) :=
  H x ∧ E (π x)

instance decReads (H : Fin n → Prop) [DecidablePred H] (π : Fin n → Fin m)
    (E : Fin m → Prop) [DecidablePred E] : DecidablePred (Reads H π E) :=
  fun x => inferInstanceAs (Decidable (H x ∧ E (π x)))

omit [DecidablePred H] in
theorem stable (group : FiniteSubgroup G H) (hom : Hom G H T π)
    (E : Fin m → Prop) (hz : fiber H π T.one x) (y) :
    Reads H π E (G.mul x y) ↔ Reads H π E y := by
  constructor
  · rintro ⟨mem,hit⟩
    have hy := (mul_mem group hz.1 y).mp mem
    rw [hom _ _ hz.1 hy,hz.2,T.one_mul] at hit
    exact ⟨hy,hit⟩
  rintro ⟨hy,hit⟩
  exact ⟨group.2.1 _ _ hz.1 hy,by rw [hom _ _ hz.1 hy,hz.2,T.one_mul]; exact hit⟩

theorem quick (group : FiniteSubgroup G H) (gen : SignedGenerates G S)
    (fit : index G Whole H ≤ b) (ep : Onto G H T π) (dia : diam T ≤ D)
    (E : Fin m → Prop) : Quick G S (Reads H π E) (liftCost b D) := by
  intro x
  obtain ⟨y,⟨w,len,rfl⟩,mem⟩ := lift group gen fit ep dia x
  refine ⟨w,len,fun g => ?_⟩
  have h := stable group ep.mul E mem (G.mul (evalWord G S w) g)
  rw [G.mul_assoc,← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul] at h
  exact h

end

section
variable [DecidablePred H] {E : Fin m → Prop} [DecidablePred E]

/-! ## Uniform local hit probability from the index and the power fibres -/

theorem read_count (group : FiniteSubgroup G H) (ep : Onto G H T π) (E : Fin m → Prop)
    [DecidablePred E] : coreCard (Reads H π E) = coreCard (fiber H π T.one)*coreCard E := by
  apply fiber_constant π (fun _ hx => hx.2)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := ep.surj t
  apply card_reindex (mulLeftBij G a)
  intro x
  change ((H (G.mul a x) ∧ E (π (G.mul a x))) ∧ π (G.mul a x) = π a) ↔ _
  constructor
  · rintro ⟨⟨mem,_⟩,e⟩
    have hx := (mul_mem group ha x).mp mem
    refine ⟨hx,cancel_left T (x:=π a) ?_⟩
    rw [← ep.mul a x ha hx,e,T.mul_one]
  rintro ⟨hx,e⟩
  have eq : π (G.mul a x) = π a := by rw [ep.mul _ _ ha hx,e,T.mul_one]
  exact ⟨⟨group.2.1 _ _ ha hx,eq.symm ▸ ht⟩,eq⟩

theorem read_size (group : FiniteSubgroup G H) (fit : index G Whole H ≤ b)
    (ep : Onto G H T π) (hit : m ≤ R*coreCard E) :
    n ≤ b*R*coreCard (Reads H π E) := by
  have hom : Hom G H T π := ep.mul
  have eq := hom.order group
  rw [card_full (P:=SimpleQuotients.Image π H) (fun t => ep.surj t)] at eq
  apply Nat.le_trans (Nat.le_of_eq (Section.full_index group))
  rw [eq,read_count group ep,Nat.mul_assoc b,Nat.mul_left_comm R,
    Nat.mul_comm b]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hit) fit

theorem likelihood (group : FiniteSubgroup G H) (gen : SignedGenerates G S)
    (fit : index G Whole H ≤ b) (ep : Onto G H T π) (dia : diam T ≤ D)
    (hit : m ≤ R*coreCard E) (order : n ≤ 2^B) (pb : 0 < b) (pr : 0 < R) :
    let xs := Enlarge.samples 2 B (liftCost b D) (b*R)
    wsum Prod.snd xs ≤ 2*(b*R)*
      wsum (fun x => if Reads H π E (evalPositive G S (endWord x)) then x.2 else 0) xs :=
  frequency G S _ (quick group gen fit ep dia E) order
    (Nat.lt_of_lt_of_le pb (Nat.le_add_left _ _)) (Nat.mul_pos pb pr)
    (read_size group fit ep hit)

end

section

/-! ## A right coset table with a distinguished identity representative -/

set_option genInjectivity false in
structure RepsAt (G : FinGroup n) (H : Fin n → Prop) (b : Nat) where
  key : Fin n → Fin b
  cos : CosetWords.RightCosets G H key
  rep : Fin b → Fin n
  id : rep (key G.one) = G.one
  valid : ∀ x, key (rep (key x)) = key x

theorem repsAt [DecidablePred H] (group : FiniteSubgroup G H) (fit : index G Whole H ≤ b) :
    Nonempty (RepsAt G H b) := by
  obtain ⟨f,cos,_⟩ := numbered_cosets group
  let key := fun x => (f x).castLE fit
  have law : CosetWords.RightCosets G H key := by
    intro x y
    exact ⟨fun h => (cos _ _).mp (Fin.ext (congrArg (fun i : Fin b => i.val) h)),fun h =>
      congrArg (fun i => Fin.castLE fit i) ((cos x y).mpr h)⟩
  have pick (i) : ∃ y, (i = key G.one → y = G.one) ∧ (∀ x, i = key x → key y = i) := by
    by_cases h : i = key G.one
    · exact ⟨G.one,fun _ => rfl,fun _ _ => h.symm⟩
    rcases casesOf (fun x => key x = i) with ⟨x,e⟩|no
    · exact ⟨x,fun e => (h e).elim,fun _ _ => e⟩
    exact ⟨G.one,fun _ => rfl,fun x e => (no x e.symm).elim⟩
  obtain ⟨rep,r⟩ := CosetWords.finite_selection _ pick
  exact ⟨⟨key,law,rep,(r _).1 rfl,fun x => (r _).2 _ rfl⟩⟩

namespace RepsAt
variable (r : RepsAt G H b)

def part (x : Fin n) := G.mul x (G.inv (r.rep (r.key x)))

theorem inside (x) : H (r.part x) := (r.cos _ _).mp (r.valid x).symm

theorem id_key (x) : r.key x = r.key G.one ↔ H x := by
  have h := r.cos x G.one
  rw [inv_one,G.mul_one] at h
  exact h

theorem exact (hx : H x) : r.part x = x := by
  rw [part,(r.id_key x).mpr hx,r.id,inv_one,G.mul_one]

theorem step (x y) :
    r.part (G.mul x y) = G.mul (r.part x) (r.part (G.mul (r.rep (r.key x)) y)) := by
  have eq := r.cos.right (r.valid x) y
  unfold part
  rw [eq,G.mul_assoc x (G.inv _),← G.mul_assoc (G.inv _),← G.mul_assoc (G.inv _),G.inv_mul,
    G.one_mul,← G.mul_assoc]
end RepsAt

end

section

/-! ## A binary transition table tracks the subgroup reading exactly -/

set_option genInjectivity false in
structure Table (b m : Nat) where
  start : Fin b
  step : Fin b → Fin 2 → Fin b × Fin m

namespace Table

def run (p : Table b m) (T : FinGroup m) :
    Fin b × Fin m → PositiveWord 2 → Fin b × Fin m
  | u, [] => u
  | u, i::w => run p T ((p.step u.1 i).1,T.mul u.2 (p.step u.1 i).2) w

def result (p : Table b m) (T : FinGroup m) (w : PositiveWord 2) :=
  p.run T (p.start,T.one) w

def accepts (p : Table b m) (T : FinGroup m) (k : Nat) (z : Fin m) (w : PositiveWord 2) :=
  (p.result T w).1 = p.start ∧ gp T (p.result T w).2 k = z

instance decMatch (p : Table b m) (T : FinGroup m) (k : Nat) (z : Fin m) :
    DecidablePred (p.accepts T k z) := fun w =>
  inferInstanceAs (Decidable ((p.result T w).1 = p.start ∧ gp T (p.result T w).2 k = z))

def Same (p q : Table b m) := p.start = q.start ∧ ∀ i j, p.step i j = q.step i j

theorem Same.run_eq {p q : Table b m} (same : Same p q) (T : FinGroup m)
    (x : Fin b × Fin m) (w : PositiveWord 2) : p.run T x w = q.run T x w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [run,run,same.2,ih]

theorem Same.test {p q : Table b m} (same : Same p q) (T : FinGroup m) (k z w) :
    p.accepts T k z w ↔ q.accepts T k z w := by
  unfold accepts result
  rw [same.run_eq,same.1]

end Table

namespace RepsAt
variable (r : RepsAt G H b)

def table (S : Fin 2 → Fin n) (π : Fin n → Fin m) : Table b m :=
  ⟨r.key G.one,fun i j =>
    let v := G.mul (r.rep i) (S j)
    (r.key v,π (r.part v))⟩

theorem run (hom : Hom G H T π) (S : Fin 2 → Fin n) (x) (w : PositiveWord 2) :
    (r.table S π).run T (r.key x,π (r.part x)) w =
      (r.key (G.mul x (evalPositive G S w)),π (r.part (G.mul x (evalPositive G S w)))) := by
  induction w generalizing x with
  | nil => rw [evalPositive,G.mul_one]; rfl
  | cons i w ih =>
    rw [Table.run,evalPositive,← G.mul_assoc,← ih]
    dsimp only [table]
    rw [r.cos.right (r.valid x),← hom _ _ (r.inside _) (r.inside _),← r.step]

theorem test (group : FiniteSubgroup G H) (hom : Hom G H T π)
    (S : Fin 2 → Fin n) (k z w) :
    (r.table S π).accepts T k z w ↔ Reads H π (AltSample.Hit T k z) (evalPositive G S w) := by
  have eq := r.run hom S G.one w
  rw [r.exact group.1,hom.one group,G.one_mul] at eq
  unfold Table.accepts Table.result
  change ((r.table S π).run T (r.key G.one,T.one) w).1 = r.key G.one ∧
    gp T ((r.table S π).run T (r.key G.one,T.one) w).2 k = z ↔ _
  rw [eq]
  dsimp only
  constructor
  · rintro ⟨hk,hit⟩
    have hx := (r.id_key _).mp hk
    rw [r.exact hx] at hit
    exact ⟨hx,hit⟩
  rintro ⟨hx,hit⟩
  exact ⟨(r.id_key _).mpr hx,by rw [r.exact hx]; exact hit⟩
end RepsAt

end

section
open SWP.Extract (pack)

/-! ## Count transition tables without enumerating subgroups or quotient maps -/

theorem vectors (m b : Nat) :
    ∃ N, N ≤ m^b ∧ ∃ f : Fin N → Fin b → Fin m,
      ∀ y : Fin b → Fin m, ∃ i, ∀ j, f i j = y j := by
  obtain ⟨n,f,inj,onto⟩ := Gain.vectors m b
  exact ⟨n,SimultaneousLinear.count (fun i => SimultaneousLinear.code _ _ (f i))
    (fun i j h => inj _ _ (SimultaneousLinear.read h)),f,onto⟩

def tables (b m : Nat) := (b*m)^(b*2)*(b*m)

theorem enumerate (b m : Nat) :
    ∃ N, N ≤ tables b m ∧ ∃ f : Fin N → Table b m, ∃ y : Fin N → Fin m,
      ∀ p z, ∃ i, (f i).Same p ∧ y i = z := by
  obtain ⟨n,len,v,all⟩ := vectors (b*m) (b*2)
  obtain ⟨U⟩ := Gain.pairs b 2
  obtain ⟨V⟩ := Gain.pairs b m
  obtain ⟨W⟩ := Gain.pairs n (b*m)
  let f := fun i => Table.mk (V.left (W.right i)) (fun j k =>
    let a := v (W.left i) (pack j k)
    (V.left a,V.right a))
  refine ⟨_,Nat.mul_le_mul_right _ len,f,fun i => V.right (W.right i),?_⟩
  intro p z
  obtain ⟨a,e⟩ := all (fun j =>
    let r := p.step (U.left j) (U.right j)
    pack r.1 r.2)
  refine ⟨pack a (pack p.start z),⟨?_,?_⟩,?_⟩
  · dsimp only [f]
    rw [W.snd,V.fst]
  · intro i j
    dsimp only [f]
    rw [W.fst,e,U.fst,U.snd,V.fst,V.snd]
  dsimp only
  rw [W.snd,V.snd]

def bits (b B : Nat) := (b+B)*(b*2+1)+1

theorem count (b : Nat) (order : m ≤ 2^B) : tables b m < 2^(bits b B) := by
  have h : b*m ≤ 2^(b+B) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) order
  rw [tables,← Nat.pow_succ,bits,Nat.pow_succ 2,Nat.mul_two (2^_),Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h _)
    (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.pow_pos (by decide))))

end

end SWP.LocalActions
