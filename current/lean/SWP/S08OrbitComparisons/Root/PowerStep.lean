import SWP.S08OrbitComparisons.Root.SmallPins

/-! # Detecting the selected prime powers in the residual tag -/

namespace SWP.RootCycle
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit Prior)
open SWP.ExtraCalls (Keys)
open SWP.RootBatch (Naming)
open SWP.AltInvert (Dictionary)
variable {n m l r K q c s t e v k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {J : Keys O q} {x : Fin r} {A : Fin q → Prop} {S : Fin l → Fin n}
  {I : Dictionary l l}
open SWP.OneSplit (branch live)
open SWP.Affine (gp)
open SWP.OrderAttr (reset)
open SWP.RootWords (Cost)
open SWP.WordMerge (copies)
variable {L H d : Nat} {tag : Fin q → Nat} {cut : Periods.Test}

section
open SWP.Extract (pack)
open SWP.Stored (read letters partner hi lo)
variable {p U : Nat} {F : Fin r → Nat} {gen : EdgeRead.Generated G S}
  {pt : ∀ x, RecordRead.Point (O x) K} {code : Gain.Pair l 2}

theorem attained {α : Type} {xs : List α} {P : α → Nat → Prop}
    (prime : Periods.Prime p) (tag : Earlier.Lcm (Earlier.Values xs P) U)
    (hit : p^(e+1) ∣ U) : ∃ i u, P i u ∧ p^(e+1) ∣ u := by
  apply Classical.byContradiction
  intro no
  have dv : p ∣ U := dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hit
  obtain ⟨m,eq⟩ := dv
  rw [eq] at hit
  have least : U ∣ m := by
    apply tag.least
    rintro u ⟨i,h,ord⟩
    have mul := tag.multiple _ ⟨i,h,ord⟩
    rw [eq] at mul
    exact ExtraCalls.remove prime hit mul (fun d => no ⟨i,u,ord,d⟩)
  have pos := tag.pos
  rw [eq] at pos
  have pm := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) pos
  have lt := Nat.mul_lt_mul_of_pos_right prime.1 pm
  rw [Nat.one_mul,← eq] at lt
  exact (Nat.not_le_of_gt lt) (Nat.le_of_dvd pm least)

def errorWord (i : Fin l) := [pack i lo,pack i hi]

theorem errorValue (o : Orbit G steps) (S : Fin l → Fin n) (I : Dictionary l l)
    (code : Gain.Pair l 2) (pt : RecordRead.Point o K)
    (gen : EdgeRead.Generated G S) (i) :
    o.θ (evalPositive G (letters G S code I) (errorWord i)) =
      (pt.model gen).word (Loops.err I i) := by
  have eq : evalPositive G (letters G S code I) (errorWord i) =
      evalPositive G S (Loops.err I i) := by
    rw [errorWord,evalPositive,Stored.old,evalPositive,evalPositive,G.mul_one]
    change G.mul (S i) (evalPositive G S (read code I (pack i hi))) = _
    rw [Stored.read_hi]
    rfl
  rw [eq,AltLoops.evaluate o.node.point]
  rfl

theorem residualHit (code : Gain.Pair l 2) (final : LastTree.Final gen pt I F)
    (prime : Periods.Prime p) (hit : p^(e+1) ∣ F x) :
    ∃ i, Hits (O x) (evalPositive G (letters G S code I) (errorWord i)) p e := by
  obtain ⟨i,u,ord,dv⟩ := attained prime (final x) hit
  obtain ⟨k,pos,ret,min,eq⟩ := ord
  refine ⟨i,?_⟩
  rw [Hits,errorValue _ _ _ _ (pt x) gen]
  exact ⟨k,pos,ret,min,dvd_trans dv ⟨_,eq.trans (Nat.mul_comm _ _)⟩⟩

theorem residualMiss (code : Gain.Pair l 2) (final : LastTree.Final gen pt I F)
    (prime : Periods.Prime p) (odd : p ≠ 2) (miss : ¬p^(e+1) ∣ F x) (i) :
    Misses (O x) (evalPositive G (letters G S code I) (errorWord i)) p e := by
  rw [Misses,errorValue _ _ _ _ (pt x) gen]
  refine ⟨reset K (F x),Nat.mul_pos (Nat.pow_pos (by decide)) (final x).pos,
    (RecordRead.residual (final x) _).mpr (dvd_refl _) i,?_⟩
  intro h
  exact miss (prime.power_cancel (prime.not_power (Periods.isPrime_iff.mp (by decide)) odd _) h)

theorem selected (ok : cut.Legal H) : cut.selected.length ≤ H := by
  have bounds (i) := Periods.prime_mem.mp (ok.2 _ (List.get_mem cut.selected i)).1
  let f : Fin cut.selected.length → Fin H :=
    fun i => ⟨cut.selected.get i - 1,by
      have := (bounds i).1.pos
      have := (bounds i).2.2
      omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg Fin.val eq
    change cut.selected.get i - 1 = cut.selected.get j - 1 at h
    apply (List.Nodup.get_inj_iff ok.1).mp
    have := (bounds i).1.pos
    have := (bounds j).1.pos
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-! ## The third search uses two-letter errors in the paired alphabet -/

def lateDegree (h : Nat) := 10+h

theorem third {h} (big : 2 ≤ K) (letters_le : l ≤ K^h)
    (code : Gain.Pair l 2) (final : LastTree.Final gen pt I F)
    (ok : cut.Legal (K^10)) (seen : ∀ x, live J A x → tag (J.key x) = F x) (pos : 0 < L) :
    Seeds K (lateDegree h) false (letters G S code I) (partner code) J A tag cut L := by
  obtain ⟨c⟩ := Gain.pairs cut.selected.length l
  let t := fun i => cut.selected.get (c.left i)
  let f := fun i => Seed.mk (errorWord (c.right i)) (t i) (cut.exp (t i))
  have fit : cut.selected.length*l ≤ K^lateDegree h := by
    rw [lateDegree,Nat.pow_add]
    exact Nat.mul_le_mul (selected ok) letters_le
  have enough : 2 ≤ K^lateDegree h*L := Nat.le_trans big
    (Nat.le_trans (Nat.le_self_pow (by unfold lateDegree; omega) _)
      (Nat.le_mul_of_pos_right _ pos))
  refine ⟨_,fit,f,fun i => ?_,?_⟩
  · have mem : t i ∈ cut.selected := List.get_mem _ _
    obtain ⟨prime,odd,_⟩ := Periods.prime_mem.mp (ok.2 _ mem).1
    refine ⟨(Stored.unit _ _).mono enough,prime,fun e => Bool.noConfusion e,?_⟩
    intro x hx
    apply residualMiss code final prime odd
    intro hit
    have eq := (cut.hit (F x)).mpr ⟨t i,mem,hit⟩
    rw [← seen x hx.1,hx.2] at eq
    exact Bool.noConfusion eq
  intro x hx
  have eq := hx.2
  rw [seen x hx.1] at eq
  obtain ⟨p,mem,hit⟩ := (cut.hit _).mp eq
  obtain ⟨i,hp⟩ := residualHit code final (Periods.prime_mem.mp (ok.2 p mem).1).1 (e:=cut.exp p) (x:=x) hit
  obtain ⟨j,eq⟩ := List.get_of_mem mem
  refine ⟨pack j i,?_⟩
  simp only [f,t,c.fst,c.snd,eq]
  exact hp

/-! ## A single return time for every point of a selected cycle -/

def Return (K : Nat) (early : Bool) (S : Fin l → Fin n) (I : Dictionary l l)
    (O : Fin r → Orbit G steps) (own : Fin r → Prop) :=
  ∀ W : PositiveWord l, ∃ Z, Cost I Z (2*W.length) ∧ ∀ x, own x →
    ∀ p, (early = true → p = 2) →
      p = 2 ∨ ∃ u, 0 < u ∧ u ≤ K^10 ∧
        gp (O x).P ((O x).image S (TwoEnds.around W Z W)) u = (O x).P.one

theorem direct (own : Fin r → Prop) :
    Return K true S (RootWords.forgetful l) O own :=
  fun _ => ⟨[],RootWords.free (Nat.zero_le _),fun _ _ _ h => .inl (h rfl)⟩

theorem fixed (o : Orbit G steps) (good : o.good S I) (W : PositiveWord l) :
    o.ψ (evalPositive G S (TwoEnds.around W (copies (RootWords.star I W) 2) W)) = o.A.one := by
  rw [TwoEnds.around,word_eval_append,word_eval_append,Inverse.copies_eval,o.node.action.map_mul,
    o.node.action.map_mul,powers o.node.action,RootWords.star_eval good,Affine.gp,Affine.gp_one,
    o.A.mul_assoc (o.A.inv _),o.A.inv_mul,o.A.mul_one,o.A.mul_inv]

theorem priorReturn (sch : Projective.Schreier) (cat : Earlier.Catalogue O)
    (pt : RecordRead.Point (O x) K) {g} (prior : ∀ y, Prior O y x → (O y).ψ g = (O y).A.one) :
    ∃ u, 0 < u ∧ u ≤ K^10 ∧ gp (O x).P ((O x).θ g) u = (O x).P.one := by
  let S₀ : Fin 1 → Fin n := fun _ => g
  let I₀ : Dictionary 1 1 := fun _ => []
  have ok (y) (hy : Prior O y x) : (O y).good S₀ I₀ := by
    intro j
    change (O y).A.mul ((O y).ψ g) (O y).A.one = _
    rw [(O y).A.mul_one,prior y hy]
  have h := Earlier.radical sch cat ok 0
  change OrbitTests.Radical (O x).P ((O x).θ (G.mul g G.one)) at h
  rw [G.mul_one] at h
  obtain ⟨u,c⟩ := ThirdBound.common (O x).P
  exact ⟨u,c.pos,Nat.le_trans (c.degree External.generalized_palfy_wolf pt.small)
    (ThirdBound.power_bound pt.small.few),c.kill h⟩

theorem pairedReturn (sch : Projective.Schreier) (cat : Earlier.Catalogue O)
    (pt : ∀ x, RecordRead.Point (O x) K) (code : Gain.Pair l 2)
    (own : Fin r → Prop) (saved : ∀ x, own x → ∀ y, Prior O y x → (O y).good S I) :
    Return K false (letters G S code I) (partner code) O own := by
  intro W
  have cap := (Stored.unit code W).star
  refine ⟨copies (RootWords.star (partner code) W) 2,
    ((Stored.unit code _).mono cap).repeat (Nat.le_refl _),fun x hx p _ => .inr ?_⟩
  apply priorReturn sch cat (pt x)
  exact fun y h => fixed _ (Stored.paired code (saved x hx y h)) _

end

section
open SWP.EdgeRead (target target_perm)
open SWP.Abelian (cycleLen cycleLen_pos cycleLen_le cycleLen_fix)
open SWP.Affine (gp_mul)
variable {o : Orbit G steps} {p : Nat} {g : Fin n} {early : Bool}

/-! ## Passing to a prime cycle and retaining the destinations on the opposite side -/

theorem Misses.step (miss : Misses o g p e) (pr : Periods.Prime p) (multiple : p^e ∣ s) :
    Misses o (gp G g s) p 0 := by
  obtain ⟨l,hl,ret,nd⟩ := miss
  obtain ⟨w,eq,coprime⟩ := Valuation.vp_exact pr.1 hl
  have le : Valuation.vp p l ≤ e := by
    apply Nat.le_of_not_gt
    intro h
    exact nd (dvd_trans (pow_dvd_pow p h) ⟨w,eq⟩)
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow p le) multiple
  have pos : 0 < w := Row.right_positive (eq ▸ hl)
  refine ⟨w,pos,?_,by rw [Nat.pow_one]; exact coprime⟩
  rw [powers o.node.point,← gp_mul,show s*w = l*v by rw [hv,Nat.mul_right_comm,← eq],
    gp_mul,ret,Mixed.gp_unit]

theorem Misses.destinations (miss : Misses o g p 0) (pr : Periods.Prime p) (u : Naming o T d) :
    TailRead.Destinations u.act g p := by
  obtain ⟨l,_,ret,nd⟩ := miss
  rw [Nat.pow_one] at nd
  have fix := (Row.quotient u.node g _).mp ret
  apply TailRead.destinations pr.pos
  intro i
  have perm := target_perm u.act g
  refine ⟨_,cycleLen_pos perm i,cycleLen_le perm i,?_,?_⟩
  · intro v hp hv
    exact (pr.2 v hp).resolve_right (fun h => nd (dvd_trans (h ▸ hv) (Row.divides fix i)))
  rw [← Row.walk_eq]
  exact cycleLen_fix perm _

theorem Hits.choose (hit : Hits o g p e) (pr : Periods.Prime p) (u : Naming o T d) :
    p ≤ d ∧ ∃ s, 0 < s ∧ s ≤ d ∧ p^e ∣ s ∧ ∃ i, Trials.Period u.act (gp G g s) i p := by
  obtain ⟨l,pos,ret,min,dv⟩ := hit
  obtain ⟨i,h⟩ := Row.detect pr (Row.of_order u.node g pos ret min) dv
  have perm := target_perm u.act g
  have divides : p ∣ cycleLen (target u.act g) i :=
    dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) h
  obtain ⟨s,positive,fit,mul,cycle⟩ := Row.hit pr h
  exact ⟨Nat.le_trans (Nat.le_of_dvd (cycleLen_pos perm i) divides) (cycleLen_le perm i),
    s,positive,fit,mul,i,cycle⟩

/-! ## A polynomial menu of prime cycles for any mixed split -/

structure Candidate (l : Nat) where
  word : PositiveWord l
  p : Nat

structure Valid (f : Candidate l) (K : Nat) (early : Bool) (S : Fin l → Fin n)
    (I : Dictionary l l) (O : Fin r → Orbit G steps) (other : Fin r → Prop) (L : Nat) : Prop where
  short : Cost I f.word L
  prime : Periods.Prime f.p
  fit : f.p ≤ K^2
  two : early = true → f.p = 2
  miss : ∀ x, other x → Misses (O x) (evalPositive G S f.word) f.p 0

def Menu (K h : Nat) (early : Bool) (S : Fin l → Fin n) (I : Dictionary l l)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Periods.Test) (L : Nat) :=
  ∃ b, b ≤ K^h ∧ ∃ f : Fin b → Candidate l,
    (∀ i, Valid (f i) K early S I O (branch J A tag cut false) (K^h*L)) ∧
    ∀ x, branch J A tag cut true x →
      ∀ {m d} {T : FinGroup m} (u : Naming (O x) T d), d ≤ K^2 →
        ∃ j i, Trials.Period u.act (evalPositive G S (f j).word) i (f j).p

theorem Seeds.menu (seeds : Seeds K d early S I J A tag cut L) :
    Menu K (d+2) early S I J A tag cut L := by
  classical
  obtain ⟨h,width,f,ok,hit⟩ := seeds
  let good (x : Fin h × Fin (K^2)) :=
    (f x.1).prime ≤ K^2 ∧ (f x.1).prime^(f x.1).index ∣ x.2.val+1
  let X := {x // good x}
  let code : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let word (x : X) : Candidate l :=
    ⟨copies (f x.val.1).word (x.val.2.val+1),(f x.val.1).prime⟩
  refine ⟨_,?_,fun j => word (code.symm j),?_,?_⟩
  · have bound := Fintype.card_le_of_injective (Subtype.val : X → Fin h × Fin (K^2))
      Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bound
    rw [Nat.pow_add]
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ width)
  · intro j
    let y := code.symm j
    change Valid (word y) _ _ _ _ _ _ _
    obtain ⟨cost,pr,two,miss⟩ := ok y.val.1
    refine ⟨?_,pr,y.property.1,two,?_⟩
    · rw [Nat.pow_add,Nat.mul_comm (K^d),Nat.mul_assoc]
      exact cost.repeat y.val.2.isLt
    intro x hx
    simp only [word,Inverse.copies_eval]
    exact (miss x hx).step pr y.property.2
  intro x hx m a T u small
  obtain ⟨j,yes⟩ := hit x hx
  obtain ⟨pfit,s,hs,fit,dv,i,cycle⟩ := yes.choose (ok j).2.1 u
  let y : X := ⟨(j,⟨s-1,by omega⟩),Nat.le_trans pfit small,by
    change (f j).prime^(f j).index ∣ s-1+1
    rwa [Nat.sub_add_cancel hs]⟩
  refine ⟨code y,i,?_⟩
  simp only [Equiv.symm_apply_apply,word,y,Inverse.copies_eval,Nat.sub_add_cancel hs]
  exact cycle

theorem Return.bound (ret : Return K early S I O (branch J A tag cut true)) (W : PositiveWord l) :
    ∃ Z, Cost I Z (2*W.length) ∧ ∀ x, branch J A tag cut true x →
      ∀ {m d} {T : FinGroup m} (u : Naming (O x) T d) (p : Nat), (early = true → p = 2) →
      Row.ReturnBound u.act (evalPositive G S (TwoEnds.around W Z W)) K p := by
  obtain ⟨Z,cost,h⟩ := ret W
  refine ⟨Z,cost,?_⟩
  intro x hx m d T u p two
  rcases h x hx p two with a|⟨k,hk,le,e⟩
  · exact .inl a
  exact .inr ⟨k,hk,le,(Row.quotient u.node _ _).mp e⟩

end

end SWP.RootCycle
