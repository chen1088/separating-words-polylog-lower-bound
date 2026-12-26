import SWP.S06FactorActions.Models.AltSample
import SWP.S05SimpleGroups.Inverse

/-! # A good batch has at least half the total weight -/

namespace SWP.AltInvert
open SWP.PositiveWalk SWP.Sampling SWP.Pure
open SWP.Probability.StopLaw (Atom)
open SWP.Support (Action)
open SWP.Affine (gp)
variable {n m d b h l a k r j Q D B N u v e : Nat} {G : FinGroup n} {F : FinGroup m}
  {A : Action G d} {S : Fin a → Fin n} {Y : Fin l → Fin n}
set_option exponentiation.threshold 1000

section
variable {X : Type} {rs : List (X → Bool)} {xs : List X} {wt : X → Nat}

def complete (rs : List (X → Bool)) (us : List X) := notBool (anyFailReq rs us)

theorem hits {us : List X} (h : complete rs us = true) : Covers rs us := by
  apply exists_true_of_anyFailReq_false
  unfold complete at h
  cases e : anyFailReq rs us with
  | false => rfl
  | true => rw [e] at h; cases h

theorem half (big : 2 ≤ D) (few : 2*rs.length < 2^k)
    (req : ∀ f ∈ rs, wsum wt xs ≤ D*masked wt f xs) :
    wsum (tupleWeight wt) (seqs xs (D*k)) ≤
      2*masked (tupleWeight wt) (complete rs) (seqs xs (D*k)) := by
  let n := D*k
  let W := wsum wt xs
  let us := seqs xs n
  let score := tupleWeight wt
  let bad := fun u => anyFailReq rs u
  have union := Nat.mul_le_mul_left (D^n) (masked_union_le score rs us)
  rw [← wsum_mul_const_left] at union
  have each : wsum (fun r => D^n*masked score (fun u => allFail r u) us) rs ≤
      wsum (fun _ => (D-1)^n*W^n) rs := by
    apply wsum_le
    intro f hf
    unfold us score W
    rw [productFailureWeight,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (failure_mul_le_pred _ _ _ _ (Nat.lt_of_lt_of_le (by decide) big)
      (failureWeight_partition wt xs f) (req _ hf)) _
  have bound := Nat.mul_le_mul_left 2 (Nat.le_trans union each)
  rw [wsum_const,Nat.mul_comm _ rs.length,← Nat.mul_assoc,← Nat.mul_assoc,
    ← Nat.mul_assoc,Nat.mul_comm 2 (D^n),Nat.mul_assoc (D^n) 2] at bound
  have final : 2*masked score bad us ≤ wsum score us := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big) : 0 < D^n)
    unfold score us
    rw [wsum_tupleWeight_seqs]
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.le_of_lt (threshold_pow_lt _ _ _ big few)))
  have parts : masked score bad us + masked score (complete rs) us = wsum score us :=
    failureWeight_partition score us bad
  rw [Nat.two_mul,← parts] at final
  have le : masked score bad us ≤ masked score (complete rs) us := by
    rw [Nat.add_comm (masked score bad us) (masked score (complete rs) us)] at final
    exact Nat.le_of_add_le_add_right final
  rw [Nat.two_mul]
  exact Nat.le_trans (Nat.le_of_eq parts.symm) (Nat.add_le_add_right le _)

end

/-! ## Simultaneous sampling of every triple at a fixed assignment -/

def radius (Q : Nat) := 60*Q^4
def tests (Q : Nat) := 2*(Q*Q*Q+1)
def batch (Q : Nat) := 2*radius Q*tests Q
def atoms (a Q D : Nat) := Enlarge.samples a (Q*Q) D (radius Q)
def trials (a Q D : Nat) := seqs (atoms a Q D) (batch Q)
def weight (a) := tupleWeight (Prod.snd : Atom a → Nat)

def Request (G : FinGroup n) (S : Fin a → Fin n) (Q D d : Nat) (z : Fin n) (w : PositiveWord a) :=
  10 ≤ d → SignedDiameterLe G S D →
    ∃ i : Fin (Q+1), gp G (evalPositive G S w) (PowerHit.exponent i) = z

theorem request (S : Fin a → Fin n) (alt : Alternating A) (le : d ≤ Q)
    (list : Cycles.Listing A Y) (z : Fin l) :
    Enlarge.Request (Q*Q) D (radius Q) (Request G S Q D d (Y z)) := by
  let _ := Gate.decision G S D
  by_cases big : 10 ≤ d
  · by_cases dia : SignedDiameterLe G S D
    · obtain ⟨i,_,_,ok⟩ := AltSample.sampling big alt list
      have count := (ok z).2
      have bound := Nat.le_trans count
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 4)))
      let j : Fin (Q+1) := Fin.castLE (Nat.succ_le_succ le) i
      exact Or.inr ⟨n,G,S,AltSample.Hit G (PowerHit.exponent i) (Y z),inferInstance,
        Gate.alternating_size alt le,dia,bound,fun _ h _ _ => ⟨j,h⟩⟩
    exact Or.inl (fun _ _ h => (dia h).elim)
  exact Or.inl (fun _ h => (big h).elim)

def Success (A : Action G d) (S : Fin a → Fin n) (Q D : Nat) (us : List (Atom a)) :=
  10 ≤ d → SignedDiameterLe G S D → ∀ c : Cycles.Three d,
    ∃ x ∈ us, ∃ i : Fin (Q+1), ∀ j,
      A.act (gp G (evalPositive G S x.1) (PowerHit.exponent i)) j = c.act j

theorem radius_pos (pq : 0 < Q) : 0 < radius Q :=
  Nat.mul_pos (by decide) (Nat.pow_pos pq)

theorem chance (S : Fin a → Fin n) (alt : Alternating A) (le : d ≤ Q)
    (pq : 0 < Q) (pd : 0 < D) :
    ∃ f : List (Atom a) → Bool, (∀ us, f us = true → Success A S Q D us) ∧
      wsum (weight a) (trials a Q D) ≤ 2*masked (weight a) f (trials a Q D) := by
  obtain ⟨l,Y,list⟩ := Cycles.list_exists alt
  let xs := atoms a Q D
  obtain ⟨f,hf⟩ := CosetWords.finite_selection (fun i (p : Atom a → Bool) =>
    (∀ x, p x = true → Request G S Q D d (Y i) x.1) ∧
       wsum Prod.snd xs ≤ 2*radius Q * masked Prod.snd p xs)
    (fun i => (request S alt le list i).test pd (radius_pos pq))
  let rs := (Catalog.points l).map f
  have fit : 2*rs.length < 2^tests Q := by
    rw [List.length_map,catalog_points_length]
    have h := Nat.le_trans (list.count alt)
      (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul le le) le))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h) Nat.lt_two_pow_self
  refine ⟨complete rs,?_,half (Nat.le_mul_of_pos_right 2 (radius_pos pq)) fit ?_⟩
  · intro us h big dia c
    obtain ⟨j,e⟩ := list.includeThree c
    obtain ⟨x,hx,ok⟩ := hits h _ (Sweep.mem_map_of (Catalog.point j) f)
    obtain ⟨i,eq⟩ := (hf j).1 x ok big dia
    exact ⟨x,hx,i,fun u => by rw [eq,e]⟩
  intro f' mem
  obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases mem
  exact (hf i).2

/-! ## A short list of batches for all numbered alternating models -/

def bits (a Q : Nat) := Q+(Q*Q)*a
def total (a Q : Nat) := 2*(bits a Q+1)
def cap (a Q D : Nat) := Enlarge.horizon a (Q*Q) D (radius Q)
def Short (Q D : Nat) (us : List (Atom a)) :=
  us.length = batch Q ∧ ∀ x ∈ us, x.1.length ≤ cap a Q D

theorem select (P : Fin N → List (Atom a) → Prop)
    (fit : N ≤ 2^bits a Q) (pq : 0 < Q) (pd : 0 < D)
    (test : ∀ z, ∃ f, (∀ us, f us = true → P z us) ∧
      wsum (weight a) (trials a Q D) ≤ 2*masked (weight a) f (trials a Q D)) :
    ∃ rows : List (List (Atom a)), rows.length = total a Q ∧
      (∀ us ∈ rows, Short Q D us) ∧ ∀ z, ∃ us ∈ rows, P z us := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ test
  let rs := (Catalog.points N).map f
  have few : rs.length < 2^(bits a Q+1) := by
    rw [List.length_map,catalog_points_length,Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_of_le_of_lt fit (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  have pos : 0 < wsum (weight a) (trials a Q D) := by
    rw [weight,trials,wsum_tupleWeight_seqs]
    exact Nat.pow_pos (Enlarge.positive a _ pd (radius_pos pq))
  have ok (p) (hp : p ∈ rs) :
      wsum (weight a) (trials a Q D) ≤ 2*masked (weight a) p (trials a Q D) := by
    obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases hp
    exact (h i).2
  obtain ⟨rows,len,sub,cov,_⟩ := weighted_cover _ _ rs _ _ (Nat.le_refl _) pos ok few
  refine ⟨rows,len,?_,?_⟩
  · intro us mem
    obtain ⟨size,each⟩ := seqs_mem_inv (sub _ mem)
    exact ⟨size,fun x hx => Nat.le_of_lt (ShortLaw.support (each x hx)).1⟩
  intro z
  obtain ⟨us,mem,good⟩ := cov _ (Sweep.mem_map_of (Catalog.point z) f)
  exact ⟨us,mem,(h z).1 _ good⟩

theorem covers (a : Nat) (pq : 5 ≤ Q) (pd : 0 < D)
    {ord : Fin Q → Nat} {M : ∀ i, FinGroup (ord i)}
    {U : ∀ i, Action (M i) (Gate.level i)} (alt : ∀ i, Alternating (U i)) :
    ∃ rows : List (List (Atom a)), rows.length = total a Q ∧
      (∀ us ∈ rows, Short Q D us) ∧ ∀ i (S : Fin a → Fin (ord i)),
      ∃ us ∈ rows, Success (U i) S Q D us := by
  have limit (i) := Gate.alternating_size (alt i) (Gate.level_range pq i).2
  obtain ⟨u,small,V,all⟩ := Enlarge.enumerate a (fun i => (M i).one) limit
  obtain ⟨L⟩ := Gain.pairs Q u
  let criteria := fun z => Success (U (L.left z)) (V (L.left z) (L.right z)) Q D
  have fit : Q*u ≤ 2^bits a Q := by
    rw [bits,Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) small
  have pos := Nat.lt_of_lt_of_le (show 0 < 5 by decide) pq
  obtain ⟨rows,len,short,ok⟩ := select criteria fit pos pd
    (fun _ => chance _ (alt _) (Gate.level_range pq _).2 pos pd)
  refine ⟨rows,len,short,?_⟩
  intro i S
  obtain ⟨j,e⟩ := all i S
  obtain ⟨us,mem,good⟩ := ok (Extract.pack i j)
  unfold criteria at good
  rw [L.fst,L.snd] at good
  refine ⟨us,mem,?_⟩
  intro big dia c
  obtain ⟨x,hx,z,eq⟩ := good big (by
    intro g
    obtain ⟨w,le,ok⟩ := dia g
    exact ⟨w,le,(Enlarge.same _ e w).trans ok⟩) c
  refine ⟨x,hx,z,?_⟩
  rw [← Enlarge.equivalent _ e]
  exact eq

section
variable {J : Action F d} {us : List (Atom a)}

/-! ## Uniform sampling on every numbering of every allowed alternating group -/

theorem transfer (alt : Alternating A) (other : Alternating J) (S : Fin a → Fin n) :
    ∃ U : Fin a → Fin m, ∀ us, Success J U Q D us → Success A S Q D us := by
  obtain ⟨π,hom,_,eq⟩ := Inverse.corresponding alt other
  let U := fun i => π (S i)
  have maps := CosetWords.map_eval G F π hom S U (fun _ => rfl)
  refine ⟨U,?_⟩
  intro us good big dia c
  have bound : SignedDiameterLe F U D := by
    intro g
    obtain ⟨x,hx⟩ := alt.full _ (other.even g)
    have e := other.faithful (π x) g (fun i => (eq _ _).trans (hx i))
    obtain ⟨v,len,hv⟩ := dia x
    exact ⟨v,len,(maps v).symm.trans ((congrArg π hv).trans e)⟩
  obtain ⟨x,mem,i,h⟩ := good big bound c
  have e := maps (positiveToSigned x.1)
  rw [evalPositive_asSigned,evalPositive_asSigned] at e
  refine ⟨x,mem,i,?_⟩
  intro j
  rw [← eq,Segment.gp_map hom,e,h]

def Works (Q D : Nat) (rows : List (List (Atom a))) :=
  ∀ n (G : FinGroup n) (S : Fin a → Fin n) d (A : Action G d),
    10 ≤ d → d ≤ Q → Alternating A → ∃ us ∈ rows, Success A S Q D us

theorem sampling (a : Nat) (big : 10 ≤ Q) (pd : 0 < D) :
    ∃ rows : List (List (Atom a)), rows.length = total a Q ∧
      (∀ us ∈ rows, Short Q D us) ∧ Works Q D rows := by
  have pq : 5 ≤ Q := Nat.le_trans (by decide) big
  obtain ⟨M,h⟩ := Extract.choose (X:=fun i : Fin Q => FinGroup (Label.order (Gate.level i)))
    (fun i F => ∃ B : Action F (Gate.level i), Alternating B)
    (fun i => Gain.alternating (Nat.le_trans (by decide) (Gate.level_range pq i).1))
  obtain ⟨U,alt⟩ := Extract.choose _ h
  obtain ⟨rows,len,short,yes⟩ := covers a pq pd alt
  refine ⟨rows,len,short,?_⟩
  intro n G S d A low le data
  obtain ⟨i,rfl⟩ := Gate.level_all (Nat.le_trans (by decide) low) le
  obtain ⟨T,ok⟩ := transfer (Q:=Q) (D:=D) data (alt i) S
  obtain ⟨us,h,m⟩ := yes i T
  exact ⟨us,h,ok _ m⟩

end

/-! ## Fixed width lists of powered samples -/

abbrev Dictionary (a b : Nat) := Fin b → PositiveWord a
def val (G : FinGroup n) (S : Fin a → Fin n) (L : Dictionary a b) (i : Fin b) :=
  evalPositive G S (L i)

def Small (L : Dictionary a b) (u : Nat) := ∀ i, (L i).length ≤ u

theorem index {X : Type} (xs : List X) (len : xs.length = b) :
    ∃ L : Fin b → X, (∀ i, L i ∈ xs) ∧ ∀ x ∈ xs, ∃ i, L i = x := by
  subst b
  induction xs with
  | nil =>
    refine ⟨fun i => i.elim0,fun i => i.elim0,?_⟩
    exact fun _ h => (List.not_mem_nil h).elim
  | cons x xs ih =>
    obtain ⟨L,sub,all⟩ := ih
    refine ⟨Coord.extend L x,?_,?_⟩
    · intro i
      rcases Coord.split (r:=xs.length) i with rfl|⟨j,rfl⟩
      · rw [Coord.extend_last]
        exact List.Mem.head _
      rw [Coord.extend_old]
      exact List.Mem.tail _ (sub j)
    intro y h
    cases h with
    | head => exact ⟨_,Coord.extend_last _ _⟩
    | tail _ h =>
      obtain ⟨j,e⟩ := all _ h
      exact ⟨j.castSucc,(Coord.extend_old _ _ _).trans e⟩

def width (Q : Nat) := batch Q*(Q+1)
def initial (a Q D : Nat) := (6*Q+1)*cap a Q D
def power (x : Atom a) (i : Fin (Q+1)) := WordMerge.copies x.1 (PowerHit.exponent i)

theorem list {us : List (Atom a)} (h : Short Q D us) :
    ∃ L : Dictionary a (width Q), Small L (initial a Q D) ∧
      ∀ n (G : FinGroup n) (S : Fin a → Fin n) d (A : Action G d),
      10 ≤ d → SignedDiameterLe G S D → Success A S Q D us → Error.Covers A (val G S L) := by
  have len : (Gate.grid (power (Q:=Q)) us).length = width Q := by
    rw [Gate.grid_length,h.1,width]
  obtain ⟨L,sub,all⟩ := index _ len
  refine ⟨L,?_,?_⟩
  · intro j
    obtain ⟨x,mem,i,eq⟩ := Gate.grid_mem.mp (sub j)
    rw [eq,power,WordMerge.copies_length]
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 6
      (Nat.le_of_lt_succ i.isLt))) (h.2 x mem)
  intro n G S d A big dia success c
  obtain ⟨x,mem,i,eq⟩ := success big dia c
  obtain ⟨j,e⟩ := all _ (Gate.grid_mem.mpr ⟨x,mem,i,rfl⟩)
  refine ⟨j,?_⟩
  rw [val,e,power,Inverse.copies_eval]
  exact eq

theorem room (pq : 0 < Q) : Q*Q*Q+1 ≤ width Q := by
  have p := Nat.mul_pos (by decide : 0 < 2) (radius_pos pq)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ p) (Nat.le_mul_of_pos_right _ (Nat.succ_pos Q)))

/-! ## Canonical triples for compressing a union of covering lists -/

def Patterns (d Q : Nat) (Z : Fin (width Q) → Fin d → Fin d) :=
  (∀ i, Support.Even (Z i)) ∧
  (10 ≤ d → ∀ c : Cycles.Three d, ∃ i, ∀ x, Z i x = c.act x)

theorem patterns (pq : 0 < Q) (le : d ≤ Q) : ∃ Z, Patterns d Q Z := by
  by_cases big : 10 ≤ d
  · obtain ⟨G,A,alt⟩ := Gain.alternating (Nat.le_trans (by decide : 2 ≤ 10) big)
    obtain ⟨l,Y,list⟩ := Cycles.list_exists alt
    obtain ⟨u,_⟩ := list.unit
    have fit := Nat.le_trans (list.count alt)
      (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul le le) le)) (room pq))
    refine ⟨fun i => A.act (Y (Enlarge.read u i)),fun _ => alt.even _,?_⟩
    intro _ c
    obtain ⟨j,e⟩ := list.includeThree c
    exact ⟨Fin.castLE fit j,fun x => by
      dsimp only
      rw [show Enlarge.read u (Fin.castLE fit j) = j from Enlarge.recovering u fit j,e]⟩
  exact ⟨fun _ x => x,fun _ => Support.even_id,fun h => (big h).elim⟩

theorem constants (pq : 0 < Q) :
    ∃ z : Fin (width Q) → Naming.Constants,
      (∀ i, Naming.Admissible Q (z i)) ∧ ∀ d, d ≤ Q → Patterns d Q (fun j => z j d) := by
  have each (j : Fin (Q+1)) := patterns pq (Nat.le_of_lt_succ j.isLt)
  obtain ⟨F,ok⟩ := Extract.choose (fun j : Fin (Q+1) => Patterns j.val Q) each
  let Z : ∀ d, Fin (width Q) → Fin d → Fin d := fun d =>
    if le : d ≤ Q then F ⟨d,Nat.lt_succ_of_le le⟩ else fun _ => id
  have good (d) (le : d ≤ Q) : Patterns d Q (Z d) := by
    unfold Z
    rw [dite_eq_left le]
    exact ok _
  exact ⟨fun i d => Z d i,fun i d _ le => (good d le).1 i,good⟩

theorem undo {N : FinBij d} (found : Error.Covers (Points.rename A N) S) :
    Error.Covers A S := by
  intro c
  obtain ⟨i,h⟩ := Naming.renamed found (Points.rev N) c
  refine ⟨i,?_⟩
  intro x
  have e := h x
  change N.invFun (N.toFun (A.act (S i) (N.invFun (N.toFun x)))) = _ at e
  rwa [N.right_inv,N.right_inv] at e

theorem names (big : 10 ≤ Q) (fit : b ≤ Q^r) :
    ∃ V : Fin (width Q) → SignedWord b, (∀ i, (V i).length ≤ Q^Naming.naturalExp r) ∧
      ∀ n (G : FinGroup n) (S : Fin b → Fin n) d (A : Action G d),
        10 ≤ d → d ≤ Q → Alternating A → Error.Covers A S →
          Error.Covers A (fun i => evalWord G S (V i)) := by
  obtain ⟨z,even,pat⟩ := constants (Nat.lt_of_lt_of_le (by decide) big)
  obtain ⟨C,reads,_,all⟩ := Naming.natural (Nat.le_trans (by decide) big) fit
  have each (j) := all b Readout.letter (fun _ => Nat.le_refl _) 1 0 (Inverse.yes b)
    (Nat.le_refl _) (Inverse.bounded b) (z j) (even j)
  obtain ⟨V,h⟩ := CosetWords.finite_selection _ each
  refine ⟨V,?_,?_⟩
  · intro i
    have len := (h i).1
    rwa [Nat.one_mul,Nat.pow_zero,Nat.mul_one] at len
  intro n G S d A low le alt cover
  have nine := Nat.le_trans (by decide : 9 ≤ 10) low
  have found := Inverse.view_cycles cover
  obtain ⟨N,labels⟩ := reads n G d A (Inverse.view G S) nine le alt found
  apply undo (N:=N)
  intro c
  obtain ⟨j,e⟩ := (pat d le).2 low c
  have ok := ((h j).2 n G S d (Points.rename A N) nine labels
    (Naming.renamed found N)).1 (Inverse.enabled G S)
  exact ⟨j,fun x => (ok x).trans (e x)⟩

section
variable {U I : Dictionary a b}

/-! ## Positive expansion through a dictionary with inverse entries -/

def Correct (G : FinGroup n) (S : Fin a → Fin n) (U I : Dictionary a b) :=
  ∀ i, val G S I i = G.inv (val G S U i)

def render (U I : Dictionary a b) : SignedWord b → PositiveWord a
  | [] => []
  | (i,true)::w => U i ++ render U I w
  | (i,false)::w => I i ++ render U I w

theorem render_length (p : Small U u) (q : Small I u) (w : SignedWord b) :
    (render U I w).length ≤ w.length*u := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons z w ih =>
    obtain ⟨i,z⟩ := z
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    cases z with
    | false =>
      rw [render,List.length_append]
      exact Nat.add_le_add (q i) ih
    | true =>
      rw [render,List.length_append]
      exact Nat.add_le_add (p i) ih

theorem renders (h : Correct G S U I) (w : SignedWord b) :
    evalPositive G S (render U I w) = evalWord G (val G S U) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨i,z⟩ := z
    cases z with
    | false =>
      rw [render,word_eval_append,ih]
      exact congrArg (fun x => G.mul x _) (h i)
    | true => rw [render,word_eval_append,ih]; rfl

def expand (U : Dictionary a b) : PositiveWord b → PositiveWord a
  | [] => []
  | i::p => U i ++ expand U p

theorem expand_length (p : Small U u) (w : PositiveWord b) :
    (expand U w).length ≤ w.length*u := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    rw [expand,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (p i)

theorem evaluate (G : FinGroup n) (S : Fin a → Fin n) (U : Dictionary a b) (w : PositiveWord b) :
    evalPositive G S (expand U w) = evalPositive G (val G S U) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [expand,word_eval_append,ih]; rfl

theorem Small.mono (h : Small U u) (le : u ≤ v) : Small U v := fun i => Nat.le_trans (h i) le

def Ready (A : Action G d) (S : Fin a → Fin n) (U I : Dictionary a b) :=
  Error.Covers A (val G S U) ∧ Correct G S U I

theorem leaf (big : 10 ≤ Q) (fit : b ≤ Q^r) (bits : Q ≤ 2^k) (small : Small U u) :
    ∃ I : Dictionary a b, Small I (2^(Inverse.naturalScale r*(k*k))*u) ∧
    ∀ n (G : FinGroup n) (S : Fin a → Fin n) d (A : Action G d),
      10 ≤ d → d ≤ Q → Alternating A → Error.Covers A (val G S U) → Correct G S U I := by
  obtain ⟨v,pay,P,len,ok⟩ := Inverse.natural big fit bits
  refine ⟨fun i => expand U (P i),?_,?_⟩
  · intro i
    exact Nat.le_trans (expand_length small _) (Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.le_of_eq (len i)) (Nat.le_trans (Nat.le_succ _) pay)))
  intro n G S d A low le alt cover i
  exact (evaluate G S U (P i)).trans (ok n G (val G S U) ⟨d,A,low,le,alt,cover⟩ i)

end

end SWP.AltInvert
