import SWP.S08OrbitComparisons.Root.Trials.Board

/-! # Supplying all individual spacer tests at both ends -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ControlGate (Stock Board)
variable {n l b q r t K C e h s z d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {A : Fin q → Prop} {j : Fin M.size} {x : Fin r}
  {dir : Bool} {P V : PositiveWord l}
open SWP.CosetReader (Wire)
variable {own : Fin r → Prop}
open SWP.ControlGate (copy)
variable {W : Fin c → PositiveWord l}
open SWP.ReadingShift (singleton)
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}

structure Ready (w : Spacers (G:=G) S W V p) (a : Book lab e t)
    (Γ : Board O q N) (own : Fin r → Prop) : Prop where
  available : Available a Γ own
  tests : ∀ {j d} (R : Region M own j d) (i : Fin d)
    {ι : Type} (input : Fin r → ι → Bool),
    (∀ k, TwoEnds.Bit (w.scene a R i) (fun x => input x k = true)) →
    Stock Γ (R.place a i) (a.offers j).probes input

theorem Ready.powers (ok : Ready w a Γ own) (R : Region M own j d) (i : Fin d) :
    Stock Γ (R.place a i) (a.offers j).probes (Trials.table (w.scene a R i) V p) := by
  apply ok.tests R i
  rintro ⟨z,i',k⟩
  obtain ⟨F,test,eq⟩ := Trials.stored w.power (w.scene a R i) z i' k
  have same : (fun x => Trials.table (w.scene a R i) V p x (z,i',k) = true) = F := by
    funext x
    apply propext
    exact ⟨fun h => (eq x).mpr (of_decide_eq_true h),fun h => decide_eq_true ((eq x).mp h)⟩
  rw [same]
  exact test

theorem install (w : Spacers (G:=G) S W V p) (big : 2 ≤ K)
    (ore : ModelProbes.SimpleInputs) (av : Available a Γ own)
    (deliver : ∀ f, TwoEnds.Menu Γ S W dir (K^2) e s 0 f → Can S E Γ.Z Γ.A dir P f) :
    Ready w a (board S E Γ.Z Γ.A dir P own (K^e)) own := by
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) big
  have le : K ≤ K^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have atBit {j d} (R : Region M own j d) (i : Fin d) (bit : Fin r → Bool)
      {E₀ F : Fin r → Prop} (old : Wire a.bits 0 E₀) (new : TwoEnds.Bit (w.scene a R i) F)
      (hit : ∀ x, bit x = true ↔ E₀ x ∧ F x) (y) :
      Can S E Γ.Z Γ.A dir P (copy O bit ((R.place a i).constant y)) := by
    let _ := (a.offers j).cases
    obtain ⟨b,cost,data⟩ := (a.offers j).data.reader
    have simple := (M.fee j).model.simple
    apply deliver
    apply TwoEnds.singleton _ (Nat.pow_pos pos)
    refine ⟨d,_,_,b,group M j,(a.offers j).probes,w.scene a R i,R.place a i,
      Fin t,a.bits,E₀,F,y,R.size lab,Nat.le_trans cost (Nat.pow_le_pow_left le _),
      simple,data,(ore simple).2.2,av.2 R i,w.source av R i dir,
      old.mono (Nat.zero_le _),new,?_⟩
    exact fun x _ => ⟨fun h => ite_eq_left ((hit x).mpr h),
      fun h => ite_eq_right (fun e => h ((hit x).mp e))⟩
  have full {j d} (R : Region M own j d) (i : Fin d) :=
    atBit R i (fun _ => true) (Wire.constant a.bits 0 True) .all
      (fun _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => rfl⟩)
  constructor
  · have blank := deliver (Prepare.blank O)
      ⟨[],Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl⟩
    obtain ⟨k,eq⟩ := blank.index (own:=own) (fun _ _ => rfl) (K^e)
    refine ⟨⟨k,fun x => congrFun eq x⟩,?_⟩
    intro j d R i
    let _ := (a.offers j).cases
    exact ControlGate.supply (a.offers j).data pos lab.small (a.offers j).price
      (fun _ => Can.slot (full R i) (fun _ h => R.away a i (fun z => h z.1)) _ _)
      (fun k _ => Can.slot (atBit R i _ (Wire.bit a.bits k) .all
        (fun _ => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩)) (fun _ h => R.away a i (fun z => h z.1)) _ _)
  intro j d R i ι input bit
  let _ := (a.offers j).cases
  exact ControlGate.supply (a.offers j).data pos lab.small (a.offers j).price
    (fun _ => Can.slot (full R i) (fun _ h => R.away a i (fun z => h z.1)) _ _)
    (fun k _ => Can.slot (atBit R i _ (Wire.constant a.bits 0 True) (bit k)
      (fun _ => ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩)) (fun _ h => R.away a i (fun z => h z.1)) _ _)

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Balanced)
open SWP.RootWords (Cost)
open SWP.RootBatch (Naming)
open SWP.WordMerge (copies)
variable {n l m b r t K C e L h z d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {a : Book lab e t} {j : Fin M.size} {x : Fin r} {o : Orbit G steps}
  {T : FinGroup m} {P V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {g : Fin n} {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p}

/-! ## Length and companion bounds at the child scale -/

/-- The exponent only pays for copies and concatenation. Both ordinary
length and companion length retain a single factor of the input scale. -/
def Paid (K : Nat) (I : Dictionary l l) (L a : Nat) (P : PositiveWord l) :=
  Cost I P (K^a * L)

namespace Paid

theorem increase (h : Paid K I L b P) (pos : 0 < K) (le : b ≤ c) : Paid K I L c P :=
  Cost.mono h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos le))

theorem add (h : Paid K I L b P) (k : Paid K I L c V) (big : 2 ≤ K) :
    Paid K I L (b+c+1) (P++V) := by
  have x : Gate.Bound K b (K^b) := ⟨Nat.le_refl _⟩
  have y : Gate.Bound K c (K^c) := ⟨Nat.le_refl _⟩
  apply (Cost.add h k).mono
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (x.plus y big).le

theorem many (h : Paid K I L b P) {n} (k : n ≤ K^c) :
    Paid K I L (c+b) (copies P n) := by
  unfold Paid
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Cost.repeat h k

theorem transfer (h : Paid K I L b P) (k : ExtraCalls.Balanced V P) : Paid K I L b V :=
  Cost.transfer h k

theorem expand {w : PositiveWord c} (h : ∀ i, Paid K I L b (W i))
    (len : w.length ≤ K^d) : Paid K I L (d+b) (AltInvert.expand W w) := by
  unfold Paid
  rw [Nat.pow_add,Nat.mul_assoc]
  exact RootWords.cost_slots h len

end Paid

theorem book_cost {B : Nat} (hp : Cost I P B) (hw : ∀ i, Cost I (W i) B)
    (w : PositiveWord c) : Cost I (TwoEnds.block W P w) (TwoEnds.symbols w * B) := by
  have sides (u : PositiveWord c) : Cost I (TwoEnds.first W P u) (u.length*2*B) ∧
      Cost I (TwoEnds.last W P u) (u.length*2*B) := by
    induction u with
    | nil => exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    | cons i u ih =>
      rw [TwoEnds.first,TwoEnds.last,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.two_mul]
      refine ⟨?_,ih.2.add ((hw i).add hp)⟩
      rw [Nat.add_comm]
      exact (hp.add (hw i)).add ih.1
  rw [TwoEnds.block,TwoEnds.symbols,Nat.add_mul,Nat.add_mul 1,Nat.one_mul]
  exact (sides w).1.add (hp.add (sides w).2)

open SWP.Batch.Sum (left right parts)

def spacerList (V : PositiveWord l) (p : Nat) : Dictionary l (p+1+l) :=
  Row.alphabet (fun i : Fin (p+1) => copies V i.val)

theorem spacers (gen : EdgeRead.Generated G S) (V : PositiveWord l) (p : Nat) :
    Spacers (G:=G) S (spacerList V p) V p := by
  refine ⟨?_,fun j => ⟨left l j,by rw [spacerList,Row.alphabet,Row.first]⟩⟩
  have raw (i) : TwoEnds.values G S (spacerList V p) (right (p+1) i) = S i :=
    Row.raw G S _ i
  intro g
  obtain ⟨w,rfl⟩ := gen g
  refine ⟨w.map (fun z => (right (p+1) z.1,z.2)),?_⟩
  induction w with
  | nil => rfl
  | cons z w ih => simp only [List.map_cons,evalWord,evalLetter,raw,ih]

theorem spacer_cost (pos : 0 < K) (hv : Paid K I L z V)
    (fit : p ≤ K^2) (letter : ∀ i, Cost I [i] L) (i) :
    Paid K I L (2+z) (spacerList V p i) := by
  rcases parts i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [spacerList,Row.alphabet,Row.first]
    exact hv.many (Nat.le_trans (Nat.le_of_lt_succ i.isLt) fit)
  rw [spacerList,Row.alphabet,Row.last]
  exact (letter i).mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Board)
open SWP.RootWords (Cost)
open SWP.RootBatch (Naming Split)
open SWP.WordMerge (copies)
variable {n l m b q r t K C e L h s z v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {o : Orbit G steps}
  {T : FinGroup m} {early dir : Bool} {P V : PositiveWord l}
open SWP.RootWords (prefixPower)
variable {W : Fin c → PositiveWord l}
open SWP.BaseAction (base)
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}

/-! ## A single return reference before choosing an orbit or wait -/

def symbolDegree (h : Nat) := 3+h+1

def jointDegree (e s z : Nat) := max (prefixPower e s + prefixPower e s + 1) (2+z)

def sideDegree (h s z e v : Nat) :=
  let m := 0 + TwoEnds.limit e (symbolDegree h) v + e + 1
  2*m + (2*TwoEnds.tourPower (symbolDegree h) + jointDegree e s z)

def returnDegree (h s z e v : Nat) :=
  let f := sideDegree h s z e v
  f + ((1+f)+f+1) + 1

def AtEnd (a : Book lab e t) (S : Fin l → Fin n) (E : Dictionary 2 l)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Periods.Test)
    (P : PositiveWord l) (w : Spacers (G:=G) S W V p) (dir : Bool) :=
  Ready w a (child S E J A tag cut dir P K e) (branch J A tag cut dir)

variable {f : RootCycle.Candidate l}
variable (u : Split K h s z v early S E I J A tag cut a L)
include u

theorem paired (valid : RootCycle.Valid f K early S I O (branch J A tag cut false) (K^z*L)) :
    ∃ P, Paid K I L (returnDegree h s z e v) P ∧
    ∃ w : Spacers (G:=G) S (spacerList f.word f.p) f.word f.p,
      (∀ dir, AtEnd a S E J A tag cut P w dir) ∧
      ∀ x, branch J A tag cut true x →
        ∀ {m d} {T : FinGroup m} (r : Naming (O x) T d),
          Row.ReturnBound r.act (evalPositive G S P) K f.p := by
  obtain ⟨X,bx,lx⟩ := initial u true
  obtain ⟨Y,by',ly⟩ := initial u false
  let Γ := child S E J A tag cut true X K e
  let Δ := child S E J A tag cut false Y K e
  let W := spacerList f.word f.p
  have w := spacers u.gen f.word f.p
  obtain ⟨o,empty⟩ := w.power 0
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) u.big
  have le : K ≤ K^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have big := Nat.le_trans u.big le
  obtain ⟨walk,len,tour⟩ := Transport.tour (show 0 < K^2 from Nat.pow_pos pos)
    (Nat.add_pos_left (Nat.succ_pos f.p) l)
  have points : Gate.Bound K 3 (f.p+1) := ⟨Trials.period_fit u.big valid.fit⟩
  have letters : Gate.Bound K h l := ⟨u.letters⟩
  have fit : f.p+1+l ≤ (K^2)^symbolDegree h :=
    Nat.le_trans (points.plus letters u.big).le (Nat.pow_le_pow_left le _)
  let B := jointDegree e s z
  have slots : ∀ i, Paid K I L B (W i) :=
    fun i => (spacer_cost pos (z:=z) valid.short valid.fit u.unit i).increase pos (le_max_right _ _)
  have base : Paid K I L B (X++Y) :=
    (Paid.add bx by' u.big).increase pos (le_max_left _ _)
  have block : Paid K I L (2*TwoEnds.tourPower (symbolDegree h)+B)
      (TwoEnds.block W (X++Y) walk) := by
    unfold Paid
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
    apply (book_cost base slots walk).mono
    exact Nat.mul_le_mul_right _ (TwoEnds.tour_bound big fit len)
  let H := (K^2)^e
  have lo : K^e ≤ H := Nat.pow_le_pow_left le _
  obtain ⟨i,hi⟩ := lx.1
  obtain ⟨j,hj⟩ := ly.1
  have both := TwoEnds.assemble (Γ:=Γ) (Δ:=Δ) (P:=X) (V:=Y) (S:=S) (U:=E)
    (W:=W) (o:=o) big fit u.width empty tour len
    (served _ _ _ _ true X _ _) (served _ _ _ _ false Y _ _)
    ⟨i,fun _ _ => hi _⟩ ⟨j,fun _ _ => hj _⟩ lo lo e 0
  let m := Prepare.copiesFor H ((K^2)^(0+TwoEnds.limit e (symbolDegree h) v))
  let J₀ := copies (TwoEnds.block W (X++Y) walk) m
  have b : Paid K I L (sideDegree h s z e v) J₀ := by
    apply block.many
    rw [Nat.pow_mul]
    exact (Prepare.pay big (Nat.le_refl _) (Nat.le_refl _)).2
  obtain ⟨Z,bz,hz⟩ := u.back.bound J₀
  have mid : Paid K I L (1+sideDegree h s z e v) Z := by
    apply bz.mono
    rw [Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
    exact Nat.mul_le_mul u.big (Cost.plain b)
  refine ⟨TwoEnds.around J₀ Z J₀,b.add (mid.add b u.big) u.big,w,?_,
    fun x hx _ _ _ r => hz x hx r f.p valid.two⟩
  intro dir
  cases dir with
  | true =>
    exact install (s:=symbolDegree h) w u.big u.ore lx
      (fun _ menu => Trials.append_left (both.1 _ menu) _)
  | false =>
    exact install (s:=symbolDegree h) w u.big u.ore ly
      (fun _ menu => Trials.append_right (Trials.append_right (both.2.1 _ menu) _) _)

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.ControlGate (Values)
open SWP.RootBatch (Naming)
variable {n m q r t K C e h d : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {a : Book lab e t}
  {A : Fin q → Prop} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}
open SWP.ReadingShift (singleton)
variable {u : Naming o T d}
open SWP.ControlGate (stack)
variable {ι : Type} {F : ι → Values O}

/-! ## Product requests on disjoint coordinates -/

theorem quiet (xs : List ι) (off : ∀ i ∈ xs, F i x = (O x).A.one) :
    stack O (xs.map F) x = (O x).A.one := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,stack,Prepare.combine,off i (.head _),(O x).A.one_mul]
    exact ih (fun _ h => off _ (.tail _ h))

theorem solo {i : ι} {xs : List ι} (nodup : xs.Nodup) (mem : i ∈ xs)
    (off : ∀ k, k ≠ i → F k x = (O x).A.one) :
    stack O (xs.map F) x = F i x := by
  induction xs with
  | nil => exact (List.not_mem_nil mem).elim
  | cons k xs ih =>
    rw [List.map_cons,stack,Prepare.combine]
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [quiet xs (fun j h => off j (fun eq => miss (eq ▸ h))),(O x).A.mul_one]
    rw [off k (fun eq => miss (eq.symm ▸ rest)),(O x).A.one_mul,ih nd rest]

theorem collect {u : Naming (O x) T d} {f : Fin d → Fin m} {F : Fin d → Values O}
    (ok : ∀ i, At u (F i x) (singleton T i (f i))) :
    At u (stack O ((List.finRange d).map F) x) f := by
  have part (xs : List (Fin d)) (nd : xs.Nodup) :
      At u (stack O (xs.map F) x) (fun i => if i ∈ xs then f i else T.one) := by
    induction xs with
    | nil =>
      simpa only [List.map_nil,stack,Prepare.blank,List.not_mem_nil,ite_false] using At.one u
    | cons i xs ih =>
      obtain ⟨miss,dup⟩ := List.nodup_cons.mp nd
      have a := (ok i).mul (ih dup)
      rw [List.map_cons,stack,Prepare.combine]
      convert a using 1
      funext k
      by_cases h : k = i
      · subst k
        simp only [ReadingShift.singleton,List.mem_cons_self,ite_true,miss,ite_false,T.mul_one]
      simp only [ReadingShift.singleton,h,ite_false,T.one_mul,List.mem_cons,false_or]
  simpa only [List.mem_finRange,ite_true] using part _ (List.nodup_finRange d)

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.ControlGate (Values Place Board)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e h d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}
  {P V : PositiveWord l}
open SWP.RootBatch (flag)
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
open SWP.Affine (gp)
variable {g : Fin n} {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.ControlGate (stack)
variable {wait : Nat} {y : Fin d} {R : Region M own j d}

/-! ## Gated tuples along the selected cycle -/

abbrev Ink (m t p : Nat) := Option (Fin t) × (Fin p → Fin m)

def clear (T : FinGroup m) (t p : Nat) : Ink m t p := (none,fun _ => T.one)

def path (u : Naming o T d) (g : Fin n) (y : Fin d) (p : Nat) (k : Fin p) :=
  Trials.pos u.act g y k.val

def Good (u : Naming o T d) (S : Fin l → Fin n) (P V : PositiveWord l) (wait : Nat)
    (y : Fin d) (p : Nat) :=
  Trials.Accept u.act (gp G (evalPositive G S P) wait) (evalPositive G S V) y y p

theorem Good.injective (h : Good u S P V wait y p) :
    Function.Injective (path u (evalPositive G S V) y p) :=
  fun _ _ eq => h.1.unique eq

theorem Good.along (h : Good u S P V wait y p) (k : Fin p) :
    Trials.At u.act (gp G (evalPositive G S P) wait) (evalPositive G S V)
      (path u (evalPositive G S V) y p k) y k :=
  ⟨Trials.simultaneous.mpr ⟨h.1,(Trials.simultaneous.mp h).2.1,k,rfl⟩,rfl⟩

theorem good_of_tag {i : Fin d} {k : Fin p}
    (a : Trials.At u.act (gp G (evalPositive G S P) wait) (evalPositive G S V) i y k) :
    Good u S P V wait y p := by
  obtain ⟨per,h,_⟩ := Trials.simultaneous.mp a.1
  exact Trials.simultaneous.mpr ⟨per,h,⟨0,per.1⟩,Trials.start _ _ _⟩

noncomputable def color (w : Spacers (G:=G) S W V p) (a : Book lab e t) (R : Region M own j d)
    (P : PositiveWord l) (wait : Nat) (y : Fin d) (θ : Ink (M.fee j).model.size t p)
    (x : Fin r) (i : Fin d) : Fin (M.fee j).model.size := by
  classical
  exact if h : ∃ k : Fin p, flag (a.bits x) θ.1 = true ∧
      Trials.tagged (w.scene a R i x) P V wait y k then θ.2 h.choose else (group M j).one

noncomputable def line (w : Spacers (G:=G) S W V p) (a : Book lab e t) (R : Region M own j d)
    (P : PositiveWord l) (wait : Nat) (y : Fin d) (θ : Ink (M.fee j).model.size t p)
    (i : Fin d) : Values O := fun x => (R.place a i).put x (color w a R P wait y θ x i)

noncomputable def want (w : Spacers (G:=G) S W V p) (a : Book lab e t) (R : Region M own j d)
    (P : PositiveWord l) (wait : Nat) (y : Fin d) (θ : Ink (M.fee j).model.size t p) :=
  stack O ((List.finRange d).map (line w a R P wait y θ))

variable {θ : Ink (M.fee j).model.size t p} {i : Fin d}

theorem color_on {k : Fin p} (on : flag (a.bits x) θ.1 = true)
    (h : Trials.tagged (w.scene a R i x) P V wait y k) :
    color w a R P wait y θ x i = θ.2 k := by
  unfold color
  split
  · rename_i hit
    exact congrArg θ.2 (Trials.unique hit.choose_spec.2 h)
  · rename_i miss
    exact (miss ⟨k,on,h⟩).elim

theorem color_off (no : ¬(flag (a.bits x) θ.1 = true ∧
    Trials.tested (w.scene a R i x) P V wait y p)) :
    color w a R P wait y θ x i = (group M j).one := by
  unfold color
  split
  · rename_i hit
    obtain ⟨_,on,h⟩ := hit
    exact (no ⟨on,h.1⟩).elim
  rfl

theorem stated (ok : Ready w a Γ own) (big : 2 ≤ K) (ore : ModelProbes.SimpleInputs)
    (R : Region M own j d) (P wait y θ) :
    Trials.Listed Γ S W P V wait p K (e+3) (want w a R P wait y θ) := by
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) big
  have size := Nat.le_trans (R.size lab) (Nat.pow_le_pow_right pos (show 2 ≤ e+3 by omega))
  let _ := (a.offers j).cases
  obtain ⟨b,cost,data⟩ := (a.offers j).data.reader
  have simple := (M.fee j).model.simple
  refine ⟨_,?_,?_,fun _ _ => rfl⟩
  · rw [List.length_map,List.length_finRange]
    exact size
  intro f mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨d,_,_,b,group M j,(a.offers j).probes,w.scene a R i,R.place a i,Fin t,a.bits,
    _,y,θ.2,size,Nat.le_trans cost (Nat.pow_le_pow_right pos (by omega)),simple,data,
    (ore simple).2.2,ok.powers R i,w.source ok.available R i true,ok.available.2 R i,
    (flag_wire a θ.1).mono (Nat.zero_le _),?_⟩
  exact fun _ _ => ⟨fun _ on h => by rw [line,color_on on h],
    fun no => by rw [line,color_off no,Place.one]⟩

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n l m q r t K C e h d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {A : Fin q → Prop} {tag : Fin q → Nat} {j : Fin M.size} {x : Fin r}
  {o : Orbit G steps} {T : FinGroup m} {P V : PositiveWord l}
open SWP.RootBatch (flag)
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
variable {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p}
variable {wait : Nat} {y : Fin d} {R : Region M own j d}
variable {θ : Ink (M.fee j).model.size t p}

/-! ## Coordinates of the left requests -/

theorem want_off (no : ¬Here M own j d x) :
    want w a R P wait y θ x = (O x).A.one :=
  quiet _ (fun i _ => R.away a i no _)

theorem want_at (hx : Here M own j d x) :
    At (named lab hx) (want w a R P wait y θ x) (color w a R P wait y θ x) :=
  collect (u:=named lab hx) (F:=line w a R P wait y θ) (fun i => placed R a hx i _)

theorem want_idle (hx : Here M own j d x)
    (miss : ¬(flag (a.bits x) θ.1 = true ∧ Good (named lab hx) S P V wait y p)) :
    want w a R P wait y θ x = (O x).A.one := by
  have eq : color w a R P wait y θ x = fun _ => (group M j).one := by
    funext i
    apply color_off
    rintro ⟨on,h⟩
    obtain ⟨k,tag⟩ := Trials.locate h
    rw [Spacers.scene,R.sample_eq hx] at tag
    exact miss ⟨on,good_of_tag (k:=k) (i:=i) tag⟩
  apply (want_at (w:=w) (R:=R) hx).eq
  rw [eq]
  exact At.one _

theorem want_live (hx : Here M own j d x) (on : flag (a.bits x) θ.1 = true)
    (h : Good (named lab hx) S P V wait y p) :
    At (named lab hx) (want w a R P wait y θ x)
      (Isolate.place (group M j) (path (named lab hx) (evalPositive G S V) y p) θ.2) := by
  have eq : color w a R P wait y θ x =
      Isolate.place (group M j) (path (named lab hx) (evalPositive G S V) y p) θ.2 := by
    funext i
    by_cases hit : ∃ k, path (named lab hx) (evalPositive G S V) y p k = i
    · obtain ⟨k,rfl⟩ := hit
      rw [Isolate.place_on _ (path (named lab hx) (evalPositive G S V) y p) (fun _ _ eq => h.injective eq)]
      apply color_on on
      rw [Spacers.scene,R.sample_eq hx]
      exact h.along _
    rw [Isolate.place_off _ _ _ _ (fun k e => hit ⟨k,e.symm⟩)]
    apply color_off
    rintro ⟨_,test⟩
    obtain ⟨k,tag⟩ := Trials.locate test
    rw [Spacers.scene,R.sample_eq hx] at tag
    exact hit ⟨k,tag.2⟩
  rw [← eq]
  exact want_at hx

theorem want_clear (R : Region M own j d) (x : Fin r) :
    want w a R P wait y (clear (group M j) t p) x = (O x).A.one := by
  unfold want
  apply quiet
  intro i _
  rw [line,color]
  split <;> exact (R.place a i).one x

end

end SWP.RootMix
