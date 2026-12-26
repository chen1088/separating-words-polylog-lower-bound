import SWP.S08OrbitComparisons.Root.Scans

/-! # Reading a third tag, including the fallback used outside its range -/

namespace SWP.RootLevel
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters Inputs)
open SWP.Earlier (Orbit)

section
open SWP.RootWords (limit)
open SWP.AltInvert (Dictionary)
open SWP.LastTree (index index_ok)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r c d e Q L w : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {I : Dictionary b b} {F : Fin r → Nat}

theorem Scan.either {P Q : Spot u O s j → Prop} (x : Scan u O s j c P)
    (y : Scan u O s j d Q) : Scan u O s j (c+1+(d+1)+1+1) (fun v => P v ∨ Q v) := by
  apply (x.neg.both y.neg).neg.congr
  intro v
  constructor
  · intro no
    by_cases hp : P v
    · exact .inl hp
    exact .inr (Classical.byContradiction (fun hq => no ⟨hp,hq⟩))
  rintro (hp|hq) ⟨np,nq⟩
  · exact np hp
  exact nq hq

theorem index_test {z : Nat} (pos : 0 < z) (p : 0 < L) (i : Fin L) :
    index p z = i ↔ z = i.val+1 ∨ (L < z ∧ i.val = 0) := by
  by_cases small : z ≤ L
  · have eq := index_ok p pos small
    constructor
    · rintro rfl
      exact .inl eq.symm
    rintro (he|⟨lt,_⟩)
    · exact Fin.ext (Nat.succ.inj (eq.trans he))
    omega
  have zero : (index p z).val = 0 := by
    unfold index
    rw [dite_eq_right (by omega : ¬z-1 < L)]
  constructor
  · rintro rfl
    exact .inr ⟨Nat.lt_of_not_ge small,zero⟩
  rintro (he | ⟨_,eq⟩)
  · omega
  exact Fin.ext (zero.trans eq.symm)

def residualRate (p : Parameters) (h w : Nat) := readCost p h (13+w) + h + 4 + 10 + 1

theorem residual_depth (big : 2 ≤ K) (c h : Nat) :
    c*sq K + ceilLog K*h + 4 + ceilLog K*10 + 1 ≤ (c+h+4+10+1)*sq K := by
  have pos := sq_pos big
  have s := log_sq big
  have t := Nat.mul_le_mul_right h s
  rw [Nat.mul_comm (sq K)] at t
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem Travel.residual (t : Travel O S K h) (z : Decoder u s j) (w : Nat)
    (len : ∀ i, (Loops.err I i).length ≤ limit K w)
    (tag : ∀ x, RecordRead.Third (t.image x) I (F x)) :
    RecordRead.Residual (env u O s j) (limit K (residualRate p h w))
      (residualRate p h w * sq K) (K^10) (fun v => F v.x) := by
  have bound i := limit_prod (RootWords.alphabet u.big (OrderAttr.reset_bound u.big)) (len i)
  have raw := RecordRead.third (value:=fun v => F v.x) (t.test z (13+w))
    (OrderAttr.log_size t.letters) (OrderAttr.log_size (Nat.le_refl (K^10))) bound
    (fun v => tag v.x)
  have rise : readCost p h (13+w) ≤ residualRate p h w := by unfold residualRate; omega
  exact ⟨fun i => scan (raw.number i) (RootWords.limit_mono rise _) (residual_depth u.big _ _),
    scan raw.failure (RootWords.limit_mono rise _) (residual_depth u.big _ _)⟩

def slotRate (p : Parameters) (h w : Nat) :=
  let c := residualRate p h w
  c+1+(c+1+1+1)+1+1

theorem Atlas.slot (a : Atlas u O) (w : Nat)
    (len : ∀ i, (Loops.err I i).length ≤ limit K w)
    (tag : ∀ x, RecordRead.Third (a.t.image x) I (F x)) (pos : 0 < K^10) (i : Fin (K^10)) :
    Reads u O (slotRate p h w) (fun x => LastTree.index pos (F x) = i) := by
  intro s j
  have raw := a.t.residual (a.dec s j) w len tag
  have num : Scan u O s j (residualRate p h w) (fun v => F v.x = i.val+1) := raw.number i
  have large : Scan u O s j (residualRate p h w) (fun v => K^10 < F v.x) := raw.failure
  exact (num.either (large.both (Scan.constant u O s j (i.val = 0)))).congr
    (fun v => (index_test (tag v.x).pos pos i).symm)

end

section
open SWP.RootWords (limit Levels)
open SWP.RootRequests (Book)
open SWP.RootCompact (keyPower)
open SWP.RootSearch (Data grid)

/-! ## All grouped keys and the terminal list, uniformly in the chosen run -/

def refinedRate (p : Parameters) (h R C w : Nat) :=
  baseRate p h R C w + slotRate p h w + 1

def bitRate (p : Parameters) (h R C w c : Nat) := refinedRate p h R C w + c

def terminalCost (p : Parameters) (h R C w c : Nat) :=
  levelCost p h R (bitRate p h R C w c) (keyPower C)

variable {n K h R C w P Δ t e c U : Nat} {G : FinGroup n} {p : Parameters} {gen : Fin 2 → Fin n}
  {steps : List Step} {x : Data K C h w P Δ G gen steps} {u : System p K h R G x.lettersAt steps}
  {extra : Fin x.r → Fin t → Bool}

theorem refinedKeys (inp : Inputs p) (a : Atlas u x.O)
    (len : steps.length = 3*DyadicCalendar.rounds K) (z : Fin (grid K C)) :
    ReadsKeys u (x.bank z).Z (refinedRate p h R C w) := by
  have base := baseKeys inp x a len
  let B := x.bank z
  have pos : 0 < K^10 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) u.big)
  have col := a.slot (F:=B.F) w (x.cost z) B.final pos
  intro k s j
  apply ((base (B.X.forget k) s j).both (col (B.X.slot k) s j)).congr
  intro v
  change x.J.key v.x = B.X.forget k ∧ LastTree.index pos (B.F v.x) = B.X.slot k ↔
    B.Z.key v.x = k
  rw [← B.X.key,← B.slot]
  exact ⟨fun h => B.X.inj _ _ h.1 h.2,fun eq => by rw [eq]; exact ⟨rfl,rfl⟩⟩

theorem recordBits (inp : Inputs p) (a : Atlas u x.O)
    (len : steps.length = 3*DyadicCalendar.rounds K) (read : ReadsBits u x.O extra c) :
    ReadsBits u x.O (x.bits extra) (bitRate p h R C w c) := by
  intro i s j
  have code (f : x.Feature t) : Scan u x.O s j (bitRate p h R C w c)
      (fun v => x.bit extra v.x f = true) := by
    rcases f with (k | ⟨z,k⟩) | y
    · apply ((baseKeys inp x a len k s j).mono (by unfold bitRate refinedRate; omega)).congr
      intro v
      exact (decide_eq_true_iff).symm
    · apply ((refinedKeys inp a len z k s j).mono (Nat.le_add_right _ _)).congr
      intro v
      exact (decide_eq_true_iff).symm
    exact (read y s j).mono (Nat.le_add_left _ _)
  exact code ((Fintype.equivFin (x.Feature t)).symm i)

/-- One bound works for every assignment of active keys in every run.
The only records left to specify are the extra bits needed by mixed rows. -/
theorem terminal (inp : Inputs p) (a : Atlas u x.O)
    (len : steps.length = 3*DyadicCalendar.rounds K) (read : ReadsBits u x.O extra c)
    (b : Book (a.labels x.models) e (x.width t)) (eq : b.bits = x.bits extra)
    (enough : terminalCost p h R C w c ≤ U) (z : Fin (grid K C)) (A) :
    Levels K U x.lettersAt (x.bank z).Z A b.req := by
  have bits : ReadsBits u x.O b.bits (bitRate p h R C w c) := eq.symm ▸ recordBits inp a len read
  have keys : ReadsKeys u (x.bank z).Z (bitRate p h R C w c) :=
    fun k s j => (refinedKeys inp a len z k s j).mono (Nat.le_add_right _ _)
  exact levels b bits keys x.keys A enough

end

section
open SWP.RootWords (limit)
open SWP.LocalActions (ActsBy)
open SWP.EdgeRead (View rank target target_cancel)
open SWP.Readout (letter letter_eval)
variable {n b K h R r q a t d l m c w : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {H : Fin n → Prop} {T : FinGroup m} {P : Fin a → Fin m} {D : Fin a → SignedWord b}
  {W : Fin q → SignedWord b} {V : SignedWord b} {Y : Fin l → SignedWord b}
  {code : Fin m → Signature.Vec w}

/-! ## A test for a letter acting by a given inner automorphism at a numbered point -/

theorem acts_iff (x : View G S H T W V D P) (sep : CosetReader.Separates code)
    (ys : x.distinguishes Y) (dat : Mixed.Data T P c) (i : Nat)
    (z : Fin m) (f : Fin a → Fin a) (ok : ∀ j, P (f j) = conjugate T z (P j)) :
    ((x.table sep ys).edge i i ∧ ∀ y, (x.table sep ys).moves i y (f y)) ↔
      ∃ k, rank (x.key Y code) k = i ∧ ActsBy x.A x.σ T k (evalWord G S V) z := by
  constructor
  · rintro ⟨⟨k,hk,h⟩,all⟩
    have eq : target x.A (evalWord G S V) k = k := (x.unique sep ys).inj _ _ (h.trans hk.symm)
    have fixed := target_cancel x.A (evalWord G S V) k
    rw [eq] at fixed
    refine ⟨k,hk,fixed,OneSplit.ext dat (x.wreath.auto _ _) (ClassicalData.inner_auto T z) ?_⟩
    intro y
    have resp := x.resp.value k y
    have he := all y
    rw [← hk] at he
    have move := (x.moves_at sep ys k y (f y)).mp he
    change P (x.probe k y) = x.σ (evalWord G S V) (target x.A (evalWord G S V) k) (P y) at resp
    rw [move,eq,ok] at resp
    exact resp.symm
  rintro ⟨k,hk,fix,by_z⟩
  have eq : target x.A (evalWord G S V) k = k :=
    x.A.inj _ _ _ ((target_cancel x.A _ _).trans fix.symm)
  refine ⟨⟨k,hk,(congrArg (rank (x.key Y code)) eq).trans hk⟩,?_⟩
  intro y
  refine ⟨k,hk,dat.distinct _ _ ?_⟩
  change P (x.probe k y) = P (f y)
  rw [x.resp.value,EdgeRead.frame,eq,by_z,ok]

def actionRate (p : Parameters) (h : Nat) := indexCost p h + (indexCost p h+p.e) + 1

theorem Travel.action (t : Travel O S K h) (dec : Decoder u s j) (inp : Inputs p)
    (fit : Fits steps K) (i : Nat) (l : Fin b) (z : Fin (s.order j)) :
    Scan u O s j (actionRate p h) (fun v => ∃ k, rank (v.chart.key dec) k = i ∧
      ActsBy (O v.x).node.F (Classical.choose v.chart.action) (s.T j) k (S l) z) := by
  obtain ⟨d,min,le⟩ := fit s j
  obtain ⟨a,P,_,_,_,_,data⟩ := ModelProbes.lists inp.classified inp.simple.inputs
    (s.ms.get j).simple ⟨d,min.1,le⟩
  obtain ⟨C,bound,model⟩ := data.reader
  obtain ⟨g⟩ := probes (s:=s) (j:=j) u model.distinct data.invariant
  obtain ⟨f,ok⟩ := CosetWords.finite_selection _ (model.normal z)
  let V := letter l
  let B := t.scene dec g V
  have layout := (t.layout dec g V (L:=1) (Nat.le_refl _)).table
  have cost : dec.rate 1 ≤ limit K (indexCost p h) :=
    Nat.le_trans (dec.cost_table (show 1 ≤ limit K 0 from Nat.pow_pos (by decide)))
      (RootWords.limit_mono (Nat.le_add_right _ _) _)
  have low : dec.height+1 ≤ indexCost p h * sq K :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) dec.low_table)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have fixed : Scan u O s j (indexCost p h) (fun v => (B v).edge i i) :=
    scan (layout.edge i i) cost low
  have moves y : Scan u O s j (indexCost p h) (fun v => (B v).moves i y (f y)) :=
    scan (layout.moves i y (f y)) cost low
  have count : a ≤ K^p.e := Nat.le_trans model.count bound
  apply (fixed.both (Scan.all (F:=fun y v => (B v).moves i y (f y)) count moves)).congr
  intro v
  have eq := acts_iff (t.view g V v) dec.sep ((u.Y s).distinct _) model i z f ok
  rw [show evalWord G S V = S l from letter_eval _ _ _] at eq
  exact eq

end

section
open SWP.RootWords (limit)
open SWP.LocalActions (ActsBy)
open SWP.EdgeRead (rank)
open SWP.RootRequests (Labels)
open SWP.RootModels (Index)
variable {n b K h R r C : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {M : Index K C O} {o : Orbit G steps}

/-! ## Reading the common point numbers and the local-action directory -/

/-- Original coordinates and stage coordinates give the same test. -/
theorem Zone.acts (v : Zone u s j o) (i g z) :
    ActsBy o.node.F (Classical.choose v.action) (s.T j) i g (v.f i z) ↔
    ActsBy o.node.F o.node.σ o.node.T i g z := by
  have law := v.intertwines (Classical.choose_spec v.action).2 g i
  constructor
  · rintro ⟨fix,test⟩
    refine ⟨fix,fun y => (v.iso i).2 _ _ ?_⟩
    have eq := law y
    rw [fix,test,← (v.iso i).1.conj] at eq
    exact eq.symm
  rintro ⟨fix,test⟩
  refine ⟨fix,?_⟩
  intro y
  obtain ⟨z',rfl⟩ := (v.iso i).1.onto y
  rw [law,fix,test,(v.iso i).1.conj]

def marked (l : Labels M) (x : Fin r) (i : Nat) (g : Fin n)
    (z : Fin (M.fee (M.index x)).model.size) :=
  ∃ k : Fin (O x).node.b, k.val = i ∧ ActsBy (O x).node.F (O x).node.σ (O x).node.T
    (l.row x k) g (l.map x k z)

def reports (l : Labels M) (x : Fin r) (m : Fin M.size) (i : Nat) (g : Fin n)
    (z : Fin (M.fee m).model.size) :=
  ∃ eq : m = M.index x, marked l x i g (Fin.cast (congrArg (fun j => (M.fee j).model.size) eq) z)

theorem reports_here (l : Labels M) (x i g z) :
    reports l x (M.index x) i g z ↔ marked l x i g z :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨rfl,h⟩⟩

namespace Atlas
variable (a : Atlas u O) (M : Index K C O)

theorem marked_iff (v : Spot u O s j) (i g) (z : Fin (M.fee (M.index v.x)).model.size) :
    (∃ k, rank (v.chart.key (a.dec s j)) k = i ∧
      ActsBy (O v.x).node.F (Classical.choose v.chart.action) (s.T j) k g
        (bridge (a.matched M v.chart) z)) ↔ marked (a.labels M) v.x i g z := by
  have pos (k) := a.here M v.chart k
  constructor
  · rintro ⟨k,he,act⟩
    obtain ⟨q,rfl⟩ := ((a.labels M).bijective v.x).2 k
    have h := (a.rank_row M v.chart q _).mpr rfl
    rw [← (pos q).2] at act
    exact ⟨q,h.symm.trans he,(v.chart.acts _ _ _).mp act⟩
  rintro ⟨k,eq,act⟩
  refine ⟨_,((a.rank_row M v.chart k _).mpr rfl).trans eq,?_⟩
  rw [← (pos k).2]
  exact (v.chart.acts _ _ _).mpr act

theorem reports_read (inp : Inputs p) (fit : Fits steps K)
    (m : Fin M.size) (i : Nat) (k : Fin b) (z : Fin (M.fee m).model.size) :
    Reads u O (actionRate p h) (fun x => reports (a.labels M) x m i (S k) z) := by
  intro s j
  by_cases match_j : Matched M m s j
  · apply (a.t.action (a.dec s j) inp fit i k (bridge match_j z)).congr
    intro v
    have e := unique_model match_j (a.matched M v.chart)
    subst m
    exact (a.marked_iff M v i _ z).trans (reports_here _ _ _ _ _).symm
  apply ((Scan.constant u O s j False).mono (by unfold actionRate; omega)).congr
  intro v
  refine ⟨False.elim,?_⟩
  rintro ⟨eq,_⟩
  subst m
  exact match_j (a.matched M v.chart)

include a in
theorem present (i : Nat) :
    Reads u O (indexCost p h+2+2) (fun x => i < (O x).node.b) := by
  intro s j
  let d := a.dec s j
  let B := a.t.scene d (blank u s j) []
  have lay := (a.t.layout d (blank u s j) [] (L:=0) (Nat.le_refl _)).table
  have each k : Scan u O s j (indexCost p h) (fun v => (B v).edge i k) :=
    scan (lay.edge i k) (Nat.le_trans (d.cost_table (Nat.zero_le (limit K 0)))
      (RootWords.limit_mono (Nat.le_add_right _ _) _))
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) d.low_table)
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  apply (Scan.any (F:=fun k v => (B v).edge i k.val) (Nat.le_refl (K^2))
    (fun k => each k.val)).congr
  intro v
  constructor
  · rintro ⟨k,z,eq,_⟩
    rw [← eq]
    exact EdgeRead.rank_lt _ z
  intro le
  obtain ⟨k,eq⟩ := (B v).exact.onto ⟨i,le⟩
  exact ⟨⟨_,Nat.lt_of_lt_of_le (EdgeRead.rank_lt _ ((B v).target k))
    (a.t.small v.x)⟩,k,eq,rfl⟩

end Atlas

end

end SWP.RootLevel
