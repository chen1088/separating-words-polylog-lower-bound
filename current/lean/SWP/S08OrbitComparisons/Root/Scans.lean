import SWP.S08OrbitComparisons.Root.LeafSelect

/-! # Combining signed tests under a common quasipolynomial bound -/

namespace SWP.RootLevel
open SWP.PositiveWalk

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.RootWords (limit limit_mono)
open SWP.OrderAttr (Signal)
open SWP.ExtraCalls (Keys)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r C c d e t l q : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {P Q : Spot u O s j → Prop}

def Scan (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (s : Stage steps) (j : s.Index) (c : Nat) (P : Spot u O s j → Prop) :=
  Signal (env u O s j) (limit K c) (c * sq K) P

theorem scan (z : Signal (env u O s j) t d P) (cost : t ≤ limit K c)
    (depth : d ≤ c * sq K) : Scan u O s j c P := (z.cost cost).mono depth

namespace Scan

theorem mono (z : Scan u O s j c P) (le : c ≤ d) : Scan u O s j d P :=
  scan z (limit_mono le _) (Nat.mul_le_mul_right _ le)

theorem congr (z : Scan u O s j c P) (eq : ∀ v, P v ↔ Q v) : Scan u O s j c Q :=
  OrderAttr.Signal.congr z eq

theorem both (x : Scan u O s j c P) (y : Scan u O s j d Q) :
    Scan u O s j (c+d+1) (fun v => P v ∧ Q v) := by
  have raw := Signal.both (x.mono (Nat.le_add_right c d)) (y.mono (Nat.le_add_left d c))
  apply scan raw (limit_mono (Nat.le_succ _) _)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (sq_pos u.big) _

theorem neg (z : Scan u O s j c P) : Scan u O s j (c+1) (fun v => ¬P v) := by
  apply scan (Signal.neg z) (limit_mono (Nat.le_succ _) _)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (sq_pos u.big) _

theorem constant (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (s : Stage steps) (j : s.Index) (D : Prop) : Scan u O s j 1 (fun _ => D) := by
  classical
  exact scan (OrderAttr.fixed _ _ 0 D) (Nat.le_refl _) (by rw [Nat.one_mul]; exact sq_pos u.big)

theorem any {F : Fin q → Spot u O s j → Prop} (fit : q ≤ K^e)
    (z : ∀ i, Scan u O s j c (F i)) :
    Scan u O s j (c+e+2) (fun v => ∃ i, F i v) := by
  have raw := OrderAttr.any (F:=F) (OrderAttr.log_size fit) z
  apply scan raw (limit_mono (by omega) _)
  rw [Nat.add_mul,Nat.add_mul]
  have h := Nat.mul_le_mul_right e (log_sq u.big)
  rw [Nat.mul_comm (sq K)] at h
  have := sq_pos u.big
  omega

theorem all {F : Fin q → Spot u O s j → Prop} (fit : q ≤ K^e)
    (z : ∀ i, Scan u O s j c (F i)) :
    Scan u O s j (c+e) (fun v => ∀ i, F i v) := by
  have raw := OrderAttr.all (F:=F) (OrderAttr.log_size fit) z
  apply scan raw (limit_mono (by omega) _)
  rw [Nat.add_mul,Nat.mul_comm e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right e (log_sq u.big)) _

end Scan

def Reads (u : System p K h R G S steps) (O : Fin r → Orbit G steps) (c : Nat)
    (F : Fin r → Prop) :=
  ∀ (s : Stage steps) j, Scan u O s j c (fun v => F v.x)

def ReadsKeys (u : System p K h R G S steps) (J : Keys O q) (c : Nat) :=
  ∀ k, Reads u O c (fun x => J.key x = k)

def ReadsBits (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (bits : Fin r → Fin l → Bool) (c : Nat) :=
  ∀ i, Reads u O c (fun x => bits x i = true)

theorem ReadsKeys.pull {J : Keys O q} (z : ReadsKeys u J c) (fit : q ≤ K^e)
    (D : Fin q → Prop) : Reads u O (c+1+1+e+2) (fun x => D (J.key x)) := by
  intro s j
  have f k := (z k s j).both (Scan.constant u O s j (D k))
  apply (Scan.any (F:=fun k v => J.key v.x = k ∧ D k) fit f).congr
  intro v
  exact ⟨fun ⟨_,eq,h⟩ => Eq.mpr (congrArg D eq) h,fun h => ⟨_,rfl,h⟩⟩

def indexCost (p : Parameters) (h : Nat) := tableCost p h 0 + tableDepth p h

theorem Atlas.index (a : Atlas u O) (s : Stage steps) (j : s.Index) (i : Nat) :
    Scan u O s j (indexCost p h) (fun v => EdgeRead.rank (v.chart.key (a.dec s j)) v.origin = i) :=
  scan (a.t.index _ i) (limit_mono (Nat.le_add_right _ _) _)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem depth_limit (K c : Nat) : 4^(c * sq K) ≤ limit K (2*c) := by
  change (2^2)^(c * sq K) ≤ 2^(2*c * sq K)
  rw [← Nat.pow_mul, Nat.mul_assoc]

end

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.LeafWords (Allowed)
open SWP.RootRequests (Book Labels)
open SWP.RootModels (Index)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Place Values)
open SWP.LastTree (Top)
open SWP.RootWords (limit limit_mono)
variable {n b K h R r C e c d w q U : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {M : Index K C O} {a : Atlas u O} {l : Labels M} {J : Keys O q} {A : Fin q → Prop}
  {F : Values O}

/-! ## The actual request list at a terminal level -/

/-- Leave the prescribed value free, as required for the Ore recursion. -/
inductive Literal (book : Book l e w) :
    ∀ m, ∀ T : FinGroup m, Place O T → (Fin r → Bool) → Prop
  | slot (m : Fin M.size) (i : Fin (K^2)) (k : Option (Fin w)) :
      Literal book _ _ (book.pts.place m i) (book.gate k)

theorem allowed (book : Book l e w) (i) : Allowed (Literal book) (book.req i) := by
  unfold Book.req
  cases (Book.encode M e w).symm i with
  | none => exact .inl (fun _ => rfl)
  | some z =>
    obtain ⟨m,i,k,y⟩ := z
    exact .inr ⟨_,_,_,_,(book.offers m).value y,.slot m i k,
      (M.fee m).model.simple,fun _ => rfl⟩

theorem gates (book : Book l e w) (read : ReadsBits u O book.bits c) (k : Option (Fin w)) :
    Reads u O (c+1) (fun x => book.gate k x = true) := by
  intro s j
  cases k with
  | none => exact (OrderAttr.yes _ _ _).congr (fun _ => ⟨fun _ => rfl,fun _ => trivial⟩)
  | some i => exact (read i s j).mono (Nat.le_succ _)

def fireCost (p : Parameters) (h c d : Nat) := (c+1+1+d+2)+(c+1)+1+indexCost p h+1

theorem fires (book : Book (a.labels M) e w) (read : ReadsBits u O book.bits c)
    (keys : ReadsKeys u J c) (fit : q ≤ K^d) (A : Fin q → Prop)
    (k : Option (Fin w)) (i : Fin (K^2)) (s : Stage steps) (j : s.Index) :
    Scan u O s j (fireCost p h c d) (a.Fire s j J A (book.gate k) i) :=
  (((keys.pull fit (Top J A)) s j).both (gates book read k s j)).both (a.index s j i.val)

theorem written (book : Book (a.labels M) e w) (read : ReadsBits u O book.bits c)
    (keys : ReadsKeys u J c) (fit : q ≤ K^d) (A : Fin q → Prop)
    (s : Stage steps) (ok : Allowed (Literal book) F) (more : fireCost p h c d ≤ U) :
    Atlas.Written u s J A F (limit K U) (fireCost p h c d * sq K) := by
  rcases ok with none | ⟨m,T,P,bit,z,pol,_,on⟩
  · exact a.idle (fun x _ => none x)
  cases pol with
  | slot m i k =>
    rw [funext on]
    exact Atlas.select book m i _ z (fun j =>
      OrderAttr.Signal.cost (fires book read keys fit A k i s j) (limit_mono more K))

end

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Book)
open SWP.RootModels (Index)
open SWP.ExtraCalls (Keys)
open SWP.RootWords (limit limit_mono Levels)
open SWP.LeafWords (index)
variable {n b K h R r C e c d w Q U : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {M : Index K C O} {a : Atlas u O} {J : Keys O Q}

/-! ## Uniform terminal levels once the recorded bits are readable -/

def levelCost (p : Parameters) (h R c d : Nat) :=
  q p h + q p h * R + fixedPower p h + 2 + conditional p h (2 * fireCost p h c d)

theorem four (big : 2 ≤ K) : 4 ≤ limit K 2 :=
  Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right
    (by decide) (Nat.le_mul_of_pos_right 2 (sq_pos big)))

theorem data (book : Book (a.labels M) e w) (read : ReadsBits u O book.bits c)
    (keys : ReadsKeys u J c) (fit : Q ≤ K^d) (A : Fin Q → Prop)
    (s : Stage steps) (enough : levelCost p h R c d ≤ U) :
    LeafWords.Data S J A (Literal book) s.i (u.frame s).group (u.frame s).valid
      (limit K (operand p h (2 * fireCost p h c d))) (fireCost p h c d * sq K)
      (limit K (conditional p h (2 * fireCost p h c d))) (budget p h K s.i ^ R)
      (limit K (fixedPower p h)) (limit K U) := by
  unfold levelCost at enough
  refine ⟨fun j => (s.ms.get j).simple,u.fixed s,u.source s (depth_limit _ _),u.readers s,
    limit_mono (by omega) _,?_⟩
  intro F ok
  have more : fireCost p h c d ≤ operand p h (2 * fireCost p h c d) := by
    unfold operand
    omega
  obtain ⟨l,plan,few,enc⟩ := written book read keys fit A s ok more
  refine ⟨l,plan,?_,enc⟩
  have bound := limit_prod (four u.big)
    (Nat.le_refl (limit K (conditional p h (2 * fireCost p h c d))))
  exact Nat.le_trans (Nat.mul_le_mul_right _ few)
    (by rw [Nat.one_mul]; exact Nat.le_trans bound (limit_mono (by omega) _))

/-- The leaf uniformity bound does not depend on which keys are active. -/
theorem levels (book : Book (a.labels M) e w) (read : ReadsBits u O book.bits c)
    (keys : ReadsKeys u J c) (fit : Q ≤ K^d) (A : Fin Q → Prop)
    (enough : levelCost p h R c d ≤ U) : Levels K U S J A book.req := by
  refine ⟨Literal book,limit K U,?_,Nat.le_refl _,allowed book⟩
  intro i lt ms atLevel
  let s := stage lt atLevel
  refine ⟨_,s.order,(u.frame s).group,(u.frame s).valid,_,_,_,_,_,
    data book read keys fit A s enough,?_,?_⟩
  · have few : ms.length ≤ budget p h K i := (u.levels s).few
    rw [size_at] at few
    unfold levelCost at enough
    exact Nat.le_trans few (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega)))
  change budget p h K i ^ R ≤ _
  rw [reader_at]
  unfold levelCost at enough
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.RootWords (limit limit_mono)
open SWP.OrderAttr (Signal Tests log_size scan_bound)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r c d e l M a : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {xs : List (PositiveWord b)} {F : Fin r → Nat}

/-! ## Reading the second attribute from the point action -/

def readCost (p : Parameters) (h e : Nat) := tableCost p h e + tableDepth p h

theorem Travel.test (t : Travel O S K h) (z : Decoder u s j) (e : Nat) :
    OrderAttr.Tests (env u O s j) (limit K (readCost p h e)) (readCost p h e * sq K)
      (limit K e) (fun v => t.image v.x) := by
  intro w le
  have ht := Nat.le_trans (scan_bound u.big z.height)
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) z.low_table)
  exact ((t.tests z _ w le).cost
    (Nat.le_trans (z.cost_table (Nat.le_refl _)) (limit_mono (Nat.le_add_right _ _) _))).mono
    (Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

theorem Travel.see (t : Travel O S K h) (z : Decoder u s j) (e : Nat) :
    RecordRead.Probes (env u O s j) S O (fun v => v.x) (limit K e)
      (limit K (readCost p h e)) (readCost p h e * sq K) := by
  apply RecordRead.probes (t.test z e)
  intro v V
  exact iff_of_eq (congrArg (fun x => x = (O v.x).P.one) ((t.pt v.x).signed t.gen V))

open SWP.OrderAttr (tableBits depth depthExp cost Reader)

/-- The observation space need not be enumerated. Representatives are
chosen for the finite list of actual point actions before pulling the
tests back to the labelled observations. -/
theorem Travel.reader (t : Travel O S K h) (input : Series.ProductInput)
    (tests : OrderAttr.Tests (env u O s j) M d (cost K h (tableBits b K) l (K^10))
      (fun v => t.image v.x))
    (size : xs.length ≤ K^a) (len : ∀ w ∈ xs, w.length ≤ l) :
    Reader (env u O s j) M (d + ceilLog K * depthExp h a)
      (fun v => t.image v.x) xs (K^10) := by
  rcases Nat.eq_zero_or_pos r with he | pos
  · subst r
    exact OrderAttr.vacuous _ _ (fun v => Fin.elim0 v.x) _ _ _ _
  obtain ⟨F₀,δ,eq⟩ := OrderAttr.representatives pos t.image
  have bound : OrderAttr.Bounds b K h (2^tableBits b K) (tableBits b K) :=
    ⟨u.big,t.letters,Nat.pow_pos (by decide),Nat.le_refl _⟩
  have obs : OrderAttr.Tests (env u O s j) M d (cost K h (tableBits b K) l (K^10))
      (OrderAttr.chooseModel F₀ (fun v => δ v.x)) :=
    fun w le => (tests w le).congr (fun v => eq v.x w)
  have raw := OrderAttr.reader input bound (log_size (OrderAttr.width_bound u.big t.letters))
      obs (log_size size) len (log_size (Nat.le_refl (K^10)))
  exact fun i => ((raw.mono (OrderAttr.depth_bound u.big _ _ _)) i).congr
    (fun v => ((eq v.x).attr input u.big t.letters xs _).symm)

def orderCost (p : Parameters) (h c a : Nat) :=
  readCost p h (OrderAttr.exponent h c) + depthExp h a

theorem Travel.attribute (t : Travel O S K h) (z : Decoder u s j)
    (input : Series.ProductInput) (size : xs.length ≤ K^a)
    (len : ∀ w ∈ xs, w.length ≤ limit K c)
    (attr : ∀ x, Earlier.Attribute (O x).P ((O x).image S) xs (F x))
    (i : Fin (K^10)) :
    Scan u O s j (orderCost p h c a) (fun v => F v.x = i.val+1) := by
  have le : cost K h (tableBits b K) (limit K c) (K^10) ≤
      limit K (OrderAttr.exponent h c) := by
    unfold limit Growth.QuasiBound
    rw [← Nat.pow_two]
    exact OrderAttr.scaled u.big t.letters (Nat.le_refl _)
  have tests := t.test z (OrderAttr.exponent h c)
  have read := t.reader (s:=s) (j:=j) (u:=u) input
    (fun w hw => tests w (Nat.le_trans hw le)) size len
  have raw := RecordRead.read_attr read
    (value:=fun v => F v.x) (fun v => (t.pt v.x).attribute t.gen (attr v.x)) i
  apply scan raw (limit_mono (Nat.le_add_right _ _) _)
  rw [Nat.add_mul,Nat.mul_comm (depthExp h a)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (log_sq u.big)) _

end

section
open SWP.Schedule (Step Model)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.RootWords (limit)
open SWP.ModelList (Equivalent)
open SWP.RootModels (model)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r c d e : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {xs : List (PositiveWord b)} {F : Fin r → Nat} {lab : Nat → Model → Nat}

/-! ## Reading numerical attributes and their divisibility tests -/

def ReadsValue (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (F : Fin r → Nat) (c : Nat) := ∀ m, Reads u O c (fun x => F x = m)

theorem complete {M} (pos : ∀ x, 0 < F x) (fit : ∀ x, F x ≤ M)
    (read : ∀ i : Fin M, Reads u O c (fun x => F x = i.val+1)) :
    ReadsValue u O F (c+1) := by
  intro m s j
  by_cases ok : 0 < m ∧ m ≤ M
  · let i : Fin M := ⟨m-1,by omega⟩
    have eq : m = i.val+1 := by dsimp [i]; omega
    rw [eq]
    exact (read i s j).mono (Nat.le_succ _)
  apply ((Scan.constant u O s j False).mono (Nat.le_add_left 1 c)).congr
  intro v
  exact ⟨False.elim,fun he => ok (he ▸ And.intro (pos v.x) (fit v.x))⟩

theorem ReadsValue.onValues (read : ReadsValue u O F c) (pos : ∀ x, 0 < F x)
    (fit : ∀ x, F x ≤ K^d) (P : Nat → Prop) :
    Reads u O (c+1+1+d+2) (fun x => P (F x)) := by
  intro s j
  have look (i : Fin (K^d)) := (read (i.val+1) s j).both
    (Scan.constant u O s j (P (i.val+1)))
  apply (Scan.any (F:=fun i v => F v.x = i.val+1 ∧ P (i.val+1)) (Nat.le_refl (K^d)) look).congr
  intro v
  constructor
  · rintro ⟨i,eq,h⟩
    exact Eq.mpr (congrArg P eq) h
  intro h
  have := pos v.x
  have := fit v.x
  let i : Fin (K^d) := ⟨F v.x-1,by omega⟩
  have eq : F v.x = i.val+1 := by dsimp [i]; omega
  exact ⟨i,eq,Eq.mp (congrArg P eq) h⟩

namespace Atlas
variable (a : Atlas u O)

include a in
theorem tag_eq (cat : Catalogue.Ready lab O) (v : Spot u O s j) :
    (O v.x).ell = lab s.i (s.ms.get j) := by
  obtain ⟨_,D,_,⟨ms,atLevel,mem⟩,_,_,eq,_,_,f,ep⟩ := cat.valid v.x
  rw [v.chart.level] at atLevel eq
  have same := Option.some.inj (atLevel.symm.trans s.atLevel)
  cases same
  obtain ⟨k,rfl⟩ := List.get_of_mem mem
  have rel : Equivalent (model (O v.x)) (s.ms.get k) := ⟨f,ep⟩
  have kj := a.rig s k j (rel.symm.trans (v.chart.model_eq (a.pos v.x)))
  subst k
  exact eq

include a in
theorem uniform (cat : Catalogue.Ready lab O) (v w : Spot u O s j) :
    (O v.x).label (ceilLog K) = (O w.x).label (ceilLog K) := by
  have eq := ((v.chart.model_eq (a.pos v.x)).trans (w.chart.model_eq (a.pos w.x)).symm).degree
    (cat.valid _).1 (cat.valid _).1
  rw [Orbit.label,Orbit.label,eq,a.tag_eq cat v,a.tag_eq cat w]

include a in
theorem orders (input : Series.ProductInput) (size : xs.length ≤ K^d)
    (len : ∀ w ∈ xs, w.length ≤ limit K c)
    (attr : ∀ x, Earlier.Attribute (O x).P ((O x).image S) xs (F x))
    (cap : ∀ x, F x ≤ K^10) :
    ReadsValue u O F (orderCost p h c d+1) :=
  complete (fun x => (attr x).pos) cap (fun i s j =>
    a.t.attribute (a.dec s j) input size len attr i)

end Atlas

end

section
open SWP.Schedule (Step Model)
open SWP.RootCitations (Parameters Inputs)
open SWP.Earlier (Orbit Lcm Induced)
open SWP.RootWords (limit limit_mono)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r c d e : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {F D : Fin r → Nat} {lab : Nat → Model → Nat}

/-! ## Tests of the least common multiples over all strict predecessors -/

theorem short_schedule (big : 2 ≤ K) (len : steps.length = 3*DyadicCalendar.rounds K) :
    steps.length ≤ K^6 := by
  have factor : 30 ≤ K^5 := Nat.le_trans (by decide) (Nat.pow_le_pow_left big _)
  have one : ceilLog K ≤ K := DyadicCalendar.ceilLog_le.mpr (Growth.le_two_pow K)
  rw [show (6:Nat) = 5+1 from rfl,Nat.pow_succ]
  exact Nat.le_trans (RootWords.steps_le len) (Nat.mul_le_mul factor one)

def probeCost (p : Parameters) (h R c : Nat) := readCost p h (detectPower p h R (2*c))
def tagCost (p : Parameters) (h R c e : Nat) := probeCost p h R c + 6 + 4 + e + 1

theorem tag_depth (big : 2 ≤ K) (c e : Nat) :
    c*sq K + ceilLog K*6 + 4 + ceilLog K*e + 1 ≤ (c+6+4+e+1)*sq K := by
  have pos := sq_pos big
  have s := log_sq big
  have t := Nat.mul_le_mul_right e s
  rw [Nat.mul_comm (sq K)] at t
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem Atlas.induced (a : Atlas u O) (inp : Inputs p) (cat : Earlier.Catalogue O)
    (len : steps.length = 3*DyadicCalendar.rounds K)
    (bad : ∀ i : Fin (K^e), Reads u O c (fun x => ¬F x ∣ i.val+1))
    (val : ∀ x, Lcm (Induced O F x) (D x)) (cap : ∀ x, D x ≤ K^e) :
    ReadsValue u O D (tagCost p h R c e + 1) := by
  apply complete (fun x => (val x).pos) cap
  intro i s j
  have test := detectors inp u a.rig cat len F (M:=K^e) (depth_limit K c)
    (fun l i k => OrderAttr.Signal.cost (bad i l k) (limit_mono (by unfold operand; omega) _))
    (Nat.le_of_lt s.lt)
  have few := Nat.le_trans (Nat.le_of_lt s.lt) (short_schedule u.big len)
  have num := RecordRead.tag_number test (a.t.see (a.dec s j) _)
    (fun v => v.chart.level) (OrderAttr.log_size few)
      (OrderAttr.log_size (Nat.le_refl _)) val i
  exact scan num (limit_mono (by unfold tagCost probeCost; omega) _) (tag_depth u.big _ _)

theorem Atlas.first (a : Atlas u O) (inp : Inputs p) (cat : Catalogue.Ready lab O)
    (len : steps.length = 3*DyadicCalendar.rounds K)
    (val : ∀ x, Lcm (Induced O (fun y => (O y).label (ceilLog K)) x) (D x))
    (cap : ∀ x, D x ≤ K^e) :
    ReadsValue u O D (tagCost p h R 1 e + 1) := by
  apply a.induced inp cat.covers len _ val cap
  intro i s j
  let test := fun x => ¬(O x).label (ceilLog K) ∣ i.val+1
  apply (Scan.constant u O s j (∃ v : Spot u O s j, test v.x)).congr
  intro v
  constructor
  · rintro ⟨w,hw⟩
    change test v.x
    unfold test
    rw [a.uniform cat v w]
    exact hw
  exact fun h => ⟨v,h⟩

theorem Atlas.second (a : Atlas u O) (inp : Inputs p) (cat : Catalogue.Ready lab O)
    (len : steps.length = 3*DyadicCalendar.rounds K)
    (read : ReadsValue u O F c) (pos : ∀ x, 0 < F x) (few : ∀ x, F x ≤ K^10)
    (val : ∀ x, Lcm (Induced O F x) (D x)) (cap : ∀ x, D x ≤ K^10) :
    ReadsValue u O D (tagCost p h R (c+1+1+10+2) 10 + 1) :=
  a.induced inp cat.covers len (fun i => read.onValues pos few (fun m => ¬m ∣ i.val+1)) val cap

end

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters Inputs)
open SWP.Earlier (Orbit)
open SWP.RootWords (limit)
open SWP.RootCompact (firstPower)
open SWP.RootSearch (samplePower)
open SWP.ExtraCalls (Keys)
open SWP.RootModels (Index)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r c d e f C Q w P Δ : Nat} {G : FinGroup n} {p : Parameters}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {u : System p K h R G S steps} {s : Stage steps} {j : s.Index} {gen : Fin 2 → Fin n}
  {M : Index K C O} {J : Keys O Q}

/-! ## Tests of the actual grouped keys for the two searches -/

def keyRate (c d e : Nat) := c+d+1+e+1

theorem Atlas.grouped (a : Atlas u O) {lab} (cat : Catalogue.Ready lab O)
    {xs D E F f₁ f₂ t₁ t₂}
    (data : TwoLeaves.Data J S (ceilLog K) (K^firstPower C) (K^10) xs D E F f₁ f₂ t₁ t₂)
    (dep : RootCompact.Depends M J D E F)
    (first : ReadsValue u O D c) (second : ReadsValue u O E d) (attr : ReadsValue u O F e) :
    ReadsKeys u J (keyRate c d e) := by
  intro k s j
  by_cases hit : ∃ v : Spot u O s j, J.key v.x = k
  · obtain ⟨w,rfl⟩ := hit
    have raw := ((first (D w.x) s j).both (second (E w.x) s j)).both (attr (F w.x) s j)
    apply raw.congr
    intro v
    constructor
    · rintro ⟨⟨hd,he⟩,hf⟩
      have number := (M.same v.x w.x).mpr ((v.chart.model_eq (a.pos v.x)).trans
        (w.chart.model_eq (a.pos w.x)).symm)
      exact dep _ _ (v.chart.level.trans w.chart.level.symm) number (a.uniform cat v w)
        hd he hf
    intro eq
    exact ⟨⟨(data.first.given v.x).symm.trans ((congrArg t₁ eq).trans (data.first.given w.x)),
      (data.second.given v.x).symm.trans ((congrArg t₂ eq).trans (data.second.given w.x))⟩,
      (data.second.value v.x).symm.trans ((congrArg f₂ eq).trans (data.second.value w.x))⟩
  exact ((Scan.constant u O s j False).mono (by unfold keyRate; omega)).congr
    (fun v => ⟨False.elim,fun e => hit ⟨v,e⟩⟩)

def baseRate (p : Parameters) (h R C w : Nat) :=
  let e := orderCost p h w (samplePower C h)+1
  keyRate (tagCost p h R 1 (firstPower C)+1) (tagCost p h R (e+1+1+10+2) 10+1) e

theorem baseKeys (inp : Inputs p) (x : RootSearch.Data K C h w P Δ G gen steps)
    {u : System p K h R G x.lettersAt steps} (a : Atlas u x.O)
    (len : steps.length = 3*DyadicCalendar.rounds K) :
    ReadsKeys u x.J (baseRate p h R C w) := by
  obtain ⟨xs,D,E,F,f₁,f₂,data,dep,cap,size,length⟩ := x.samples
  have attr := a.orders External.generalized_palfy_wolf size length data.tags.attr cap
  have first := a.first inp x.catalogue len data.tags.first data.types
  have second := a.second inp x.catalogue len attr (fun i => (data.tags.attr i).pos)
    cap data.tags.second data.orders
  exact a.grouped x.catalogue data dep first second attr

end

end SWP.RootLevel
