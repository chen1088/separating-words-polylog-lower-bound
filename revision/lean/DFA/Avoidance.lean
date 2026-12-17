import DFA.Recurrence
import DFA.RowLayout

/-!
# Isolating a request among other columns
-/

/-! One request on the recurring branch. The corrections cost a
bounded number of layers independently of the number of offsets. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

def Left (D : Band r c h m) (W U : D.Result) (B : ℕ → D.Result)
    (F : ℕ → ℕ) (p M N l P : ℕ) :=
  ∀ i (Q : ℕ → Space (D.G i) h), timed (D.spin i^l) (fun t =>
    row (D.spin i) p ((D.spin i^M) (U i))
      (layout F N (fun j => (D.spin i^(p*F j+M)) (B j i))) (Q t)) P=W i

def side (D : Band r c h m) (F : ℕ → ℕ) (p N : ℕ) (Z : D.Result) (j : ℕ) : D.Result :=
  fun i => flank F p h N (D.constant D.v i) (Z i) j

lemma See.side (z : D.See a Z) (F : ℕ → ℕ) (p N j : ℕ) :
    D.See (a+1) (D.side F p N Z j) := by
  by_cases eq : j=N
  · have q : D.side F p N Z j=Z⁻¹ := by funext i; simp [Band.side,flank,eq]
    rw [q]
    exact z.inv.mono (by omega)
  let e := p*(F j/h)
  have q : D.side F p N Z j=(D.constant D.v)^e := by
    funext i
    simp [Band.side,flank,eq,e]
  rw [q]
  exact (((See.const (D:=D) D.known).pow _).mono (by omega))

def front (D : Band r c h m) (F : ℕ → ℕ) (p M N : ℕ) (Z : D.Result) :=
  D.undo M (1*(D.side F p N Z 0)⁻¹)

def behind (D : Band r c h m) (F : ℕ → ℕ) (p M N : ℕ) (Z : D.Result)
    (B : ℕ → D.Value) (j : ℕ) :=
  D.undo (p*F j+M)
    (D.side F p N Z j * D.constant (B j) * (D.side F p N Z (j+1))⁻¹)

lemma front_known (z : D.See (a+6) Z) :
    D.See (a+12) (D.front F p M N Z) :=
  (((See.one (D:=D) (a:=0)).mul (z.side F p N 0).inv).undo M).mono (by omega)

lemma behind_known (z : D.See (a+6) Z) (B : ℕ → D.Value)
    (cheap : ∀ j, Cost (Set.range D.A) 1 (B j)) (j : ℕ) :
    D.See (a+12) (D.behind F p M N Z B j) := by
  have b : Cheap D.A r 0 (B j) := .of_cost (cheap j) ⟨by simp⟩
  exact ((((z.side F p N j).mul (See.const b)).mul (z.side F p N (j+1)).inv).undo _).mono
    (by omega)

theorem See.left [Fact Linear.TwoClasses] {u : ℕ} (w : D.See a W) (recurs : Splitting.Returns F h u) (hp : h.Coprime P)
    (mp : m.Coprime P) (room : pulseCount r c*(u*m)≤N) (p M l : ℕ) :
    ∃ U B, D.See (a+12) U ∧ (∀ j, D.See (a+12) (B j)) ∧ D.Left W U B F p M N l P := by
  obtain ⟨Z,z,e⟩ := w.root hp mp l
  obtain ⟨B,cheap,hb⟩ := D.ctx.gaps recurs D.live D.kills room
  refine ⟨D.front F p M N Z,D.behind F p M N Z B,front_known z,behind_known z B cheap,?_⟩
  intro i Q
  apply Eq.trans _ (e i)
  apply timed_congr
  intro t _
  simp only [layout_value,front,behind,undo_at,Pi.mul_apply,Pi.inv_apply,Pi.one_apply]
  exact plug (D.spin i) (D.returns i) (Z i) (Q t) 1 p (fun j => D.constant (B j) i)
    (fun U => by rw [mul_one]; exact hb i U)

end
end DFA.Uniform.Band

/-! A singleton request can be isolated by equality tests. At a
wrong coordinate an accepted value would commute with the entire
dictionary, so it is already trivial. -/
namespace DFA.Uniform
noncomputable section
open Classical Rows Sampling Bounds Selector
variable {H X : Type} [Group H] [Fintype H] [IsSimpleGroup H] {h : ℕ}
  {F : Space H h → Space H h} {v u : Fin h}

def succeeds (F : Space H h → Space H h) (v : Fin h) (z : H)
    (Y : X → H) (u : Fin h) :=
  ∀ w : {w : Fin h // w≠v}, ∀ x,
    F (single v z * single w.val (Y x)) u = F (single v z) u * F (single w.val (Y x)) u

omit [Fintype H] [IsSimpleGroup H] in
lemma at_source (locality : Local F) (v : Fin h) (z : H) (Y : X → H) :
    succeeds F v z Y v := by
  intro w x
  rw [locality.2,locality.read]

lemma at_rival (locality : Local F) (ne : u≠v) (z : H) (Y : X → H)
    (all : Function.Surjective Y) (nonab : Nonabelian H) (h : succeeds F v z Y u) :
    F (single v z) u=1 := by
  apply Phases.faithful_conjugation nonab
  apply MulEquiv.ext
  intro g
  obtain ⟨x,rfl⟩ := all g
  have q := h ⟨u,ne⟩ x
  change F (single v z * single u (Y x)) u = F (single v z) u * F (single u (Y x)) u at q
  rw [disjoint ne.symm,locality.2,locality.read] at q
  rw [MulAut.conj_apply,←q,mul_assoc,mul_inv_cancel,mul_one,map_one,MulAut.one_apply]

abbrev PairIndex (X : Type) (h : ℕ) := (Fin h × X) × Option (Fin h × X)

def probeAt (Y : X → H) (a : PairIndex X h) : Space H h :=
  single a.1.1 (Y a.1.2) * (match a.2 with
    | none => 1
    | some (j,x) => single j (Y x))

omit [Fintype H] [IsSimpleGroup H] in
lemma probe_one (Y : X → H) (v : Fin h) (x : X) :
    probeAt Y ((v,x),none)=single v (Y x) := mul_one _

omit [Fintype H] [IsSimpleGroup H] in
lemma probe_two (Y : X → H) (v w : Fin h) (x y : X) :
    probeAt Y ((v,x),some (w,y))=single v (Y x)*single w (Y y) := rfl

lemma pair_width {r c : ℕ} [Fintype X] (s : h≤2^r) (k : Upper r c (Fintype.card X)) :
    Upper r (2*c+3) (Fintype.card (PairIndex X h)) := by
  have a := (Upper.initial s).mul k
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact (a.mul a.plus).mono (by omega)

end
end DFA.Uniform

/-! No decomposition into model-specific factors is required.
The same signed word isolates one coordinate of an arbitrary response
on a public letter from a complete list. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Rows
variable {h : ℕ} {u : I → Fin h} {F : ∀ i, Space (G i) h → Space (G i) h}

def experiment (A : X → ∀ i, G i) (u : I → Fin h)
    (F : ∀ i, Space (G i) h → Space (G i) h) (j : PairIndex X h) (i : I) :=
  F i (probeAt (atInput A i) j) (u i)

def signal (F : ∀ i, Space (G i) h → Space (G i) h) (u : I → Fin h)
    (v : Fin h) (z : ∀ i, G i) (i : I) := F i (single v (z i)) (u i)

def isolateFee (c : ℕ) := 2+charge (2*c+3) (0+c+1)

theorem Context.isolate [Fact Linear.TwoClasses] (ctx : Context A r c) (small : h≤2^r)
    (u : I → Fin h) (loc : ∀ i, Local (F i)) (v : Fin h) (x : X) :
    Cheap (experiment A u F) r (isolateFee c) (fun i => single v (A x i) (u i)) := by
  let B := experiment A u F
  have control : Context B r (2*c+3) := by
    refine ⟨pair_width small ctx.width,ctx.size,ctx.nonab,?_⟩
    intro i g _
    obtain ⟨y,rfl⟩ := ctx.all i (Set.mem_univ g)
    refine ⟨((u i,y),none),?_⟩
    change F i (probeAt _ _) (u i)=_
    rw [probe_one,(loc i).read]
  have k (w : Fin h) (y : X) : Cheap B r 0 (signal F u w (A y)) := by
    have eq : signal F u w (A y)=B ((w,y),none) := by
      funext i
      simp only [B,signal,experiment,probe_one,atInput]
    rw [eq]
    exact .letter _
  let Good (i : I) := succeeds (F i) v (A x i) (atInput A i) (u i)
  have test : Shallow B r 2 (0+c+1) Good := by
    have cap : Upper r 1 (Fintype.card {w : Fin h // w≠v}) :=
      Upper.initial ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans small))
    apply Shallow.every cap
    intro w
    apply Shallow.every ctx.width
    intro y
    exact (Cheap.letter (A:=B) ((v,x),some (w.val,y))).eqTest ((k v x).mul (k w.val y))
  have run := control.fire ((k v x).mono (show 0≤2 by decide)) test
  have eq : granted Good (signal F u v (A x))=(fun i => single v (A x i) (u i)) := by
    funext i
    by_cases yes : u i=v
    · have g : Good i := by
        unfold Good
        rw [yes]
        exact at_source (loc i) _ _ _
      simp only [granted,if_pos g,signal,yes,(loc i).read,at_self]
    rw [granted,at_other (Ne.symm yes)]
    split
    · exact at_rival (loc i) yes _ (atInput A i) (fun z => ctx.all i (Set.mem_univ z))
        (ctx.nonab i) (by assumption)
    rfl
  rwa [eq] at run

end
end DFA.Uniform

/-! Tables indexed by a public input, an arbitrary hidden response,
and a phase. All admissible questions are computed on public inputs. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

variable (D)

abbrev Cell := Σ i : D.I, Hidden (D.G i) h × Fin h
abbrev Field (k : D.Cell) := D.G k.1
abbrev Table := ∀ k, D.Field k
abbrev Legal (a : ℕ) := {q : D.Result // D.See a q}

def showTo : D.Result →* D.Table where
  toFun w k := w k.1 k.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

def view (i : D.I) (R : Hidden (D.G i) h) : D.Table →* Space (D.G i) h where
  toFun w j := w ⟨i,R,j⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def reply (a : ℕ) (q : D.Legal a) (k : D.Cell) :=
  normalize k.2.1.val (q.val k.1) k.2.2

def slide (t : ℕ) : D.Table →* D.Table where
  toFun w k := (D.spin k.1^t) (D.view k.1 k.2.1 w) k.2.2
  map_one' := by funext k; simp
  map_mul' _ _ := by funext k; simp

def unitAt (j : Fin h) (x : D.Value) : D.Result := fun i => single j (x i)

lemma view_show (i : D.I) (R : Hidden (D.G i) h) (W : D.Result) :
    D.view i R (D.showTo W) = W i := rfl

lemma view_reply (i : D.I) (R : Hidden (D.G i) h) (q : D.Legal a) :
    D.view i R (D.reply a q) = normalize R.val (q.val i) := rfl

lemma view_slide (i : D.I) (R : Hidden (D.G i) h) (t : ℕ) (w : D.Table) :
    D.view i R (D.slide t w) = (D.spin i^t) (D.view i R w) := rfl

lemma slide_undo (t : ℕ) (W : D.Result) :
    D.slide t (D.showTo (D.undo t W))=D.showTo W := by
  funext k
  exact congrFun (D.undo_at W t k.1) k.2.2

lemma field_exponent : Kills D.Table m := by
  intro w
  funext k
  rw [Pi.pow_apply,D.kills k.1,Pi.one_apply]

variable {D}

lemma See.unitAt {z : D.Value} (ok : Cheap D.A r a z) (j : Fin h) :
    D.See a (D.unitAt j z) := by
  intro l
  by_cases e : l=j
  · simpa only [Band.unitAt,e,at_self] using ok
  have q : (fun i => D.unitAt j z i l)=1 := by funext i; exact at_other (Ne.symm e) _
  rw [q]
  exact Cheap.one

end
end DFA.Uniform.Band

/-! Adjoin a public value as one extra letter. The symbols
appearing in a signed singleton computation are all legal questions. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

variable (D) (z : D.Value)

def enlarged : Option D.X → D.Value
  | .none => z
  | .some x => D.A x

lemma complete : Context (D.enlarged z) r (c+1) := by
  refine ⟨?_,D.ctx.size,D.ctx.nonab,?_⟩
  · rw [Fintype.card_option]
    exact D.ctx.width.plus
  intro i g hg
  obtain ⟨x,hx⟩ := D.ctx.all i hg
  exact ⟨some x,hx⟩

lemma public_letter (ok : Cheap D.A r a z) (x : Option D.X) :
    Cheap D.A r a (D.enlarged z x) := by
  cases x with
  | none => exact ok
  | some x => exact (Cheap.letter x).mono (Nat.zero_le _)

def question (p : PairIndex (Option D.X) h) : D.Result :=
  fun i => probeAt (atInput (D.enlarged z) i) p

lemma admissible (ok : Cheap D.A r a z) (p : PairIndex (Option D.X) h) :
    D.See (a+1) (D.question z p) := by
  rcases p with ⟨⟨u,x⟩,_|⟨v,y⟩⟩
  · have e : D.question z ((u,x),none)=D.unitAt u (D.enlarged z x) := by
      funext i
      exact probe_one _ _ _
    rw [e]
    exact (See.unitAt (D.public_letter z ok x) u).mono (Nat.le_succ _)
  exact ((See.unitAt (D.public_letter z ok x) u).mul
    (See.unitAt (D.public_letter z ok y) v)).mono (by omega)

def probeFee (r c : ℕ) := allowance r (isolateFee (c+1))

theorem expose [Fact Linear.TwoClasses] (ok : Cheap D.A r a z) (v : Fin h) (cap : a+1≤b) :
    Cost (Set.range (D.reply b)) (probeFee r c) (D.showTo (D.unitAt v z)) := by
  let p := fun k : D.Cell => k.1
  let u := fun k : D.Cell => k.2.2
  let F := fun k : D.Cell => normalize k.2.1.val
  have yes := ((D.complete z).along p).isolate (F:=F) D.per u
    (fun k => k.2.1.property) v none
  apply yes.cost.mono
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨D.question z j,(D.admissible z ok j).mono cap⟩,rfl⟩

end
end DFA.Uniform.Band

/-! Recovering the entire public column in signed ratios of
responses. The number of legal questions never appears in the cost. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}
open Finset

lemma partial_column [Fact Linear.TwoClasses] (w : D.See a W) (cap : a+1≤b) (s : Finset (Fin h)) :
    Cost (Set.range (D.reply b)) (s.card*probeFee r c)
      (D.showTo (fun i j => if j∈s then W i j else 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [not_mem_empty,↓reduceIte]
    exact Cost.one _ _
  | @insert j s nj ih =>
    have e : (fun (i : D.I) (t : Fin h) => if t∈insert j s then W i t else 1) =
        D.unitAt j (fun i => W i j)*(fun i t => if t∈s then W i t else 1) := by
      funext i t
      by_cases k : j=t
      · subst t
        simp [unitAt,at_self,nj]
      simp [unitAt,at_other k,Ne.symm k]
    rw [e,map_mul,card_insert_of_not_mem nj,Nat.succ_mul,Nat.add_comm]
    exact (D.expose _ (w j) j cap).mul ih

def directFee (h r c : ℕ) := h*probeFee r c

theorem See.direct [Fact Linear.TwoClasses] (w : D.See a W) (cap : a+1≤b) :
    Cost (Set.range (D.reply b)) (directFee h r c) (D.showTo W) := by
  simpa only [card_univ,Fintype.card_fin,mem_univ,↓reduceIte,directFee] using
    partial_column w cap univ

def Pool (D : Band r c h m) (b : ℕ) := Set.range (D.reply b)

def public (D : Band r c h m) (x : D.X) : D.Table :=
  D.showTo (D.constant (D.A x))

lemma public_context (D : Band r c h m) : Context D.public r c :=
  D.ctx.along (fun k : D.Cell => k.1)

lemma window [Fact Linear.TwoClasses] (D : Band r c h m) (cap : 4≤b) (x : D.X) (t : ℕ) :
    Cost (D.Pool b) (directFee h r c) (D.public x) ∧
    Cost (D.Pool b) (directFee h r c) (D.showTo (D.undo t (D.constant (D.A x)))) := by
  have k := See.const (D:=D) (Cheap.letter (r:=r) (A:=D.A) x)
  exact ⟨k.direct (by omega),(k.undo _).direct (by omega)⟩

end
end DFA.Uniform.Band

/-! Lift one block of h row questions to a single group letter.
The index of a letter is a public list of legal questions. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}
open Inverting
variable (D)

abbrev Block (b : ℕ) := ℕ → D.Legal b

def idle (b : ℕ) : D.Legal b := ⟨1,See.one⟩
def defaultBlock (b : ℕ) : D.Block b := fun _ => D.idle b
def shifted (l : ℕ) : D.Result := (D.constant D.v)^l

def beforeRow (l t : ℕ) (k : D.Cell) : D.Field k :=
  Schedule.initial (D.spin k.1 ^ l) (k.2.1.val 1) t k.2.2

def lifted (b l : ℕ) (q : D.Block b) (k : D.Cell) : D.Field k :=
  (timed (D.spin k.1 ^ l) (fun j => k.2.1.val ((q j).val k.1)) h *
    D.shifted l k.1) k.2.2

lemma view_lifted (q : D.Block b) (i : D.I) (R : Hidden (D.G i) h) :
    D.view i R (D.lifted b l q) =
      timed (D.spin i ^ l) (fun j => R.val ((q j).val i)) h * D.shifted l i := rfl

lemma shifted_period (i : D.I) (l : ℕ) :
    (D.spin i ^ l)^h = MulAut.conj (D.shifted l i) := by
  rw [stride (D.returns i),shifted,Pi.pow_apply]

lemma neutral (b l : ℕ) :
    D.lifted b l (D.defaultBlock b)=D.beforeRow l h*D.showTo (D.shifted l) := rfl

def changeOne (t : ℕ) (q : D.Legal b) : D.Block b :=
  fun j => if j=t then q else D.idle b

def probeMap (l t : ℕ) := (MulAut.conj (D.beforeRow l t)).toMonoidHom.comp (D.slide (l*t))

lemma changed (l : ℕ) (t : Fin h) (q : D.Legal b) :
    D.lifted b l (D.changeOne t.val q)*(D.lifted b l (D.defaultBlock b))⁻¹ =
      D.probeMap l t.val (D.reply b q) := by
  funext k
  let i := k.1
  let R := k.2.1
  let s := D.spin i ^ l
  let g := R.val 1
  let u := R.val (q.val i)
  have eq : (fun j => R.val ((D.changeOne t.val q j).val i))=Schedule.pulse g u t.val := by
    funext j
    unfold changeOne Schedule.pulse
    split <;> rfl
  have yes := lifted_pulse s g u (D.shifted l i) t.isLt
  change (timed s (fun j => R.val ((D.changeOne t.val q j).val i)) h * D.shifted l i) k.2.2 *
    ((Schedule.initial s g h * D.shifted l i) k.2.2)⁻¹ = _
  rw [eq,← Pi.inv_apply,← Pi.mul_apply,yes]
  change _ = MulAut.conj (Schedule.initial s g t.val) ((D.spin i^(l*t.val)) (u*g⁻¹)) k.2.2
  rw [pow_mul]

end
end DFA.Uniform.Band
