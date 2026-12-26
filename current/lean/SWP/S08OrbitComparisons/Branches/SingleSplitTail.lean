import SWP.S08OrbitComparisons.Branches.SingleSplitSpell

/-! # Realizing a whole signed program while keeping the shared tests -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World)
open SWP.EdgeRead (target frame)
open SWP.LocalActions (ActsBy)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h l m n p q r s t u v B H L M N Q R : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {Ω : Type} {X : Ω → World b c T Y z₀} {V : World b c T Y z₀}
  {i j : Fin V.d} {g : Fin V.n} {z : Fin m} {D : Fin r → Fin c} {S : Ω → Fin q → Fin m}
variable {A : Directory X D B} {F : Ω → Fin b} {Z : Ω → Fin a}
variable {l₀ o₀ : Fin c} {χ : Ω → Fin B → Fin p → Fin a} {f₀ : Ω → Fin m} {U : Ω → Fin q → Fin m}
  {ok : Ω → Prop} {idx : Fin a → Fin q}
variable {base : Fin N → Ω → Fin m}
open SWP.Earlier (Orbit Catalogue)
open SWP.Schedule (Step)
open SWP.Section (NormalIn)
open SWP.CosetWords (Whole)
open SWP.WordMerge (copies)
open SWP.ExtraCalls (Keys Variant)
open SWP.TwoLeaves (Ordinary Active Rest Closed)
open SWP.LastTree (Response Top Solution)
open SWP.Prepare (Presents Tuple)
variable {steps : List Step} {O : Fin s → Orbit G steps} {o : Orbit G steps} {Z₀ : Keys O u}
  {fam : Fin u → Prop} {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m}
  {want : ∀ x, Fin (O x).m} {x₀ : Fin s} {g₀ g₁ : Fin n} {W : Fin l → Fin n} {U₀ : Dictionary 2 l}
  {H₀ : Fin n → Prop} {P V₀ P₂ V₂ : PositiveWord l}
open SWP.AtRows (Executes projection reads answer tail Layout)
open SWP.Interval (move power)
open SWP.Prepare (changeAt atTime)
open SWP.Boundary (Stops)
variable {on : Fin s → Prop} {w : PositiveWord c} {st : Stops w} {U₁ : Dictionary l c}
  {E : Dictionary l q} {idx₀ : Fin q → Fin (w.length+1)} {r₀ : SignedWord q}

theorem play (normal : NormalIn G Whole H₀)
    (legal : ∀ t ∈ r₀, Offered O on W H₀ V₀ H (E t.1)) (i : Int) :
    ∃ P, Keeps G W H₀ P (copies V₀ (r₀.length*H)) ∧
      Executes O on W V₀ i (r₀.length*H) P (fun x => reads (O x) W V₀ E r₀) := by
  induction r₀ generalizing i with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨_,unchanged normal _ _,AtRows.idle O on W V₀ i 0⟩
  | cons t w ih =>
    obtain ⟨x,y⟩ := t
    obtain ⟨P,m,a⟩ := (legal (x,y) (.head _)).emit normal i y
    obtain ⟨Q,n,b⟩ := ih (fun t e => legal t (.tail _ e)) (move i H)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,Prepare.block]
    exact ⟨_,m.join n normal,a.join b⟩

/-- Start the signed program after an arbitrary number of identical
copies. Each output is still measured at the start of the full tour. -/
theorem signedAt (offset : Nat) (normal : NormalIn G Whole H₀)
    (legal : ∀ t ∈ r₀, Offered O on W H₀ V₀ H (E t.1)) (le : r₀.length*H ≤ M) :
    ∃ P, ExtraCalls.Balanced P (copies V₀ M) ∧ Keeps G W H₀ P (copies V₀ M) ∧
      ∀ x, on x → conjugate (O x).A ((O x).ψ (evalPositive G W (copies V₀ offset)))
        (projection (O x) W (copies V₀ M) P) = reads (O x) W V₀ E r₀ := by
  obtain ⟨u,e⟩ := SWP.gap le
  obtain ⟨P,m,a⟩ := play normal legal (Int.ofNat offset)
  have b := a.join (AtRows.idle O on W V₀ _ u)
  rw [← e]
  refine ⟨_,b.1,?_,?_⟩
  · rw [Prepare.block]
    exact m.join (unchanged normal _ _) normal
  intro x hx
  have t := b.2 x hx
  dsimp only at t
  rw [changeAt,atTime,power,(O x).node.action.conj,(O x).A.mul_one] at t
  rw [Prepare.value]
  exact t

def ref (U : Dictionary l c) (V : PositiveWord l) (w : PositiveWord c) (M) :=
  copies (tail U V w) M

theorem realizeAt (offset : Nat) (normal : NormalIn G Whole H₀) (layout : Layout U₁ V₀ st)
    (idx : Fin q → Fin (w.length+1))
    (valid : ∀ t ∈ r₀, Offered O on W H₀ V₀ H (E t.1)) (le : r₀.length*H ≤ M) :
    ∃ P, ExtraCalls.Balanced P (ref U₁ V₀ w M) ∧ Keeps G W H₀ P (ref U₁ V₀ w M) ∧
      ∀ x, on x → conjugate (O x).A ((O x).ψ (evalPositive G W (ref U₁ V₀ w offset)))
        (projection (O x) W (ref U₁ V₀ w M) P) =
        answer (O x) W U₁ V₀ st idx E r₀ := by
  let X := fun j => layout.put (idx j) (E j)
  have ok : ∀ t ∈ r₀, Offered O on W H₀ (tail U₁ V₀ w) H (X t.1) :=
    fun t h => (valid t h).put normal layout _
  obtain ⟨P,b,m,h⟩ := signedAt offset normal ok le
  exact ⟨P,b,m,fun x hx => (h x hx).trans (AtRows.same (O x).A (fun j =>
    layout.projected (O x) W (idx j) (E j)) r₀)⟩

/-! ## Deriving the correction from the actual ordinary child -/

theorem action {v : Tuple o} (p : Presents o v (o.ψ g₀)) (i) :
    ActsBy o.node.F o.node.σ o.node.T i g₀ (v i) := by
  obtain ⟨g,u,e,f⟩ := p
  have h : o.ψ (G.mul g₀ (G.inv g)) = o.A.one := by
    rw [o.node.action.map_mul,o.node.action.inv,e,o.A.mul_inv]
  have z := (OrbitTests.action_kernel o.node.coord o.node.wreath o.node.law _).mp
    ((o.node.kernel _).mp h)
  have a : ActsBy o.node.F o.node.σ o.node.T i (G.mul g₀ (G.inv g)) o.node.T.one :=
    ⟨z.1 i,fun t => (z.2 i t).trans (conjugate_one _ _).symm⟩
  have b : ActsBy o.node.F o.node.σ o.node.T i g (v i) :=
    ⟨o.node.inside u _,fun t => by rw [← f];exact o.node.inner u _ _⟩
  have d := a.mul o.node.wreath b
  rw [G.mul_assoc,G.inv_mul,G.mul_one,o.node.T.one_mul] at d
  exact d

def quotient (G : FinGroup n) (g h) := G.mul (G.inv g) h

theorem quotient_eq (G : FinGroup n) (g h) :
    conjugate G (G.inv g) (G.inv (G.mul g (G.inv h))) = quotient G g h := by
  rw [conjugate,inv_mul_rev,inv_inv,inv_inv,G.mul_assoc,G.mul_assoc,G.inv_mul,G.mul_one]
  rfl

theorem correct {v : Tuple o} (p : Presents o v (o.ψ (G.mul g₀ (G.inv g₁)))) :
    ∃ u, Presents o u (o.ψ (quotient G g₀ g₁)) ∧
      ∀ i, ActsBy o.node.F o.node.σ o.node.T i (quotient G g₀ g₁) (u i) := by
  have a := TempLabels.transported p.inv (G.inv g₀)
  rw [← o.node.action.inv,← o.node.action.conj,quotient_eq] at a
  exact ⟨_,a,action a⟩

theorem from_child {dir : Bool}
    (cat : Catalogue O) (closed : Closed Z₀ fam) (a : Active Z₀ fam (Z₀.key x₀))
    (p : Response Z₀ (Ordinary Z₀ tag fam cut dir) (side Z₀ fam tag cut dir)
      want (G.mul g₀ (G.inv g₁))) :
    ∃ u, Presents (O x₀) u ((O x₀).ψ (quotient G g₀ g₁)) ∧
      ∀ i, ActsBy (O x₀).node.F (O x₀).node.σ (O x₀).node.T i
        (quotient G g₀ g₁) (u i) := by
  obtain ⟨_,v⟩ := (Prepare.descent cat closed a (fun _ h => h.1) p).1
  exact correct v

def needed (G : FinGroup n) (g z h) := G.mul (G.mul (G.inv g) z) h

def required (o : Orbit G steps) (g : Fin n) (v u : Tuple o) (i) :=
  o.node.T.mul (frame o.node.F o.node.σ (G.inv g) i (v (target o.node.F (G.inv g) i))) (u i)

theorem tail_value {v u : Tuple o} {z : Fin o.m} (w : Presents o v z)
    (c : Presents o u (o.ψ (quotient G g₀ g₁))) :
    Presents o (required o g₀ v u) (needed o.A (o.ψ g₀) z (o.ψ g₁)) := by
  have a := (TempLabels.transported w (G.inv g₀)).mul c
  rw [quotient,o.node.action.map_mul,o.node.action.inv,conjugate,o.A.mul_assoc,
    ← o.A.mul_assoc (o.A.inv _),o.A.inv_mul,o.A.one_mul] at a
  exact a

theorem cancel (G : FinGroup n) (g z h) :
    G.mul (G.mul g (needed G g z h)) (G.inv h) = z := by
  rw [needed,← G.mul_assoc,← G.mul_assoc,G.mul_inv,G.one_mul,
    G.mul_assoc,G.mul_inv,G.mul_one]

/-! ## Assembling both sides of the reduced closed family -/

def headVal (G : FinGroup n) (S : Fin l → Fin n) (P V : PositiveWord l) (o : Orbit G steps)
    (z : Fin o.m) :=
  needed o.A (o.ψ (evalPositive G S P)) z (o.ψ (evalPositive G S V))

def Header (W : Fin l → Fin n) (U : Dictionary 2 l) (Z : Keys O u)
    (fam : Fin u → Prop) (tag : Fin u → Nat) (cut : Periods.Test)
    (want : ∀ x, Fin (O x).m) (P V : PositiveWord l) :=
  Variant U P V ∧ Response Z (Ordinary Z tag fam cut false)
    (side Z fam tag cut false) want (ExtraCalls.diff G W P V)

def Tail (W : Fin l → Fin n) (Z : Keys O u) (fam : Fin u → Prop)
    (tag : Fin u → Nat) (cut : Periods.Test) (want : ∀ x, Fin (O x).m)
    (P V Q R : PositiveWord l) :=
  ExtraCalls.Balanced Q R ∧ Keeps G W (shared Z fam) Q R ∧
  (∀ x, branch Z fam tag cut true x → projection (O x) W R Q = headVal G W P V (O x) (want x)) ∧
  ∀ x, branch Z fam tag cut false x → projection (O x) W R Q = (O x).A.one

theorem append (o : Orbit G steps) (W : Fin l → Fin n) (P V Q R) :
    projection o W (V++R) (P++Q) =
      o.A.mul (o.A.mul (o.ψ (evalPositive G W P)) (projection o W R Q))
        (o.A.inv (o.ψ (evalPositive G W V))) := by
  unfold projection ExtraCalls.diff
  rw [word_eval_append,word_eval_append,inv_mul_rev,← G.mul_assoc,G.mul_assoc
    (evalPositive G W P) (evalPositive G W Q),o.node.action.map_mul,o.node.action.map_mul,
    o.node.action.inv]

theorem merge (a : Header W U₀ Z₀ fam tag cut want P V₀)
    (b : Tail W Z₀ fam tag cut want P V₀ P₂ V₂) :
    Variant U₀ (P++P₂) (V₀++V₂) ∧ Response Z₀ (Rest Z₀ fam)
      (Top Z₀ (Rest Z₀ fam)) want (ExtraCalls.diff G W (P++P₂) (V₀++V₂)) := by
  have test := Keeps.join (show Keeps G W (shared Z₀ fam) P V₀ from passes a.2)
    b.2.1 (subgroup _ _)
  refine ⟨Prepare.distinct a.1 b.1,?_,test.1,test.2⟩
  intro x h
  change projection (O x) W (V₀++V₂) (P++P₂) = _
  rw [append]
  cases e : cut.answer (tag (Z₀.key x)) with
  | true =>
    rw [b.2.2.1 x ⟨h,e⟩]
    exact cancel _ _ _ _
  | false =>
    rw [b.2.2.2 x ⟨h,e⟩,(O x).A.mul_one,← (O x).node.action.inv,
      ← (O x).node.action.map_mul]
    exact a.2.selected _ ⟨h,e⟩

theorem single {dir : Bool} (all : ∀ u, Active Z₀ fam u → cut.answer (tag u) = dir)
    (sol : Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut dir) req V₀) :
    Solution W U₀ Z₀ (Rest Z₀ fam) req V₀ := by
  have back (i) (h : Rest Z₀ fam i) : Ordinary Z₀ tag fam cut dir i := ⟨h,all i⟩
  have eq (i) : Top Z₀ (Rest Z₀ fam) i ↔ Top Z₀ (Ordinary Z₀ tag fam cut dir) i :=
    ⟨fun h => ⟨h.1,back _ h.2.1,fun _ a => h.2.2 _ a.1⟩,
      fun h => ⟨h.1,h.2.1.1,fun _ a => h.2.2 _ (back _ a)⟩⟩
  intro j
  obtain ⟨P,v,a⟩ := sol j
  exact ⟨P,v,fun x m => a.selected _ ((eq _).mp m),
    fun x h no => a.rest _ (back _ h) (fun p => no ((eq _).mpr p)),
    fun x i e h => a.auxiliary _ _ e (back _ h)⟩

section
variable {loc : Fin o.node.b → Ω} {label : Fin o.node.b → Fin m → Fin o.node.d} {y₀ : Fin o.m}

/-! ## Relating abstract header tables to actual orbit coordinates -/

def vertex (o : Orbit G steps) (g i) := target o.node.F (G.inv g) i

def atOrigin (A : Directory X D B) (χ : Ω → Fin B → Fin p → Fin a) (ω) :=
  payload A χ ω (X ω).origin

structure Aligned (A : Directory X D B) (χ : Ω → Fin B → Fin p → Fin a)
    (l ref : Fin c) (o : Orbit G steps) (g h : Fin n) (y : Fin o.m)
    (loc : Fin o.node.b → Ω) (label : Fin o.node.b → Fin m → Fin o.node.d) : Prop where
  request : Presents o (fun i => label i (atOrigin A χ (loc i))) y
  same : ∀ i, payload A χ (loc i) (whereAt (X (loc i)) l) =
    atOrigin A χ (loc (vertex o g i))
  frame : ∀ i z, label i (EdgeRead.frame (X (loc i)).act (X (loc i)).spin
      (inv (X (loc i)) l) (X (loc i)).origin z) =
    EdgeRead.frame o.node.F o.node.σ (G.inv g) i (label (vertex o g i) z)
  loop : ∀ i z, label i ((X (loc i)).spin (diff (X (loc i)) l ref) (X (loc i)).origin z) =
    o.node.σ (quotient G g h) i (label i z)

theorem Aligned.correction (a : Aligned A χ l₀ o₀ o g₀ g₁ y₀ loc label)
    (iso : ∀ i, Readout.Iso T o.node.T (label i))
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin (diff (X ω) l₀ o₀) (f₀ ω))
    (base : ControlGate.Based o (o.ψ (quotient G g₀ g₁))) :
    Presents o (fun i => label i (f₀ (loc i))) (o.ψ (quotient G g₀ g₁)) := by
  obtain ⟨u,h⟩ := base
  obtain ⟨v,m,e,t⟩ := h
  refine ⟨v,m,e,fun i => ?_⟩
  have t₀ := action (o:=o) (g₀:=quotient G g₀ g₁) (v:=u) ⟨v,m,e,t⟩ i
  rw [t]
  apply LocalActions.ActsBy.unique o.node.coord.simple t₀
  refine ⟨t₀.1,?_⟩
  intro z
  obtain ⟨b,rfl⟩ := (iso i).1.onto z
  rw [← a.loop,(acts (loc i)).2,(iso i).1.conj]

theorem Aligned.compute (a : Aligned A χ l₀ o₀ o g₀ g₁ y₀ loc label)
    (iso : ∀ i, Readout.Iso T o.node.T (label i))
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin (diff (X ω) l₀ o₀) (f₀ ω))
    (base : ControlGate.Based o (o.ψ (quotient G g₀ g₁))) :
    Presents o (fun i => label i ((X (loc i)).chart.encode (X (loc i)).origin
      (result A χ l₀ f₀ (loc i)))) (needed o.A (o.ψ g₀) y₀ (o.ψ g₁)) := by
  obtain ⟨h,m,e,t⟩ := tail_value a.request (a.correction iso acts base)
  refine ⟨h,m,e,fun i => ?_⟩
  rw [t]
  dsimp only [required]
  rw [value,(iso i).1.map_mul,a.same,a.frame]
  rfl

theorem Aligned.answer (a : Aligned A χ l₀ o₀ o g₀ g₁ y₀ loc label)
    (link : TempLabels.Link T S o W U₁ V₀ st idx₀ E loc label)
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin (diff (X ω) l₀ o₀) (f₀ ω))
    (base : ControlGate.Based o (o.ψ (quotient G g₀ g₁)))
    (run : ∀ ω, evalWord T (S ω) r₀ = (X ω).chart.encode (X ω).origin (result A χ l₀ f₀ ω)) :
    answer o W U₁ V₀ st idx₀ E r₀ = needed o.A (o.ψ g₀) y₀ (o.ψ g₁) :=
  ((link.read r₀ run).equivalent (a.compute link.map acts base)).mpr (fun _ => rfl)

end

section
variable {loc : Fin o.node.b → Ω} {label : Fin o.node.b → Fin m → Fin o.node.d} {y₀ : Fin o.m}
open SWP.LastTree (Family)
open SWP.Earlier (Prior)
variable {P₀s : Dictionary l N}

/-! ## A common reference for the ordinary child headers -/

def Headers (W : Fin l → Fin n) (U : Dictionary 2 l) (Z : Keys O u)
    (fam : Fin u → Prop) (tag : Fin u → Nat) (cut : Periods.Test)
    (req : Fin N → ∀ x, Fin (O x).m) (P : Dictionary l N) (V : PositiveWord l) :=
  ∀ j, Header W U Z fam tag cut (req j) (P j) V

theorem headers {given : Fin M → ∀ x, Fin (O x).m}
    (family : Family Z₀ fam) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut false) given V₀)
    (unit : Prepare.Identity Z₀ (Ordinary Z₀ tag fam cut false) given)
    (control : ∀ j, Prepare.Control Z₀ (Ordinary Z₀ tag fam cut false)
      (side Z₀ fam tag cut false) given (evalPositive G W V₀) H L (req j)) :
    ∃ P, Headers W U₀ Z₀ fam tag cut req P (copies V₀ (Prepare.copiesFor H L)) := by
  have f := family.rest pr
  have sel := side_choice (LastTree.top f.closed f.idx f.cases pr) tag cut false
  apply CosetWords.finite_selection (fun j P =>
    Header W U₀ Z₀ fam tag cut (req j) P (copies V₀ (Prepare.copiesFor H L)))
  exact fun j => Prepare.Control.realize sel (family.child pr) pr sol unit (control j) .left

theorem combine (p : Headers W U₀ Z₀ fam tag cut req P₀s V₀)
    (tails : ∀ j, ∃ Q, Tail W Z₀ fam tag cut (req j) (P₀s j) V₀ Q V₂) :
    Solution W U₀ Z₀ (Rest Z₀ fam) req (V₀++V₂) := by
  intro j
  obtain ⟨Q,t⟩ := tails j
  exact ⟨_,merge (p j) t⟩

end

end SWP.OneSplit
