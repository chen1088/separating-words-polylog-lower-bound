import SWP.S08OrbitComparisons.Branches.SingleSplitTail

/-! # Reading every directory and gated spelling from record columns -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World Model Bank)
open SWP.LocalActions (ActsBy)
open SWP.AltInvert (Dictionary)
variable {a b c d e h k l m n p q r s t u v B C H L M N Q R : Nat} {G : FinGroup n}
  {T : FinGroup m} {Y : Fin a → Fin m} {z₀ x : Fin a} {Ω : Type} {X : Ω → World b c T Y z₀}
  {V : World b c T Y z₀} {j : Fin V.d} {g : Fin V.n} {z : Fin m} {D : Fin r → Fin c}
  {S : Ω → Fin q → Fin m} {J : Fin b → Fin a → Fin q}
variable {A : Directory X D B} {Z : Ω → Fin a} {R₁ : Ω → Fin d → Prop}
variable {l₀ o₀ : Fin c} {χ : Ω → Fin B → Fin p → Fin a} {f₀ : Ω → Fin m} {U : Ω → Fin q → Fin m}
  {idx : Fin a → Fin q}
variable {L₀ : Fin N → Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
  {base : Fin N → Ω → Fin m}
open SWP.Earlier (Orbit Catalogue)
open SWP.Schedule (Step)
open SWP.ExtraCalls (Keys)
open SWP.TwoLeaves (Active Rest Closed)
open SWP.LastTree (Solution)
variable {steps : List Step} {O : Fin s → Orbit G steps} {o : Orbit G steps} {Z₀ : Keys O u}
  {fam : Fin u → Prop} {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m}
  {want : ∀ x, Fin (O x).m} {g₀ g₁ : Fin n} {W : Fin l → Fin n} {U₀ : Dictionary 2 l}
  {P V₀ V₁ P₂ V₂ : PositiveWord l}
open SWP.AtRows (projection answer Layout)
open SWP.Boundary (Stops)
variable {w : PositiveWord c} {st : Stops w} {U₁ : Dictionary l c} {E : Dictionary l q}
  {idx₀ : Fin q → Fin (w.length+1)} {r₀ : SignedWord q}
variable {loc : Fin o.node.b → Ω} {label : Fin o.node.b → Fin m → Fin o.node.d} {y₀ : Fin o.m}
open SWP.TempLabels (height)
variable {P₀s : Dictionary l N}

theorem room (k) : 1+k+1+1+1 ≤ height k := by
  rw [TempLabels.height_eq,Nat.add_comm 1 k,Nat.add_assoc k 1 1,Nat.add_assoc k, Nat.add_assoc k]
  exact Nat.add_le_add (by
    have e := Nat.mul_le_mul_right k (show 1 ≤ 8 from by decide)
    rw [Nat.one_mul] at e
    exact e) (by decide)

theorem shallow (k) : 1+k ≤ height k :=
  Nat.le_trans (Nat.le_add_right (1+k) 3) (room k)

section
variable {own left right : Fin s → Prop} {start : Fin n}

/-! ## Changing the starting reference before a disjoint row -/

def shift (G : FinGroup n) (start g) := conjugate G (G.inv start) g

theorem unshift (G : FinGroup n) (p g) : conjugate G p (shift G p g) = g := by
  rw [shift,← conjugate_mul,G.mul_inv,conjugate_one]

theorem initial (G : FinGroup n) (g) : shift G G.one g = g := by
  rw [shift,inv_one,conjugate_one]

theorem shift_quotient (G : FinGroup n) (p g h) :
    quotient G (shift G p g) (shift G p h) = shift G p (quotient G g h) := by
  rw [quotient,quotient,shift,shift,shift,Constituent.conjugate_inv,conjugate_product]

theorem shift_needed (o : Orbit G steps) (p g h z) :
    needed o.A (o.ψ (shift G p g)) (shift o.A (o.ψ p) z) (o.ψ (shift G p h)) =
      shift o.A (o.ψ p) (needed o.A (o.ψ g) z (o.ψ h)) := by
  rw [needed,needed,shift,shift,shift,shift,o.node.action.conj,o.node.action.conj,
    o.node.action.inv,Constituent.conjugate_inv,conjugate_product,conjugate_product]

theorem shift_based (o : Orbit G steps) (p g h)
    (b : ControlGate.Based o (o.ψ (quotient G g h))) :
    ControlGate.Based o (o.ψ (quotient G (shift G p g) (shift G p h))) := by
  rw [shift_quotient,shift,o.node.action.conj]
  exact b.transport _

theorem Aligned.shifted
    (a : Aligned A χ l₀ o₀ o (shift G start g₀) (shift G start g₁)
      (shift o.A (o.ψ start) y₀) loc label)
    (link : TempLabels.Link T S o W U₁ V₀ st idx₀ E loc label)
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin (diff (X ω) l₀ o₀) (f₀ ω))
    (base : ControlGate.Based o (o.ψ (quotient G g₀ g₁)))
    (run : ∀ ω, evalWord T (S ω) r₀ = (X ω).chart.encode (X ω).origin (result A χ l₀ f₀ ω)) :
    conjugate o.A (o.ψ start) (AtRows.answer o W U₁ V₀ st idx₀ E r₀) =
      needed o.A (o.ψ g₀) y₀ (o.ψ g₁) := by
  rw [a.answer link acts (shift_based o start _ _ base) run,shift_needed,unshift]

/-! ## Joining disjoint pieces with the actual accumulated reference -/

def live (Z : Keys O u) (fam : Fin u → Prop) (x) := Active Z fam (Z.key x)

def observed (o : Orbit G steps) (W : Fin l → Fin n) (start : Fin n) (R P) :=
  conjugate o.A (o.ψ start) (projection o W R P)

theorem sequence (o : Orbit G steps) (W : Fin l → Fin n) (g) (R P V Q) :
    observed o W g (R++V) (P++Q) = o.A.mul (observed o W g R P)
      (observed o W (G.mul g (evalPositive G W R)) V Q) := by
  unfold observed projection
  rw [Prepare.difference,o.node.action.map_mul,o.node.action.conj,conjugate_product,
    o.node.action.map_mul,conjugate_mul]

structure Part (W : Fin l → Fin n) (Z : Keys O u) (fam : Fin u → Prop) (own : Fin s → Prop)
    (start : Fin n) (want : ∀ x, Fin (O x).m) (P V Q R : PositiveWord l) : Prop where
  balanced : ExtraCalls.Balanced Q R
  keeps : Keeps G W (shared Z fam) Q R
  writes : ∀ x, live Z fam x → own x →
    observed (O x) W start R Q = headVal G W P V (O x) (want x)
  quiet : ∀ x, live Z fam x → ¬ own x → observed (O x) W start R Q = (O x).A.one

structure Partition (own left right : Fin s → Prop) : Prop where
  hit : ∀ x, own x → (left x ∧ ¬ right x) ∨ (¬ left x ∧ right x)
  miss : ∀ x, ¬ own x → ¬ left x ∧ ¬ right x

theorem Part.join {Q R : PositiveWord l}
    (a : Part W Z₀ fam left start want P V₀ P₂ V₂)
    (b : Part W Z₀ fam right (G.mul start (evalPositive G W V₂)) want P V₀ Q R)
    (d : Partition own left right) :
    Part W Z₀ fam own start want P V₀ (P₂++Q) (V₂++R) := by
  refine ⟨Prepare.join a.balanced b.balanced,a.keeps.join b.keeps (subgroup _ _),?_,?_⟩
  · intro x h p
    rw [sequence]
    rcases d.hit x p with q|q
    · rw [a.writes _ h q.1,b.quiet _ h q.2,(O x).A.mul_one]
    rw [a.quiet _ h q.1,b.writes _ h q.2,(O x).A.one_mul]
  intro x h p
  rw [sequence,a.quiet _ h (d.miss _ p).1,b.quiet _ h (d.miss _ p).2,(O x).A.one_mul]

theorem Part.done₀ (a : Part W Z₀ fam (branch Z₀ fam tag cut true) G.one want P V₀ P₂ V₂) :
    Tail W Z₀ fam tag cut want P V₀ P₂ V₂ := by
  refine ⟨a.balanced,a.keeps,?_,?_⟩
  · intro x h
    have p := a.writes _ h.1 h
    rw [observed,(O x).node.action.one,conjugate_one] at p
    exact p
  intro x h
  have p := a.quiet _ h.1 (fun b => Bool.false_ne_true (h.2.symm.trans b.2))
  rw [observed,(O x).node.action.one,conjugate_one] at p
  exact p

/-! ## Selecting and executing the two readers on one simple model -/

def repetitions (a b C v k h p H : Nat) :=
  b*TempLabels.twice C v k (price a C v k h p)*H

set_option genInjectivity false in
structure Ready (W : Fin l → Fin n) (Z : Keys O u) (fam : Fin u → Prop) (own : Fin s → Prop)
    (start : Fin n) (req : Fin N → ∀ x, Fin (O x).m) (P : Dictionary l N) (V : PositiveWord l)
    (A : Directory X D B) (L₀ : Fin N → Fin c) (o₀ : Fin c)
    (slots : Fin N → Ω → Fin B → Fin p → Fin a) (base : Fin N → Ω → Fin m)
    (S : Ω → Fin q → Fin m) (J : Fin b → Fin a → Fin q)
    (U : Dictionary l c) (R : PositiveWord l) {w : PositiveWord c} (st : Stops w)
    (idx : Fin q → Fin (w.length+1)) (E : Dictionary l q) (H C v k h : Nat) where
  model : Model T Y C v k
  bank : Bank X S J
  plans : Plans (TempLabels.input X S) h k A L₀ o₀ slots base
  layout : Layout U R st
  offers : ∀ t, Offered O (live Z fam) W (shared Z fam) R H (E t)
  off : ∀ x, live Z fam x → ¬ own x → ∀ t, projection (O x) W R (E t) = (O x).A.one
  frames : ∀ x, live Z fam x → own x → ∃ loc label,
    TempLabels.Link T S (O x) W U R st idx E loc label ∧
    ∀ j, Aligned A (slots j) (L₀ j) o₀ (O x) (shift G start (evalPositive G W (P j)))
      (shift G start (evalPositive G W V))
      (shift (O x).A ((O x).ψ start) (req j x)) loc label

theorem Ready.executeAt (offset : Nat) (cat : Catalogue O) (closed : Closed Z₀ fam)
    (headers : Headers W U₀ Z₀ fam tag cut req P₀s V₀)
    (d : Ready W Z₀ fam own start req P₀s V₀ A L₀ o₀ slots base S J U₁ V₁ st idx₀ E H C v k h)
    (enough : repetitions a b C v k h p H ≤ M) (j) :
    ∃ Q, Part W Z₀ fam own (G.mul start (evalPositive G W (ref U₁ V₁ w offset))) (req j) (P₀s j) V₀ Q
      (ref U₁ V₁ w M) := by
  obtain ⟨r,len,run⟩ := d.bank.select d.model d.plans.data.fit (d.plans.all d.model d.bank j)
  obtain ⟨Q,bal,kept,written⟩ := realizeAt offset (O:=O) (subgroup Z₀ fam) d.layout idx₀
    (E:=E) (r₀:=r) (fun t _ => d.offers t.1) (Nat.le_trans (Nat.mul_le_mul_right H len) enough)
  refine ⟨Q,bal,kept,?_,?_⟩
  · intro x hx a
    obtain ⟨loc,label,link,all⟩ := d.frames _ hx a
    obtain ⟨u,m,_⟩ := from_child cat closed hx (headers j).2
    rw [observed,(O x).node.action.map_mul,conjugate_mul,written x hx]
    exact (all j).shifted link (d.plans.acts j) ⟨u,m⟩ run
  intro x hx no
  rw [observed,(O x).node.action.map_mul,conjugate_mul,written x hx,AtRows.quiet (o:=O x) (S:=W) (V:=V₁) (E:=E) (v₀:=r)
    st idx₀ U₁ (fun t _ => d.off x hx no t.1),
    conjugate_identity]

theorem Ready.execute (cat : Catalogue O) (closed : Closed Z₀ fam)
    (headers : Headers W U₀ Z₀ fam tag cut req P₀s V₀)
    (d : Ready W Z₀ fam own start req P₀s V₀ A L₀ o₀ slots base S J U₁ V₁ st idx₀ E H C v k h)
    (j) :
    ∃ Q, Part W Z₀ fam own start (req j) (P₀s j) V₀ Q
      (ref U₁ V₁ w (repetitions a b C v k h p H)) := by
  have res := d.executeAt 0 cat closed headers (Nat.le_refl _) j
  rw [show evalPositive G W (ref U₁ V₁ w 0) = G.one from rfl,G.mul_one] at res
  exact res

/-! ## A finite sequence of rows on possibly different simple groups -/

/- A leaf may have its own group, probe alphabet, world set, and tour.
The right input to a join sees the accumulated reference on the left. -/
set_option genInjectivity false in
inductive Rows (W : Fin l → Fin n) (Z : Keys O u) (fam : Fin u → Prop)
    (req : Fin N → ∀ x, Fin (O x).m) (P : Dictionary l N) (V : PositiveWord l) (M : Nat) :
    (Fin s → Prop) → Fin n → PositiveWord l → Nat → Prop where
  | nil {own : Fin s → Prop} {start : Fin n} (empty : ∀ x, live Z fam x → ¬ own x) :
      Rows W Z fam req P V M own start [] 0
  | row {a b c m k h p q r B C H v : Nat} {T : FinGroup m} {Y : Fin a → Fin m} {z : Fin a}
      {Ω : Type} {X : Ω → World b c T Y z} {D : Fin r → Fin c} {A : Directory X D B}
      {L₀ : Fin N → Fin c} {o₀ : Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
      {base : Fin N → Ω → Fin m} {S : Ω → Fin q → Fin m} {J : Fin b → Fin a → Fin q}
      {U : Dictionary l c} {R : PositiveWord l} {w : PositiveWord c} {st : Stops w}
      {idx : Fin q → Fin (w.length+1)} {E : Dictionary l q} {own : Fin s → Prop} {start : Fin n}
      (d : Ready W Z fam own start req P V A L₀ o₀ slots base S J U R st idx E H C v k h)
      (cost : (ref U R w (repetitions a b C v k h p H)).length ≤ M) :
      Rows W Z fam req P V M own start (ref U R w (repetitions a b C v k h p H)) 1
  /-- A later segment on the same tour. The reader uses the original
  frame, with all preceding copies included in the physical start. -/
  | later {offset span a b c m k h p q r B C H v : Nat} {T : FinGroup m} {Y : Fin a → Fin m} {z : Fin a}
      {Ω : Type} {X : Ω → World b c T Y z} {D : Fin r → Fin c} {A : Directory X D B}
      {L₀ : Fin N → Fin c} {o₀ : Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
      {base : Fin N → Ω → Fin m} {S : Ω → Fin q → Fin m} {J : Fin b → Fin a → Fin q}
      {U : Dictionary l c} {R : PositiveWord l} {w : PositiveWord c} {st : Stops w}
      {idx : Fin q → Fin (w.length+1)} {E : Dictionary l q} {own : Fin s → Prop} {start : Fin n}
      (d : Ready W Z fam own start req P V A L₀ o₀ slots base S J U R st idx E H C v k h)
      (enough : repetitions a b C v k h p H ≤ span) (cost : (ref U R w span).length ≤ M) :
      Rows W Z fam req P V M own (G.mul start (evalPositive G W (ref U R w offset)))
        (ref U R w span) 1
  | join {own left right : Fin s → Prop} {start : Fin n} {R₁ R₂ : PositiveWord l} {L₁ L₂ : Nat}
      (a : Rows W Z fam req P V M left start R₁ L₁)
      (b : Rows W Z fam req P V M right (G.mul start (evalPositive G W R₁)) R₂ L₂)
      (d : Partition own left right) :
      Rows W Z fam req P V M own start (R₁++R₂) (L₁+L₂)

theorem Rows.length (rows : Rows W Z₀ fam req P₀s V₀ M own start V₂ L) : V₂.length ≤ L*M := by
  induction rows with
  | nil => exact Nat.zero_le _
  | row _ cost => rw [Nat.one_mul];exact cost
  | later _ _ cost => rw [Nat.one_mul]; exact cost
  | join _ _ _ ih jh =>
    rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add ih jh

theorem Rows.execute (cat : Catalogue O) (closed : Closed Z₀ fam)
    (headers : Headers W U₀ Z₀ fam tag cut req P₀s V₀)
    (rows : Rows W Z₀ fam req P₀s V₀ M own start V₂ L) (j) :
    ∃ Q, Part W Z₀ fam own start (req j) (P₀s j) V₀ Q V₂ := by
  induction rows with
  | nil empty =>
    refine ⟨[],fun _ => rfl,unchanged (subgroup _ _) _ _,
      fun x h a => (empty _ h a).elim,?_⟩
    intro x _ _
    rw [observed,projection,ExtraCalls.diff,G.mul_inv,(O x).node.action.one,conjugate_identity]
  | row d _ => exact d.execute cat closed headers j
  | later d enough _ => exact d.executeAt _ cat closed headers enough j
  | join _ _ d ih jh =>
    obtain ⟨p,a⟩ := ih
    obtain ⟨q,b⟩ := jh
    exact ⟨_,a.join b d⟩

theorem solve (cat : Catalogue O) (closed : Closed Z₀ fam)
    (headers : Headers W U₀ Z₀ fam tag cut req P₀s V₀)
    (rows : Rows W Z₀ fam req P₀s V₀ M (branch Z₀ fam tag cut true) G.one V₂ L) :
    Solution W U₀ Z₀ (Rest Z₀ fam) req (V₀++V₂) ∧ (V₀++V₂).length ≤ V₀.length + L*M := by
  refine ⟨combine headers ?_,?_⟩
  · intro j
    obtain ⟨q,a⟩ := rows.execute cat closed headers j
    exact ⟨q,a.done₀⟩
  rw [List.length_append]
  exact Nat.add_le_add_left rows.length _

end

end SWP.OneSplit
