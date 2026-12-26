import SWP.S08OrbitComparisons.Assembly.IsolateColor

/-! # A polynomial threshold independent of the unknown action -/

namespace SWP.Isolate
open SWP.Names
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
variable {a b c d e f h k l m n p q r s t u v C K L M N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {i j : Fin p} {w z : SignedWord b} {x y g : Fin m}
variable {D : Code m p b} {σ : Cycle p} {F : Model T p → Vec m p}
open SWP.EdgeRead (target)
open SWP.OrbitPull (Node)
variable {H₀ : Fin n → Prop} {A : FinGroup a} {P : FinGroup r} {ψ : Fin n → Fin a}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ}
variable {u₀ : Fin p → Fin o.b} {v₀ : Vec o.d p → Fin n} {h₀ : Fin n}
  {f₀ : Fin p → Fin o.d → Fin o.d} {D₀ : Code o.d p b}
open SWP.AltInvert (Dictionary)
open Gate (Bound)

def mergeExp (s e f : Nat) := 1+s*2+(e+0+1)+(f+0+1)

theorem merge_bound (big : 2 ≤ K) (c : Bound K s C) (l : Bound K e L)
    (m : Bound K f M) : Bound K (mergeExp s e f) (mergedCost C L M) := by
  have a : Bound K 0 1 := Bound.num big (by decide)
  have b : Bound K 1 2 := Bound.num big (by decide)
  exact (((b.prod (c.exp 2)).prod (l.plus a big)).prod (m.plus a big))

def degree (s e f : Nat) :=
  let x := e+(s+(1+s+1))
  let y := s+(s+0+1)
  let z := mergeExp s x (y+mergeExp s x y+1)
  let r := s+(x+1+1)
  let v := x+(f+(r+x+1))+1
  ((v+(z+0+1))+(z+(0+(r+(z+0+1))+1))+1)+0+1

theorem polynomial (big : 2 ≤ K) (model : C ≤ K^s) (size : p ≤ K^e)
    (powers : Q ≤ K^f) : threshold C p Q ≤ K^degree s e f := by
  have a : Bound K 0 1 := Bound.num big (by decide)
  have b : Bound K 1 2 := Bound.num big (by decide)
  have c : Bound K s C := ⟨model⟩
  have q : Bound K f Q := ⟨powers⟩
  have x : Bound K (e+(s+(1+s+1))) (cost C p) := ⟨Names.polynomial big model size⟩
  have y := c.prod (c.plus a big)
  have z := merge_bound big c x (y.plus (merge_bound big c x y) big)
  have r := c.prod (x.plus b big)
  have v := x.plus (q.prod (r.plus x big)) big
  have j := z.plus a big
  exact (((v.prod j).plus (z.prod (a.plus (r.prod j) big)) big).plus a big).le

section
variable {g₀ : Fin n} {j₀ : Fin o.b} {x₀ : Fin o.d}

/-! ## Base membership and exact projections at and away from the cycle -/

theorem project (h : H₀ g₀) (a : At o g₀ j₀ x₀) : o.π j₀ g₀ = x₀ :=
  implies o.coord.simple (fun z => (base_frame o h j₀ z).symm.trans (a.act z))

theorem repeated (a : At o g₀ j₀ x₀) (N) : At o (gp G g₀ N) j₀ (gp o.T x₀ N) := by
  induction N with
  | zero => exact At.one _ _
  | succ n ih => exact ih.mul a

def change (G : FinGroup n) (h : Fin n) (v : Vec m p → Fin n) (l : Nat)
    (D : Code m p b) (w : PositiveWord b) :=
  Erase.ratio G (evalPositive G (blocks G h v l D) w) (gp G (gp G h l) w.length)

theorem member (resp : Response o σ u₀ h₀ v₀ f₀) (pos : 0 < l)
    (D : Code o.d p b) (w : PositiveWord b) : H₀ (change G h₀ v₀ l D w) := by
  unfold change
  induction w with
  | nil =>
    rw [evalPositive,List.length_nil,gp,Erase.equal]
    exact o.coord.normal.group.1
  | cons t w ih =>
    rw [evalPositive,List.length_cons,Erase.front,Erase.extend]
    apply o.coord.normal.group.2.1
    · rw [blocks,factor _ _ _ pos,Erase.ratio,G.mul_assoc,G.mul_inv,G.mul_one]
      exact resp.member _
    exact o.coord.normal.stable _ trivial _ ih

structure Isolated (o : Node G H₀ A ψ P θ) (u : Fin p → Fin o.b)
    (W : Vec o.d p) (g : Fin n) : Prop where
  member : H₀ g
  on : ∀ i, o.π (u i) g = W i
  off : ∀ j, Outside u j → o.π j g = o.T.one

theorem coordinates {W : Vec o.d p} {w : PositiveWord b} (r : Realizes o.T σ D₀ W N w)
    (resp : Response o σ u₀ h₀ v₀ f₀) (pos : 0 < l)
    {z : Vec o.d p} (d : Default o (gp G h₀ l) u₀ z) :
    Isolated o u₀ W (change G h₀ v₀ l D₀ w) := by
  have rep := represent resp pos d
  have a := member resp pos D₀ w
  refine ⟨a,?_,fun j h => project a (rep.outside d D₀ h w).diff⟩
  intro i
  have e : At o (gp G h₀ l) (u₀ i) (z i) := ⟨(d i).1,(d i).2⟩
  have h := rep.positive D₀ i w
  rw [r.2,Desired] at h
  have t := h.mul (repeated e N).inv
  dsimp only at t
  rw [o.T.mul_assoc,o.T.mul_inv,o.T.mul_one] at t
  apply project a
  unfold change
  rw [r.1]
  exact t

end

section
open SWP.WordMerge (copies copies_length)
open SWP.ExtraCalls (Balanced diff)
variable {V : PositiveWord c} {Z : Dictionary c b} {S : Fin c → Fin n} {w₀ : PositiveWord b}
  {J : Dictionary b r}

/-! ## Only request the entries occurring in the fixed spellings -/

def used (J : Dictionary b r) := AltInvert.expand J (Catalog.points r)

theorem listed {t : Fin b} {j : Fin r} (h : t ∈ J j) : t ∈ used J := by
  have aux (xs : List (Fin r)) (hj : j ∈ xs) : t ∈ AltInvert.expand J xs := by
    induction xs with
    | nil => cases hj
    | cons y ys ih =>
      rw [AltInvert.expand]
      cases hj with
      | head => exact Sampling.mem_append_left h _
      | tail _ p => exact Sampling.mem_append_right _ (ih p)
  exact aux _ (Catalog.point _)

theorem used_bound (lengths : ∀ i, (J i).length = N) : (used J).length ≤ r*N := by
  have a := AltInvert.expand_length (U:=J) (fun i => Nat.le_of_eq (lengths i)) (Catalog.points r)
  rw [catalog_points_length] at a
  exact a

def entries (T : FinGroup m) (D : Code m p b) (J : Dictionary b r) : List (Vec m p) :=
  (fun _ => T.one)::(used J).map D.row

theorem requested (T : FinGroup m) (D : Code m p b) (i : Fin r) {t} (h : t ∈ J i) :
    D.row t ∈ entries T D J :=
  List.Mem.tail _ (Sweep.mem_map_of (listed h) _)

theorem few (T : FinGroup m) (D : Code m p b) (lengths : ∀ i, (J i).length = N) :
    (entries T D J).length ≤ r*N+1 := by
  rw [entries,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (used_bound lengths)

/-! ## Materializing the positive spellings with one unchanged reference -/

def ground (V : PositiveWord c) (l N) := copies (copies V l) N

def emit (Z : Dictionary c b) (V : PositiveWord c) (l : Nat) : PositiveWord b → PositiveWord c
  | [] => []
  | t::w => (Z t ++ copies V (l-1)) ++ emit Z V l w

theorem ground_cons (V : PositiveWord c) (l N) (pos : 0 < l) :
    ground V l (N+1) = (V ++ copies V (l-1)) ++ ground V l N := by
  cases l with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ l =>
    unfold ground
    rw [Trials.head (copies V _),Trials.head V]
    rfl

theorem balance (pos : 0 < l) (h : ∀ t ∈ w₀, ExtraCalls.Balanced (Z t) V) :
    ExtraCalls.Balanced (emit Z V l w₀) (ground V l w₀.length) := by
  induction w₀ with
  | nil => exact fun _ => rfl
  | cons t w ih =>
    rw [emit,List.length_cons,ground_cons _ _ _ pos]
    exact Prepare.join (Prepare.join (h t (List.Mem.head _)) (fun _ => rfl))
      (ih (fun j hj => h j (List.Mem.tail _ hj)))

theorem size (pos : 0 < l) (h : ∀ t ∈ w₀, ExtraCalls.Balanced (Z t) V) :
    (emit Z V l w₀).length = w₀.length*(l*V.length) := by
  rw [(balance pos h).length,ground,copies_length,copies_length]

theorem suppressed {T : FinGroup m} {π : Fin n → Fin m} (ep : SimpleQuotients.Epi G T π)
    (pos : 0 < l) (h : ∀ t ∈ w₀, π (evalPositive G S (Z t)) = π (evalPositive G S V)) :
    π (diff G S (emit Z V l w₀) (ground V l w₀.length)) = T.one := by
  apply (ExtraCalls.passed ep).mpr
  induction w₀ with
  | nil => rfl
  | cons t w ih =>
    rw [emit,List.length_cons,ground_cons _ _ _ pos,word_eval_append,word_eval_append,
      word_eval_append,word_eval_append,ep.map_mul,ep.map_mul,ep.map_mul,ep.map_mul,
      h _ (List.Mem.head _),ih (fun j hj => h j (List.Mem.tail _ hj))]

theorem emit_eval {v : Vec m p → Fin n} (l)
    (eq : ∀ t ∈ w₀, evalPositive G S (Z t) = v (D.row t)) :
    evalPositive G S (emit Z V l w₀) =
      evalPositive G (blocks G (evalPositive G S V) v l D) w₀ := by
  induction w₀ with
  | nil => rfl
  | cons t w ih =>
    rw [emit,word_eval_append,word_eval_append,Inverse.copies_eval,
        eq _ (List.Mem.head _),ih (fun j hj => eq j (List.Mem.tail _ hj))]
    rfl

theorem realized {v : Vec m p → Fin n} (l)
    (eq : ∀ t ∈ w₀, evalPositive G S (Z t) = v (D.row t)) :
    diff G S (emit Z V l w₀) (ground V l w₀.length) =
      change G (evalPositive G S V) v l D w₀ := by
  rw [diff,emit_eval l eq,ground,Inverse.copies_eval,Inverse.copies_eval]
  rfl

/-! ## Completing the response table without requesting any extra segments -/

def place (T : FinGroup m) (u : Fin p → Fin d) (w : Vec m p) (j : Fin d) : Fin m :=
  let P := fun i => u i = j
  letI : Decidable (∃ i, P i) := existsDec P
  if _ : ∃ i, P i then
    Prepare.scan (fun z => @decide (∃ i, u i = j ∧ w i = z)
      (existsDec (fun i => u i = j ∧ w i = z))) T.one (Catalog.points m)
  else T.one

theorem place_on (T : FinGroup m) (u : Fin p → Fin d)
    (inj : ∀ i j, u i = u j → i = j) (w : Vec m p) (i) : place T u w (u i) = w i := by
  let P := fun z => ∃ j, u j = u i ∧ w j = z
  let _ : DecidablePred P := fun z => existsDec (fun j => u j = u i ∧ w j = z)
  have a : P (w i) := ⟨i,rfl,rfl⟩
  obtain ⟨j,e,k⟩ := Prepare.scanned P T.one a (Catalog.point _)
  rw [inj _ _ e] at k
  unfold place
  dsimp only
  rw [dite_eq_left (show ∃ j, u j = u i from ⟨i,rfl⟩)]
  exact k.symm

theorem place_off (T : FinGroup m) (u : Fin p → Fin d)
    (w : Vec m p) (j) (h : Outside u j) : place T u w j = T.one := by
  unfold place
  dsimp only
  rw [dite_eq_right (show ¬∃ i, u i = j from fun ⟨i,e⟩ => h i e.symm)]

def Good (o : Node G H₀ A ψ P θ) (σ : Cycle p) (u : Fin p → Fin o.b)
    (h : Fin n) (f : Fin p → Fin o.d → Fin o.d) (Q : Vec o.d p) (g : Fin n) :=
  H₀ (Erase.ratio G g h) ∧ ∀ j,
    o.π j (Erase.ratio G g h) = place o.T u (responseAt o.T σ f Q) j

theorem possible [DecidablePred H₀] (Q : Vec o.d p) :
    ∃ g, Good o σ u₀ h₀ f₀ Q g := by
  obtain ⟨x,h,e⟩ := o.coord.joint (place o.T u₀ (responseAt o.T σ f₀ Q))
  refine ⟨G.mul x h₀,?_⟩
  rw [Good,Erase.ratio,G.mul_assoc,G.mul_inv,G.mul_one]
  exact ⟨h,e⟩

theorem completion [DecidablePred H₀] (inj : ∀ i j, u₀ i = u₀ j → i = j)
    (off : ∀ i, f₀ i o.T.one = o.T.one) (g : Vec o.d p → Fin n) :
    ∃ v, Response o σ u₀ h₀ v f₀ ∧
      ∀ Q, Good o σ u₀ h₀ f₀ Q (g Q) → v Q = g Q := by
  let P := Good o σ u₀ h₀ f₀
  let _ : ∀ Q, DecidablePred (P Q) := fun Q x => by
    unfold P Good
    letI := Prepare.all_dec (fun j =>
      o.π j (Erase.ratio G x h₀) = place o.T u₀ (responseAt o.T σ f₀ Q) j)
    exact inferInstance
  let v := fun Q => if P Q (g Q) then g Q else
    Prepare.scan (fun z => decide (P Q z)) G.one (Catalog.points n)
  have ok (Q) : P Q (v Q) := by
    unfold v
    by_cases e : P Q (g Q)
    · rw [ite_eq_left e]; exact e
    obtain ⟨z,h⟩ := possible (o:=o) (σ:=σ) (u₀:=u₀) (h₀:=h₀) (f₀:=f₀) Q
    rw [ite_eq_right e]
    exact Prepare.scanned (P Q) G.one h (Catalog.point z)
  refine ⟨v,⟨fun Q => (ok Q).1,?_,?_,off⟩,fun Q h => ite_eq_left h⟩
  · intro Q i
    rw [(ok Q).2,place_on o.T u₀ inj]
  intro Q j hj
  rw [(ok Q).2,place_off _ _ _ j hj]

end

section
open SWP.WordMerge (copies copies_length)
open SWP.ExtraCalls (Balanced diff)
variable {V : PositiveWord c} {Z : Dictionary c b} {S : Fin c → Fin n} {w₀ : PositiveWord b}
  {J : Dictionary b r}
variable {W : Fin d → Vec m p} {W₀ : Fin d → Vec o.d p} {U : Dictionary b d}
  {Z₀ : Vec o.d p → PositiveWord c} {Z₁ : Vec m p → PositiveWord c}

/-! ## One reference across requests, gates, and segment choices -/

structure Plan (T : FinGroup m) (σ : Cycle p) (D : Code m p b)
    (W : Fin d → Vec m p) (s N : Nat) (U : Dictionary b d) : Prop where
  block : 0 < p*s
  repeats : 0 < N
  inner : Erase.Exponent T s
  valid : ∀ i, Realizes T σ D (W i) N (U i)

theorem Plan.few (plan : Plan T σ D W s N U) :
    (entries T D U).length ≤ d*N+1 := Isolate.few _ _ (fun i => (plan.valid i).1)

def program (D : Code m p b) (U : Dictionary b d) (s : Nat) (V : PositiveWord c)
    (Z : Vec m p → PositiveWord c) (i : Fin d) :=
  emit (fun t => Z (D.row t)) V (p*s) (U i)

theorem Plan.costs (plan : Plan T σ D W s N U) (i)
    (bal : ∀ Q ∈ entries T D U, ExtraCalls.Balanced (Z₁ Q) V) :
    ExtraCalls.Balanced (program D U s V Z₁ i) (ground V (p*s) N) ∧
      (program D U s V Z₁ i).length = N*(p*s*V.length) := by
  have h (t) (e : t ∈ U i) := bal _ (requested T D i e)
  unfold program
  rw [← (plan.valid i).1]
  exact ⟨balance plan.block h,size plan.block h⟩

theorem Plan.quiet (plan : Plan T σ D W s N U) (i)
    {L : FinGroup l} {π : Fin n → Fin l} (ep : SimpleQuotients.Epi G L π)
    (off : ∀ Q ∈ entries T D U, π (evalPositive G S (Z₁ Q)) = π (evalPositive G S V)) :
    π (diff G S (program D U s V Z₁ i) (ground V (p*s) N)) = L.one := by
  rw [← (plan.valid i).1]
  exact suppressed ep plan.block (fun _ e => off _ (requested T D i e))

theorem Plan.live [DecidablePred H₀] (plan : Plan o.T σ D₀ W₀ s N U) (i)
    (inj : ∀ i j, u₀ i = u₀ j → i = j) (off : ∀ i, f₀ i o.T.one = o.T.one)
    (turn : ∀ j, target o.F (gp G (evalPositive G S V) p) (u₀ j) = u₀ j)
    (on : ∀ Q ∈ entries o.T D₀ U, Good o σ u₀ (evalPositive G S V) f₀ Q
      (evalPositive G S (Z₀ Q))) :
    Isolated o u₀ (W₀ i) (diff G S (program D₀ U s V Z₀ i) (ground V (p*s) N)) := by
  obtain ⟨v,h,eq⟩ := completion (o:=o) (σ:=σ) (h₀:=evalPositive G S V) inj off
    (fun Q => evalPositive G S (Z₀ Q))
  have used (t) (a : t ∈ U i) : evalPositive G S (Z₀ (D₀.row t)) = v (D₀.row t) :=
    (eq _ (on _ (requested o.T D₀ i a))).symm
  obtain ⟨z,default,_⟩ := default_at turn plan.inner
  rw [program,← (plan.valid i).1,realized (D:=D₀) (v:=v) _
    (Z:=fun t => Z₀ (D₀.row t)) used]
  exact coordinates (plan.valid i) h plan.block default

/-! ## 8.16. Isolating an entire batch with one common positive reference -/

theorem prepare (data : Mixed.Data T Y C) (powers : ClassicalPowers.Uniform T Q)
    (σ : Cycle p) (pos : 0 < p) (D : Code m p b) (W : Fin d → Vec m p)
    {z : Fin k → Fin m → Fin m} (cover : Outer.Covers T z)
    (large : threshold C p Q ≤ N) : ∃ s, s ≤ k ∧ ∃ U, Plan T σ D W s N U := by
  obtain ⟨s,h,le,ex⟩ := Erase.exponent cover
  obtain ⟨U,v⟩ := batch data powers σ D W large
  exact ⟨s,le,U,Nat.mul_pos pos h,Nat.lt_of_lt_of_le (Nat.succ_pos _) large,ex,v⟩

/-- The number of probes and the sizes of the returned segment words need
    only be bounded to price the final list and its realization. Gates can
    change the segment family in each call to Plan.live or Plan.quiet. -/
theorem isolate (data : Mixed.Data T Y C) (powers : ClassicalPowers.Uniform T Q)
    (σ : Cycle p) (pos : 0 < p) (W : Fin d → Vec m p)
    {z : Fin k → Fin m → Fin m} (cover : Outer.Covers T z)
    (big : 2 ≤ K) (model : C ≤ K^t) (size : p ≤ K^e) (power : Q ≤ K^f)
    (outer : k ≤ K^h) (requests : d ≤ K^q) :
    ∃ b, ∃ D : Code m p b, ∃ s N U, Plan T σ D W s N U ∧
      (entries T D U).length ≤ K^(q+degree t e f+0+1) ∧
      N*(p*s) ≤ K^(degree t e f+(e+h)) ∧
      ∀ (c l : Nat) (V : PositiveWord c), V.length ≤ K^l →
        (ground V (p*s) N).length ≤ K^(degree t e f+((e+h)+l)) := by
  obtain ⟨b,⟨D⟩⟩ := label T p
  have n : Bound K (degree t e f) (threshold C p Q) := ⟨polynomial big model size power⟩
  obtain ⟨s,le,U,ok⟩ := prepare data powers σ pos D W cover (Nat.le_refl _)
  have a : Bound K q d := ⟨requests⟩
  have r : Bound K e p := ⟨size⟩
  have j : Bound K h s := ⟨Nat.le_trans le outer⟩
  have b : Bound K 0 1 := Bound.num big (by decide)
  refine ⟨_,D,s,_,U,ok,Nat.le_trans ok.few (((a.prod n).plus b big).le),
    (n.prod (r.prod j)).le,?_⟩
  intro c l V len
  rw [ground,copies_length,copies_length]
  exact (n.prod ((r.prod j).prod (show Bound K l V.length from ⟨len⟩))).le

end

end SWP.Isolate
