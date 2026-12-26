import SWP.S08OrbitComparisons.Root.Trials.Local

/-! # The cycle induced by the candidate word -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n m b r t K C e h v d p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {a : Book lab e t}
  {o : Orbit G steps} {T : FinGroup m}
open SWP.EdgeRead (target)
open SWP.Affine (gp)
variable {g : Fin n} {u : Naming o T d}
open SWP.Names (Cycle Outside)
open SWP.EdgeRead (target_mul)
variable {σ : Cycle p} {xs : Fin p → Fin d}
variable {y : Fin d} {g₀ g₁ : Fin n}

def rotation (pr : Periods.Prime p) : Cycle p := by
  have two := pr.1
  let next := fun i : Fin p => (⟨if i.val+1 < p then i.val+1 else 0,by split <;> omega⟩ : Fin p)
  let prev := fun i : Fin p => (⟨if i.val = 0 then p-1 else i.val-1,by split <;> omega⟩ : Fin p)
  refine ⟨next,prev,?_,?_,?_⟩
  · intro i
    apply Fin.ext
    dsimp only [prev,next]
    split_ifs <;> omega
  · intro i
    apply Fin.ext
    dsimp only [prev,next]
    split_ifs <;> (first | contradiction | omega)
  intro i h
  have v := congrArg Fin.val h
  dsimp only [next] at v
  split at v <;> omega

def Rotates (u : Naming o T d) (xs : Fin p → Fin d) (σ : Cycle p) (g) :=
  ∀ i, target u.act g (xs i) = xs (σ.next i)

theorem rotates (pr : Periods.Prime p) (per : Trials.Period u.act g y p) :
    Rotates u (path u g y p) (rotation pr) g := by
  intro i
  rw [path,← Trials.step]
  dsimp only [rotation,path]
  split
  · rfl
  · rename_i no
    rw [show i.val+1 = p by omega,per.2.1,Trials.start]

theorem Rotates.off (h : Rotates u xs σ g) {i} (miss : Outside xs i) :
    Outside xs (target u.act g i) :=
  outside (fun k => ⟨σ.prev k,(h _).trans (congrArg xs (σ.forward k))⟩) miss

theorem Rotates.return_to (a : Rotates u xs σ g₀) (b : Rotates u xs σ g₁)
    (ret : ∀ i, target u.act (gp G g₀ p) (xs i) = xs i) (i) :
    target u.act (gp G g₁ p) (xs i) = xs i := by
  have eq (n : Nat) (i) : target u.act (gp G g₁ n) (xs i) = target u.act (gp G g₀ n) (xs i) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [show n+1 = 1+n from Nat.add_comm _ _,Affine.gp_add,Affine.gp_add,
        Affine.gp_one,Affine.gp_one,target_mul,target_mul,b,a,ih]
  exact (eq p i).trans (ret i)

end

section
open SWP.RootRequests (group)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n m r K C e h z d p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {j : Fin M.size} {o : Orbit G steps}
  {T : FinGroup m}
open SWP.BaseAction (base)
open SWP.EdgeRead (target)
variable {g : Fin n} {u : Naming o T d}
variable {Θ : Type}
open SWP.Names (Cycle Vec Outside)
open SWP.Erase (ratio)
open SWP.EdgeRead (frame target_mul)
variable {F : Θ → Fin n}
variable {σ : Cycle p} {xs : Fin p → Fin d} {f₀ f₁ : Vec m p → Fin n}

/-! ## The first letter writes exactly the requested tuple -/

structure Writes (u : Naming o T d) (xs : Fin p → Fin d) (f : Vec m p → Fin n) : Prop where
  mem : ∀ Q, base o (change G T f Q)
  on : ∀ Q i, u.π (xs i) (change G T f Q) = Q i
  off : ∀ Q j, Outside xs j → u.π j (change G T f Q) = T.one

theorem Writes.of_at (inj : Function.Injective xs)
    (h : ∀ Q, At u (o.ψ (change G T f₀ Q)) (Isolate.place T xs Q)) : Writes u xs f₀ := by
  refine ⟨fun Q => (h Q).actual.1,?_,?_⟩
  · intro Q i
    rw [(h Q).actual.2,Isolate.place_on T xs (fun _ _ e => inj e)]
  intro Q j miss
  rw [(h Q).actual.2,Isolate.place_off _ _ _ _ miss]

theorem Writes.localize (lead : Writes u xs f₀)
    (fix : ∀ i, target u.act (f₀ (zero T p)) (xs i) = xs i) : Local u xs f₀ :=
  ⟨fix,lead.mem,fun Q Q' i e => by rw [lead.on,lead.on,e],lead.off⟩

theorem Writes.append (lead : Writes u xs f₀) (g : Fin n) :
    Writes u xs (fun Q => G.mul (f₀ Q) g) := by
  have eq (Q) : change G T (fun Q => G.mul (f₀ Q) g) Q = change G T f₀ Q := by
    rw [change,Erase.extend,Erase.equal,conjugate_identity,G.mul_one]
    rfl
  exact ⟨fun Q => by rw [eq]; exact lead.mem Q,fun Q i => by rw [eq,lead.on],
    fun Q j miss => by rw [eq,lead.off _ _ miss]⟩

theorem Writes.respond (lead : Writes u xs f₀) (step : Rotates u xs σ (f₀ (zero T p)))
    (tail : Local u xs f₁) (inj : Function.Injective xs) :
    let F := fun Q => G.mul (f₀ Q) (f₁ Q)
    Rotates u xs σ (F (zero T p)) ∧
    ∃ r : Fin p → Fin m → Fin m, (∀ i, r i T.one = T.one) ∧
      ∀ Q, Isolate.Good u.node σ xs (F (zero T p)) r Q (F Q) := by
  let F := fun Q => G.mul (f₀ Q) (f₁ Q)
  let g := f₀ (zero T p)
  let r (i : Fin p) (z : Fin m) := frame u.act u.spin g (xs i)
    (u.π (xs (σ.next i)) (change G T f₁ (fun _ => z)))
  have right (Q) := u.coords.normal.stable g trivial _ (tail.mem Q)
  have project (Q i) : u.π i (change G T F Q) = T.mul (u.π i (change G T f₀ Q))
      (frame u.act u.spin g i (u.π (target u.act g i) (change G T f₁ Q))) := by
    have eq : change G T F Q = G.mul (change G T f₀ Q)
        (conjugate G g (change G T f₁ Q)) := Erase.extend _ _ _ _ _
    rw [eq,(u.coords.onto _).mul _ _ (lead.mem Q) (right Q),
      EdgeRead.frame_eq u.law _ _ _ (tail.mem Q)]
  refine ⟨?_,r,?_,?_⟩
  · intro i
    rw [target_mul,step i,tail.fixes]
  · intro i
    change frame _ _ _ _ (u.π _ (ratio G (f₁ (zero T p)) (f₁ (zero T p)))) = _
    rw [Erase.equal,coord_unit,frame_unit]
  intro (Q : Vec m p)
  constructor
  · rw [Erase.extend]
    exact u.coords.normal.group.2.1 _ _ (lead.mem _) (right _)
  intro (j : Fin d)
  change u.π j (change G T F Q) = Isolate.place T xs (Names.responseAt T σ r Q) j
  rw [project]
  by_cases hit : ∃ i, xs i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [Isolate.place_on T xs (fun _ _ e => inj e),lead.on,show target u.act g (xs i) = _ from step i,
      tail.same Q (fun _ => Q (σ.next i)) (σ.next i) rfl]
    rfl
  have out : Outside xs j := fun i eq => hit ⟨i,eq.symm⟩
  rw [Isolate.place_off _ _ _ _ out,lead.off _ _ out,tail.off _ _ (step.off out),
    frame_unit,T.one_mul]

end

section
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (live)
open SWP.ExtraCalls (Keys diff)
open SWP.RootBatch (Naming)
variable {n l m b q r K C e h d p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {S : Fin l → Fin n} {J : Keys O q}
  {A : Fin q → Prop} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}
  {V : PositiveWord l}
open SWP.EdgeRead (target)
open SWP.Affine (gp)
variable {g : Fin n} {u : Naming o T d}
open SWP.TailRead (alphabet left plain jump)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l}
open SWP.Names (Vec)
open SWP.Erase (ratio)
open SWP.EdgeRead (target_mul)
variable {F : Θ → Fin n} {letters : Θ → Dictionary l 3}
variable {xs : Fin p → Fin d}
variable {α : Vec m p → Θ}

/-! ## Every right change fixes the active left cycle -/

theorem Product.localize {u : Naming (O x) T d} (cat : Earlier.Catalogue O)
    (fam : LastTree.Family J A) (hx : live J A x) (h : Product S J A letters F)
    (atom : ∀ i, Local u xs (fun Q => evalPositive G S (letters (α Q) i))) :
    Local u xs (fun Q => F (α Q)) := by
  induction h with
  | letter => exact atom _
  | common g e => exact Local.const (fun _ => fixed u (based cat fam hx e) _)
  | mul _ _ i j => exact i.mul j

theorem Local.atLetters
    (lead : Local u xs (fun Q => evalPositive G S (U (α Q)++B)))
    (plain : ∀ i, target u.act (evalPositive G S (B++B)) (xs i) = xs i)
    (jump : ∀ i, target u.act (gp G (evalPositive G S V) p) (xs i) = xs i) (i) :
    Local u xs (fun Q => evalPositive G S (alphabet U B V p (α Q) i)) := by
  by_cases l : i = left
  · subst i
    exact lead
  by_cases b : i = TailRead.plain
  · subst i
    exact Local.const plain
  simp only [alphabet,ite_eq_right l,ite_eq_right b]
  apply Local.const
  intro k
  rw [List.append_assoc,word_eval_append,Prepare.value,target_mul,jump,plain]

theorem read_first
    (fix : ∀ i, target u.act (evalPositive G S (B++B)) (xs i) = xs i)
    (inj : Function.Injective xs)
    (on : ∀ Q, At u (o.ψ (diff G S (U (α Q)) B)) (Isolate.place T xs Q))
    (off : o.ψ (diff G S (U (α (zero T p))) B) = o.A.one) :
    let f := fun Q => evalPositive G S (U (α Q)++B)
    Writes u xs f ∧ Local u xs f := by
  let f := fun Q => evalPositive G S (U (α Q)++B)
  have lead : Writes u xs f := by
    apply Writes.of_at inj
    intro Q
    change At u (o.ψ (diff G S (U (α Q)++B) (U (α (zero T p))++B))) _
    rw [TwoEnds.tail,relative _ _ _ _ B,ratio,o.node.action.map_mul,o.node.action.inv,
      off,inv_one,o.A.mul_one]
    exact on Q
  refine ⟨lead,lead.localize ?_⟩
  intro i
  have eq : f (zero T p) = G.mul (diff G S (U (α (zero T p))) B) (evalPositive G S (B++B)) := by
    rw [show f (zero T p) = evalPositive G S (U (α (zero T p))++B) from rfl,
      diff,word_eval_append,word_eval_append,G.mul_assoc,← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]
  rw [eq,target_mul,fixed u (on _).actual.1,fix]

end

section
open SWP.OneSplit (live)
open SWP.ExtraCalls (Keys diff)
open SWP.RootBatch (Naming)
variable {n l m q r d p : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {S : Fin l → Fin n} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat} {cut : Periods.Test}
  {x : Fin r} {o : Orbit G steps} {T : FinGroup m} {V : PositiveWord l}
open SWP.EdgeRead (target)
open SWP.Affine (gp)
variable {u : Naming o T d}
open SWP.TailRead (jump)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l}
open SWP.Names (Cycle Vec)
open SWP.EdgeRead (target_mul)
variable {Y : Θ → PositiveWord l}
variable {σ : Cycle p} {xs : Fin p → Fin d}
variable {α : Vec m p → Θ}

/-! ## The cyclic response of the corrected segment -/

def Signal (u : Naming o T d) (xs : Fin p → Fin d) (σ : Cycle p)
    (S : Fin l → Fin n) (H : PositiveWord l) (Z : Vec m p → PositiveWord l) :=
  Function.Injective xs ∧
  (∀ i, target u.act (gp G (evalPositive G S H) p) (xs i) = xs i) ∧
  ∃ f : Fin p → Fin m → Fin m, (∀ i, f i T.one = T.one) ∧
    ∀ Q : Vec m p, Isolate.Good u.node σ xs (evalPositive G S H) f Q (evalPositive G S (Z Q))

theorem signal {u : Naming (O x) T d} (cat : Earlier.Catalogue O)
    (fam : LastTree.Family J A) (hx : live J A x)
    (corrected : Corrected S J A tag cut U B V p Y)
    (fix : ∀ i, target u.act (evalPositive G S (B++B)) (xs i) = xs i)
    (inj : Function.Injective xs)
    (on : ∀ Q, At u ((O x).ψ (diff G S (U (α Q)) B)) (Isolate.place T xs Q))
    (off : (O x).ψ (diff G S (U (α (zero T p))) B) = (O x).A.one)
    (shift : Rotates u xs σ (evalPositive G S V))
    (jump : ∀ i, target u.act (gp G (evalPositive G S V) p) (xs i) = xs i) :
    Signal u xs σ S (segment U B V Y (α (zero T p))) (fun Q => segment U B V Y (α Q)) := by
  obtain ⟨first,lead⟩ := read_first fix inj on off
  have last := corrected.form.localize cat fam hx (lead.atLetters fix jump)
  let start := fun Q => G.mul (evalPositive G S (U (α Q)++B)) (evalPositive G S V)
  have turn : Rotates u xs σ (start (zero T p)) := by
    intro i
    unfold start
    rw [target_mul,lead.fixes,shift i]
  obtain ⟨move,data⟩ := (first.append _).respond turn last inj
  have eq (Q) : evalPositive G S (segment U B V Y (α Q)) =
      G.mul (start Q) (evalPositive G S (Y (α Q))) := by
    rw [segment,word_eval_append,word_eval_append]
  unfold Signal
  simp only [eq]
  exact ⟨inj,shift.return_to move jump,data⟩

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.OneSplit (live shared branch)
open SWP.ExtraCalls (Keys Balanced)
open SWP.RootBatch (Naming)
variable {n l q r t K C e h d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat} {cut : Periods.Test}
  {j : Fin M.size} {x : Fin r} {P V : PositiveWord l}
open SWP.RootBatch (flag)
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p}
variable {Θ : Type}
open SWP.Names (Cycle Vec)
variable {θ : Θ}
variable {σ : Cycle p} {xs : Fin p → Fin d}
variable {y : Fin d} {wait : Nat}
variable {R : Region M (branch J A tag cut true) j d} {H : PositiveWord l} {claim : Fin r → Prop}
  {Z : Option (Fin t) → Vec (M.fee j).model.size p → PositiveWord l}

/-! ## A common reference and gated segments for a single model -/

def Accepted (lab : Labels M) (own : Fin r → Prop) (j : Fin M.size)
    (S : Fin l → Fin n) (P V : PositiveWord l) (wait : Nat) (y : Fin d) (p : Nat)
    (x : Fin r) :=
  ∃ hx : Here M own j d x, Good (named lab hx) S P V wait y p

structure Family (S : Fin l → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (own : Fin r → Prop) (a : Book lab e t) (j : Fin M.size) (claim : Fin r → Prop)
    (σ : Cycle p) (H : PositiveWord l)
    (Z : Option (Fin t) → Vec (M.fee j).model.size p → PositiveWord l) : Prop where
  balance : ∀ bit Q, ExtraCalls.Balanced (Z bit Q) H
  keep : ∀ bit Q, OneSplit.Keeps G S (shared J A) (Z bit Q) H
  active : ∀ x, claim x → own x ∧ ∃ hx : M.index x = j, ∃ xs,
    Signal (Naming.atOrbit lab hx) xs σ S H (Z none)
  quiet : ∀ x, live J A x → ¬claim x → ∀ Q,
    (O x).ψ (evalPositive G S (Z none Q)) = (O x).ψ (evalPositive G S H)
  gate : ∀ x, live J A x → ∀ bit Q, (O x).ψ (evalPositive G S (Z bit Q)) =
    if flag (a.bits x) bit then (O x).ψ (evalPositive G S (Z none Q))
    else (O x).ψ (evalPositive G S H)

theorem no_request {θ : Ink (M.fee j).model.size t p}
    (no : ¬Accepted lab (branch J A tag cut true) j S P V wait y p x) :
    want w a R P wait y θ x = (O x).A.one := by
  by_cases hx : Here M (branch J A tag cut true) j d x
  · exact want_idle hx (fun h => no ⟨hx,h.2⟩)
  exact want_off hx

theorem gated (bit) (Q : Vec (M.fee j).model.size p) :
    want w a R P wait y (bit,Q) x =
    if flag (a.bits x) bit then want w a R P wait y (none,Q) x
    else want w a R P wait y (clear (group M j) t p) x := by
  rw [want_clear]
  by_cases h : Accepted lab (branch J A tag cut true) j S P V wait y p x
  · obtain ⟨hx,ok⟩ := h
    split
    · rename_i on
      exact (want_live hx on ok).eq (want_live hx rfl ok)
    · rename_i off
      exact want_idle hx (fun h => off h.1)
  rw [no_request h,no_request h,ite_self]

theorem other (hx : live J A x) (no : ¬branch J A tag cut true x) :
    branch J A tag cut false x := by
  refine ⟨hx,?_⟩
  cases e : cut.answer (tag (J.key x)) with
  | false => rfl
  | true => exact (no ⟨hx,e⟩).elim

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch)
open SWP.ExtraCalls (Keys diff)
open SWP.RootBatch (Naming)
variable {n l m q r t K C e h d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat}
  {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}
  {P V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p}
open SWP.TailRead (left)
variable {B : PositiveWord l} {Θ : Type}
open SWP.Names (Vec)
variable {y : Fin d} {wait : Nat}
variable {α : Vec m p → Θ}
variable {R : Region M (branch J A tag cut true) j d}
  {U₀ Y₀ : Ink (M.fee j).model.size t p → PositiveWord l}
variable {pr : Periods.Prime p}

/-! ## All active and inactive responses at a mixed split -/

theorem active (cat : Earlier.Catalogue O) (fam : LastTree.Family J A)
    (pr : Periods.Prime p) (left : Left w a R E P wait y B U₀)
    (right : Corrected S J A tag cut U₀ B V p Y₀)
    (hx : Here M (branch J A tag cut true) j d x) (ok : Good (named lab hx) S P V wait y p) :
    Signal (named lab hx) (path (named lab hx) (evalPositive G S V) y p) (rotation pr) S
      (segment U₀ B V Y₀ (clear (group M j) t p)) (fun Q => segment U₀ B V Y₀ (none,Q)) := by
  let u := named lab hx
  let f : Vec (M.fee j).model.size p → Ink (M.fee j).model.size t p := fun Q => (none,Q)
  have on (Q) : At u ((O x).ψ (diff G S (U₀ (f Q)) B))
      (Isolate.place (group M j) (path u (evalPositive G S V) y p) Q) := by
    rw [left.value x hx.1]
    exact want_live hx rfl ok
  have off : (O x).ψ (diff G S (U₀ (clear (group M j) t p)) B) = (O x).A.one := by
    rw [left.value x hx.1,want_clear]
  exact signal (α:=f) cat fam hx.1.1 right (left.freeze x hx ok) ok.injective on off
    (rotates pr ok.1) (fun i => (ok.1.shift i.val).2.1)

theorem family (cat : Earlier.Catalogue O) (fam : LastTree.Family J A)
    (pr : Periods.Prime p) (left : Left w a R E P wait y B U₀)
    (right : Corrected S J A tag cut U₀ B V p Y₀) :
    Family S J A (branch J A tag cut true) a j
      (Accepted lab (branch J A tag cut true) j S P V wait y p) (rotation pr)
      (segment U₀ B V Y₀ (clear (group M j) t p)) (fun bit Q => segment U₀ B V Y₀ (bit,Q)) := by
  refine ⟨fun _ _ => right.balance _ _,fun _ _ => right.keep left.keep _ _,?_,?_,?_⟩
  · rintro x ⟨hx,h⟩
    have res := active cat fam pr left right hx h
    refine ⟨hx.1,hx.2.1,?_⟩
    obtain ⟨_,_,rfl⟩ := hx
    exact ⟨_,res⟩
  · intro x hx miss Q
    by_cases on : branch J A tag cut true x
    · apply right.agree
      rw [left.value x on,left.value x on,no_request miss,want_clear]
    exact right.restored x (other hx on) _ _
  intro x hx bit Q
  by_cases on : branch J A tag cut true x
  · have eq := gated (a:=a) (w:=w) (R:=R) (x:=x) (P:=P) (wait:=wait) (y:=y) bit Q
    split
    · rename_i e
      apply right.agree
      rw [left.value x on,left.value x on]
      rwa [ite_eq_left e] at eq
    · rename_i e
      apply right.agree
      rw [left.value x on,left.value x on]
      rwa [ite_eq_right e] at eq
  split <;> exact right.restored x (other hx on) _ _

end

section
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (live shared)
open SWP.ExtraCalls (Keys diff)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e s z v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {S : Fin l → Fin n} {J : Keys O q}
  {A : Fin q → Prop} {j : Fin M.size} {o : Orbit G steps} {T : FinGroup m} {V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
open SWP.ReadingShift (singleton)
variable {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p}
open SWP.TailRead (Plan)
variable {Θ : Type}
open SWP.Names (Cycle Vec)
variable {F F' : Θ → Fin n}
variable {σ : Cycle p} {xs : Fin p → Fin d}
variable {H : PositiveWord l} {Z : Option (Fin t) → Vec (M.fee j).model.size p → PositiveWord l}
open SWP.Isolate (emit ground program)
open SWP.OneSplit (Keeps)
variable {code : Names.Code m p b} {seqs : Dictionary b m} {i : Fin p}

/-! ## Emission preserves the common tests and the gate -/

theorem emit_keeps {F : Dictionary l b} (w : PositiveWord b) (pos : 0 < d)
    (all : ∀ i, Keeps G S (shared J A) (F i) H) :
    Keeps G S (shared J A) (emit F H d w) (ground H d w.length) := by
  have norm := OneSplit.subgroup J A
  induction w with
  | nil => exact OneSplit.unchanged norm S []
  | cons i w ih =>
    rw [emit,List.length_cons,Isolate.ground_cons _ _ _ pos]
    exact ((all i).join (OneSplit.unchanged norm S _) norm).join ih norm

theorem emit_equal {F F' : Dictionary l b} (w : PositiveWord b) (d)
    (all : ∀ i, o.ψ (evalPositive G S (F i)) = o.ψ (evalPositive G S (F' i))) :
    o.ψ (evalPositive G S (emit F H d w)) = o.ψ (evalPositive G S (emit F' H d w)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [emit,emit,word_eval_append,word_eval_append (u:=_ ++ _) (v:=emit F' _ _ _),
      o.node.action.map_mul,o.node.action.map_mul,ih,word_eval_append,word_eval_append,
      o.node.action.map_mul,o.node.action.map_mul,all]

theorem isolate_point {Z : Vec m p → PositiveWord l}
    (signal : Signal u xs σ S H Z)
    (plan : Isolate.Plan T σ code (fun z => singleton T i z) s N seqs) :
    Row.Focus u.node id
      (fun z => diff G S (program code seqs s H Z z) (ground H (p*s) N)) (xs i) id := by
  classical
  obtain ⟨inj,turn,f,off,hit⟩ := signal
  apply Row.family (o:=u.node) (u:=xs) i
  intro z
  exact Isolate.Plan.live (o:=u.node) (S:=S) (V:=H) (Z₀:=Z) (u₀:=xs) plan z
    (fun _ _ e => inj e) off turn (fun Q _ => hit Q)

end

end SWP.RootMix
