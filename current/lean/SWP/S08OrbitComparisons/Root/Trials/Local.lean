import SWP.S08OrbitComparisons.Root.Trials.Half

/-! # A single correction for every right orbit and every left tuple -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Board)
variable {n l b q r t K C e h v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat}
  {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {P V : PositiveWord l}
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.TailRead (Plan Pattern Situated alphabet)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}
variable {opp : Opposite S O own U B V p}
open SWP.Erase (Z)

def correctionDegree (C e v : Nat) := C+(2+(2+sliceDegree e v))

theorem Right.all_regions (h : Right opp a Γ W walk v) (ok : Situated D (alphabet U B V p) st B)
    (n) :
    D.Written (K^correctionDegree C e v)
      (masked O own (fun θ => Z G S (alphabet U B V p θ) V walk n)) := by
  let ix (x : Fin r) : Fin (K^2) := ⟨(O x).node.b-1,by
    have := lab.positive x
    have := lab.small x
    omega⟩
  let q (j : Fin M.size) (x) := own x ∧ M.index x = j
  let Q (j : Fin M.size) (i : Fin (K^2)) := Here M own j (i.val+1)
  have cov (j i x) : Q j i x ↔ q j x ∧ ix x = i := by
    have eq : ix x = i ↔ (O x).node.b = i.val+1 := by
      rw [Fin.ext_iff]
      dsimp only [ix]
      have := lab.positive x
      omega
    rw [eq]
    exact ⟨fun ⟨w,e,d⟩ => ⟨⟨w,e⟩,d⟩,fun ⟨⟨w,e⟩,d⟩ => ⟨w,e,d⟩⟩
  have each (j) := divide ix (cov j) (fun i => h.region ok j (i.val+1) n)
  have total := divide (own:=own) (sub:=q) M.index (fun _ _ => Iff.rfl) each
  apply Erase.shorter total
  rw [correctionDegree,Nat.pow_add K C,Nat.pow_add K 2 (2+_)]
  exact Nat.mul_le_mul_right _ M.bound

def tailDegree (C e v : Nat) := correctionDegree C e v+e

theorem correct {opp : Opposite S O (branch J A tag cut false) U B V p}
    {D : Plan (child S E J A tag cut false P K e) S E Θ walk.length}
    (h : Right opp a (child S E J A tag cut false P K e) W walk v)
    (ok : Situated D (alphabet U B V p) st B) :
    ∃ pattern : Pattern walk.length _, pattern.length = K^tailDegree C e v ∧
      ∀ x, branch J A tag cut false x → ∀ θ θ',
        (O x).ψ (evalPositive G S (Erase.segment (w₃:=walk) D (alphabet U B V p) V pattern θ)) =
        (O x).ψ (evalPositive G S (Erase.segment (w₃:=walk) D (alphabet U B V p) V pattern θ')) := by
  let N₀ := K^tailDegree C e v
  have len : K^correctionDegree C e v * K^e ≤ N₀ := by
    rw [← Nat.pow_add]
    exact Nat.le_refl _
  obtain ⟨pat,eq,res⟩ := (h.all_regions ok N₀).realize len
  refine ⟨pat,eq,?_⟩
  intro x hx θ θ'
  have once (t) : (O x).ψ (evalPositive G S
        (Erase.segment (w₃:=walk) D (alphabet U B V p) V pat t)) =
      (O x).ψ (evalPositive G S (Erase.reference (alphabet U B V p t) V walk N₀)) := by
    have e := (res t).2.selected x (onBranch hx)
    rw [ok.1,masked,ite_eq_left hx] at e
    exact Erase.restored _ e
  rw [once,once,Erase.fixed U B V p θ θ']

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary expand)
open SWP.OneSplit (shared)
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Response Top)
open SWP.ControlGate (Board)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e h z v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {j : Fin M.size}
  {o : Orbit G steps} {T : FinGroup m} {V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {g : Fin n} {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.TailRead (Plan Pattern Situated)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {walk : PositiveWord 3} {st : Stops walk}
  {D : Plan Γ S E Θ walk.length}
variable {letters : Θ → Dictionary l 3}

/-! ## A fixed product of letters and common right changes -/

/-- The order of the factors and all right changes are independent of the tuple. -/
inductive Product (S : Fin l → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (letters : Θ → Dictionary l 3) : (Θ → Fin n) → Prop
  | letter (i : Fin 3) : Product S J A letters (fun θ => evalPositive G S (letters θ i))
  | common (g : Fin n) (hg : shared J A g) : Product S J A letters (fun _ => g)
  | mul {f g : Θ → Fin n} : Product S J A letters f → Product S J A letters g →
      Product S J A letters (fun θ => G.mul (f θ) (g θ))

namespace Product

theorem expandWord (S : Fin l → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (letters : Θ → Dictionary l 3) (w : PositiveWord 3) :
    Product S J A letters (fun θ => evalPositive G S (expand (letters θ) w)) := by
  induction w with
  | nil => exact common _ (OneSplit.subgroup J A).group.1
  | cons i t ih =>
    simp only [AltInvert.expand,word_eval_append]
    exact (letter i).mul ih

theorem insertion (S : Fin l → Fin n) (a b v z : PositiveWord l) :
    evalPositive G S (TailRead.plug a v z) =
      G.mul (G.mul (evalPositive G S (a++b)) (Prepare.compareAt G S v b .right))
        (evalPositive G S z) := by
  rw [TailRead.plug,word_eval_append,word_eval_append,word_eval_append,Prepare.compareAt,
    G.mul_assoc (evalPositive G S a) (evalPositive G S b),← G.mul_assoc (evalPositive G S b),G.mul_inv,G.one_mul]

theorem put (ok : Situated D letters st B)
    (clean : ∀ j g, Response Γ.Z Γ.A (Top Γ.Z Γ.A) (Γ.req j) g → shared J A g)
    (u : Fin (walk.length*N)) : Product S J A letters (fun θ => evalPositive G S (D.put θ u)) := by
  obtain ⟨i,j,rfl⟩ := Gain.decode u
  obtain ⟨z,hz⟩ := st.actual i
  have word : walk = TailRead.After st i ++ z := by rw [TailRead.After,List.append_assoc]; exact hz
  obtain ⟨ref,_,v,hv,slots⟩ := ok
  have change := common (S:=S) (letters:=letters) _ (clean j _ (hv j).2)
  have before := expandWord S J A letters (TailRead.After st i)
  have after := expandWord S J A letters z
  convert (before.mul change).mul after using 1
  funext θ
  obtain ⟨a,b,h,e,get⟩ := slots θ i
  have decomp := ref θ
  rw [h,word,Prepare.expand_add,e,TailRead.plug] at decomp
  have eq : b = expand (letters θ) z := List.append_cancel_left decomp
  rw [get,e,← eq]
  exact insertion S a B (v j) b

theorem fill (ok : Situated D letters st B)
    (clean : ∀ j g, Response Γ.Z Γ.A (Top Γ.Z Γ.A) (Γ.req j) g → shared J A g)
    (pat : Pattern walk.length N) :
    Product S J A letters (fun θ => evalPositive G S (D.fill θ pat)) := by
  induction pat with
  | nil => exact common _ (OneSplit.subgroup J A).group.1
  | cons i pat ih =>
    cases i with
    | none =>
      simp only [Plan.fill,ok.1,word_eval_append]
      exact (expandWord S J A letters walk).mul ih
    | some z =>
      simp only [Plan.fill,word_eval_append]
      exact (put ok clean z).mul ih

end Product

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary expand)
open SWP.OneSplit (branch)
open SWP.ExtraCalls (Keys Balanced)
open SWP.ControlGate (Board)
open SWP.WordMerge (copies)
variable {n l b q r t K C e L z v p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {x : Fin r} {V : PositiveWord l}
variable {Γ : Board O q N}
open SWP.TailRead (Plan Pattern Situated alphabet)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}
variable {Y : Θ → PositiveWord l} {θ θ' : Θ}

/-! ## Assembling the corrected segments with both length bounds -/

def segment (U : Θ → PositiveWord l) (B V : PositiveWord l) (Y : Θ → PositiveWord l) (θ : Θ) :=
  ((U θ ++ B) ++ V) ++ Y θ

def suffix (D : Plan Γ S E Θ walk.length) (B : PositiveWord l)
    (pat : Pattern walk.length N) (θ) := (B++B) ++ D.fill θ pat

theorem segment_eq (D : Plan Γ S E Θ walk.length) (U : Θ → PositiveWord l)
    (B V : PositiveWord l) (p : Nat) (pat : Pattern walk.length N) (θ) :
    segment U B V (suffix (walk:=walk) D B pat) θ =
      Erase.segment (w₃:=walk) D (alphabet U B V p) V pat θ := by
  rw [segment,suffix,← List.append_assoc]
  rfl

theorem all_letters {Q : PositiveWord l → Prop} (θ)
    (a : Q (U θ ++ B)) (b : Q (B++B)) (c : Q ((copies V p ++ B)++B)) (i) :
    Q (alphabet U B V p θ i) := by
  unfold alphabet
  split
  · exact a
  split
  · exact b
  exact c

def letterDegree (b z : Nat) := max (b+b+1) ((2+z+b+1)+b+1)

theorem letters_paid (big : 2 ≤ K) (len : p ≤ K^2)
    (hb : Paid K I L b B) (hv : Paid K I L z V)
    (bal : ∀ θ, ExtraCalls.Balanced (U θ) B) (θ i) :
    Paid K I L (letterDegree b z) (alphabet U B V p θ i) := by
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) big
  apply all_letters (Q:=Paid K I L (letterDegree b z))
  · exact ((hb.transfer (bal _)).add hb big).increase pos (le_max_left _ _)
  · exact (hb.add hb big).increase pos (le_max_left _ _)
  exact (((hv.many len).add hb big).add hb big).increase pos (le_max_right _ _)

def segmentDegree (C e v b z : Nat) :=
  let first := b+b+1+z+1
  let tour := 2*Boundary.degree 2 + letterDegree b z
  first + (b+b+1+(tailDegree C e v+tour)+1) + 1

theorem segment_paid (big : 2 ≤ K) (len : p ≤ K^2)
    (hb : Paid K I L b B) (hv : Paid K I L z V)
    (bal : ∀ θ, ExtraCalls.Balanced (U θ) B)
    (ok : Situated D (alphabet U B V p) st B) (fit : walk.length ≤ (K^2)^Boundary.degree 2)
    {pat : Pattern walk.length N} (sz : pat.length = K^tailDegree C e v) (θ) :
    Paid K I L (segmentDegree C e v b z) (segment U B V (suffix (walk:=walk) D B pat) θ) := by
  rw [← Nat.pow_mul] at fit
  have word := Paid.expand (letters_paid big len hb hv bal θ) fit
  have cost : Paid K I L (2*Boundary.degree 2+letterDegree b z) (D.ref θ) := by
    rw [ok.1]
    exact word
  have last := (cost.many (Nat.le_of_eq sz)).transfer (D.keep θ pat)
  exact (((hb.transfer (bal θ)).add hb big).add hv big).add ((hb.add hb big).add last big) big

structure Corrected (S : Fin l → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (tag : Fin q → Nat) (cut : Periods.Test) (U : Θ → PositiveWord l)
    (B V : PositiveWord l) (p : Nat) (Y : Θ → PositiveWord l) : Prop where
  form : Product S J A (alphabet U B V p) (fun θ => evalPositive G S (Y θ))
  balance : ∀ θ θ', ExtraCalls.Balanced (segment U B V Y θ) (segment U B V Y θ')
  restored : ∀ x, branch J A tag cut false x → ∀ θ θ',
    (O x).ψ (evalPositive G S (segment U B V Y θ)) =
    (O x).ψ (evalPositive G S (segment U B V Y θ'))

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (shared branch)
open SWP.ExtraCalls (Keys Balanced)
open SWP.TwoLeaves (Ordinary)
open SWP.LastTree (Response Top)
open SWP.ControlGate (Board)
variable {n l b q r t K C e L z v p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {x : Fin r} {dir : Bool} {P V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {g : Fin n}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.TailRead (Plan alphabet left plain)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}
variable {Y : Θ → PositiveWord l} {θ θ' : Θ}

/-! ## Obtaining the common suffix from the right solution -/

theorem finish_right [Finite Θ] (big : 2 ≤ K) (ore : ModelProbes.SimpleInputs)
    (width : SimultaneousLinear.ClassWidth v)
    (opp : Opposite S O (branch J A tag cut false) U B V p)
    (ok : AtEnd a S E J A tag cut P w false)
    (serve : TwoEnds.Served S E J (Ordinary J tag A cut false)
      (child S E J A tag cut false P K e).req B false)
    (len : p ≤ K^2) (hb : Paid K I L b B) (hv : Paid K I L z V)
    (bal : ∀ θ, ExtraCalls.Balanced (U θ) B) :
    ∃ Y, Corrected S J A tag cut U B V p Y ∧
      ∀ θ, Paid K I L (segmentDegree C e v b z) (segment U B V Y θ) := by
  let Γ := child S E J A tag cut false P K e
  obtain ⟨walk,fit,univ⟩ := tour big
  obtain ⟨st⟩ := Boundary.stops walk
  obtain ⟨D,sit⟩ := schedule (Γ:=Γ) U V p st serve
  have right : Right opp a Γ W walk v := ⟨big,ore,width,⟨w,ok⟩,fit,univ⟩
  obtain ⟨pat,sz,restored⟩ := correct right sit
  refine ⟨suffix (walk:=walk) D B pat,⟨?_,?_,?_⟩,segment_paid big len hb hv bal sit fit sz⟩
  · have clean (i g) (r : Response J Γ.A (Top J Γ.A) (Γ.req i) g) : shared J A g :=
      OneSplit.passes (restricted (tag:=tag) (cut:=cut) (dir:=false) r
        (supported _ _ _ _ _ _ _ _ i))
    simp only [suffix,word_eval_append (G:=G) (S:=S) (B++B)]
    exact (Product.letter plain).mul (Product.fill sit clean pat)
  · have balanced (θ) := Erase.balance sit θ pat
      (show ExtraCalls.Balanced (alphabet U B V p θ left) (alphabet U B V p θ plain)
        from Prepare.join (bal θ) (fun _ => rfl)) V
    intro θ θ'
    rw [segment_eq D U B V p,segment_eq D U B V p]
    have first := balanced θ
    rw [Erase.fixed U B V p θ θ'] at first
    exact fun i => (first i).trans ((balanced θ') i).symm
  intro x hx θ θ'
  rw [segment_eq D U B V p,segment_eq D U B V p]
  exact restored x hx θ θ'

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (shared)
open SWP.ExtraCalls (Keys diff)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e v d p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat} {cut : Periods.Test}
  {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m} {P V : PositiveWord l}
variable {g : Fin n} {u : Naming o T d}
open SWP.TailRead (alphabet left)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l}
open SWP.Erase (ratio)
variable {F : Θ → Fin n} {letters : Θ → Dictionary l 3}
variable {Y : Θ → PositiveWord l} {θ θ' : Θ}

/-! ## Passing equalities and shared tests through the correction -/

theorem relative (G : FinGroup n) (S : Fin l → Fin n) (P V B) :
    diff G S P V = ratio G (diff G S P B) (diff G S V B) := by
  unfold ratio diff
  rw [inv_mul_rev,inv_inv,G.mul_assoc,← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]

theorem Product.compare {R : Fin n → Fin n → Prop} (h : Product S J A letters F)
    (refl : ∀ g, R g g) (mul : ∀ {a b u v}, R a b → R u v → R (G.mul a u) (G.mul b v))
    (eq : ∀ i, R (evalPositive G S (letters θ i)) (evalPositive G S (letters θ' i))) :
    R (F θ) (F θ') := by
  induction h with
  | letter i => exact eq _
  | common g _ => exact refl _
  | mul _ _ p q => exact mul p q

theorem compare_letters {R : Fin n → Fin n → Prop} (refl : ∀ g, R g g)
    (mul : ∀ {a b u v}, R a b → R u v → R (G.mul a u) (G.mul b v))
    (eq : R (evalPositive G S (U θ)) (evalPositive G S (U θ'))) (i) :
    R (evalPositive G S (alphabet U B V p θ i)) (evalPositive G S (alphabet U B V p θ' i)) := by
  by_cases e : i = left
  · subst i
    change R (evalPositive G S (U θ++B)) (evalPositive G S (U θ'++B))
    rw [word_eval_append,word_eval_append]
    exact mul eq (refl _)
  simp only [alphabet,ite_eq_right e]
  exact refl _

namespace Corrected
variable (h : Corrected S J A tag cut U B V p Y)
include h

theorem keep (sharedU : ∀ θ, shared J A (diff G S (U θ) B)) (θ θ') :
    OneSplit.Keeps G S (shared J A) (segment U B V Y θ) (segment U B V Y θ') := by
  have norm := OneSplit.subgroup J A
  let R := fun a b => shared J A (ratio G a b)
  have refl (g) : R g g := by unfold R; rw [Erase.equal]; exact norm.group.1
  have mul {a b u v} (x : R a b) (y : R u v) : R (G.mul a u) (G.mul b v) := by
    unfold R
    rw [Erase.extend]
    exact norm.group.2.1 _ _ x (norm.stable _ trivial _ y)
  have eq : R (evalPositive G S (U θ)) (evalPositive G S (U θ')) := by
    change shared J A (diff G S (U θ) (U θ'))
    rw [relative _ _ _ _ B]
    exact norm.group.2.1 _ _ (sharedU _) (norm.group.2.2 _ (sharedU _))
  have endeq := h.form.compare refl mul (compare_letters (B:=B) (V:=V) (p:=p) refl mul eq)
  have a : OneSplit.Keeps G S (shared J A) (U θ) (U θ') := eq
  have b : OneSplit.Keeps G S (shared J A) (Y θ) (Y θ') := endeq
  exact ((a.join (OneSplit.unchanged norm S B) norm).join (OneSplit.unchanged norm S V) norm).join b norm

theorem agree {x : Fin r}
    (eq : (O x).ψ (diff G S (U θ) B) = (O x).ψ (diff G S (U θ') B)) :
    (O x).ψ (evalPositive G S (segment U B V Y θ)) =
    (O x).ψ (evalPositive G S (segment U B V Y θ')) := by
  let R := fun a b => (O x).ψ a = (O x).ψ b
  have refl (g) : R g g := rfl
  have mul {a b u v} (i : R a b) (j : R u v) : R (G.mul a u) (G.mul b v) := by
    unfold R at *
    rw [(O x).node.action.map_mul,(O x).node.action.map_mul,i,j]
  have same : R (evalPositive G S (U θ)) (evalPositive G S (U θ')) := by
    apply (ExtraCalls.passed (P:=U θ) (Q₀:=U θ') (S:=S) (O x).node.action).mp
    rw [relative _ _ _ _ B,ratio,(O x).node.action.map_mul,(O x).node.action.inv,eq,
      (O x).A.mul_inv]
  have endeq := h.form.compare refl mul (compare_letters (B:=B) (V:=V) (p:=p) refl mul same)
  simp only [segment,word_eval_append]
  exact mul (mul (mul same (refl _)) (refl _)) endeq

end Corrected

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n m b r t K C e d p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {a : Book lab e t}
  {j : Fin M.size} {o : Orbit G steps} {T : FinGroup m}
open SWP.BaseAction (base)
open SWP.EdgeRead (target)
variable {g : Fin n} {u : Naming o T d}
open SWP.Names (Vec Outside)
open SWP.Erase (ratio)
open SWP.EdgeRead (frame target_mul target_perm)
variable {xs : Fin p → Fin d} {f₀ f₁ : Vec m p → Fin n}

/-! ## Coordinate dependence in products fixing the cycle -/

def zero (T : FinGroup m) (p : Nat) : Vec m p := fun _ => T.one

def change (G : FinGroup n) (T : FinGroup m) (f : Vec m p → Fin n) (Q) :=
  ratio G (f Q) (f (zero T p))

theorem frame_unit (u : Naming o T d) (g i) : frame u.act u.spin g i T.one = T.one :=
  (show KernelTests.Hom T T (frame u.act u.spin g i) from
    (EdgeRead.frame_auto u.wreath g i).mul).one

theorem coord_unit (u : Naming o T d) (i) : u.π i G.one = T.one :=
  Section.Hom.one (u.coords.onto i).mul u.coords.normal.group

theorem outside {g : Fin n} (hit : ∀ k, ∃ j, target u.act g (xs j) = xs k)
    {i} (miss : Outside xs i) : Outside xs (target u.act g i) := by
  intro k e
  obtain ⟨j,hj⟩ := hit k
  exact miss j (target_perm u.act g _ _ (e.trans hj.symm))

/-- In the suffix the coordinate at each cycle position depends only on the
entry supplied at that position. All other coordinates are unchanged. -/
structure Local (u : Naming o T d) (xs : Fin p → Fin d) (f : Vec m p → Fin n) : Prop where
  fixes : ∀ i, target u.act (f (zero T p)) (xs i) = xs i
  mem : ∀ Q, base o (change G T f Q)
  same : ∀ Q Q' i, Q i = Q' i →
    u.π (xs i) (change G T f Q) = u.π (xs i) (change G T f Q')
  off : ∀ Q j, Outside xs j → u.π j (change G T f Q) = T.one

namespace Local

theorem const (fixes : ∀ i, target u.act g (xs i) = xs i) :
    Local u xs (fun _ => g) := by
  refine ⟨fixes,?_,fun _ _ _ _ => rfl,?_⟩
  · intro Q
    rw [change,Erase.equal]
    exact u.coords.normal.group.1
  intro Q i _
  rw [change,Erase.equal,coord_unit]

theorem mul (a : Local u xs f₀) (b : Local u xs f₁) :
    Local u xs (fun Q => G.mul (f₀ Q) (f₁ Q)) := by
  let f := fun Q => G.mul (f₀ Q) (f₁ Q)
  have eq (Q) : change G T f Q = G.mul (change G T f₀ Q)
      (conjugate G (f₀ (zero T p)) (change G T f₁ Q)) := Erase.extend _ _ _ _ _
  have right (Q) := u.coords.normal.stable (f₀ (zero T p)) trivial _ (b.mem Q)
  have project (Q i) : u.π i (change G T f Q) =
      T.mul (u.π i (change G T f₀ Q)) (frame u.act u.spin (f₀ (zero T p)) i
        (u.π (target u.act (f₀ (zero T p)) i) (change G T f₁ Q))) := by
    rw [eq,(u.coords.onto _).mul _ _ (a.mem Q) (right Q),EdgeRead.frame_eq u.law _ _ _ (b.mem Q)]
  change Local u xs f
  constructor
  · intro i
    dsimp only [f]
    rw [target_mul,a.fixes,b.fixes]
  · intro Q
    rw [eq]
    exact u.coords.normal.group.2.1 _ _ (a.mem _) (right _)
  · intro Q Q' i e
    rw [project,project,a.fixes,a.same Q Q' i e,b.same Q Q' i e]
  intro Q j miss
  rw [project,a.off Q j miss,b.off Q _ (outside (fun k => ⟨k,a.fixes k⟩) miss),
    frame_unit,T.one_mul]

end Local

end

end SWP.RootMix
