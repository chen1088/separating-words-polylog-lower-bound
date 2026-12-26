import SWP.S08OrbitComparisons.Root.Trials.Stock

/-! # The two halves of a trial -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (live shared branch)
open SWP.ExtraCalls (Keys Variant diff)
open SWP.ControlGate (Board)
open SWP.RootBatch (Naming)
open SWP.WordMerge (copies)
variable {n l m q r t K C e L h s z v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {o : Orbit G steps}
  {T : FinGroup m} {dir : Bool} {P V : PositiveWord l}
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
open SWP.BaseAction (base)
open SWP.EdgeRead (target)
variable {g : Fin n} {u : Naming o T d}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
variable {wait : Nat} {y : Fin d} {R : Region M own j d}
variable {B : PositiveWord l} {U : Ink (M.fee j).model.size t p → PositiveWord l}

theorem fixed (u : Naming o T d) (hg : base o g) (i) : target u.act g i = i :=
  u.node.inside (u.coords.normal.group.2.2 _ hg) i

theorem based (cat : Earlier.Catalogue O) (fam : LastTree.Family J A)
    (hx : live J A x) (h : shared J A g) : base (O x) g := by
  have pass : ExtraCalls.Passed O x g := by
    constructor
    · intro y prior
      have e := ExtraCalls.simple J prior
      exact h.1 _ ⟨fam.closed hx.2.1.1 e,TwoLeaves.below hx.2.1.1 e⟩
        (fun act => act.2.2 _ hx.2.1 e)
    intro i hi
    have e := ExtraCalls.auxiliary J hi
    exact h.2 _ _ hi ⟨fam.closed hx.2.1.1 e,TwoLeaves.below hx.2.1.1 e⟩
  obtain ⟨y,hy,ey⟩ := pass.image cat
  exact ⟨_,y,hy,ey,fun _ => rfl⟩

def halfDegree (h s z e v : Nat) :=
  let a := 10+returnDegree h s z e v
  Trials.repeats (e+3) v + (2+(a+z+1)+a+1)

def half (P V : PositiveWord l) (wait p K e v : Nat) :=
  copies (Trials.unit P V wait p) (Trials.count K (e+3) v (K^e))

theorem bound_count (big : 2 ≤ K) (e v) :
    1 ≤ Trials.count K (e+3) v (K^e) ∧
      Trials.count K (e+3) v (K^e) ≤ K^Trials.repeats (e+3) v :=
  Trials.count_bound big
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) big) (by omega)) v

theorem half_paid (big : 2 ≤ K) (hp : Paid K I L (returnDegree h s z e v) P)
    (hv : Paid K I L z V) (len : wait ≤ K^10) (fit : p ≤ K^2) :
    Paid K I L (halfDegree h s z e v) (half P V wait p K e v) :=
  ((((hp.many len).add hv big).many fit).add (hp.many len) big).many
    (bound_count big e v).2

theorem Good.freeze (ok : Good u S P V wait y p) (K e v) (k : Fin p) :
    let B := half P V wait p K e v
    let i := path u (evalPositive G S V) y p k
    target u.act (evalPositive G S (B++B)) i = i := by
  dsimp only [half]
  rw [← Trials.halves]
  exact (ok.along k).1.fixed _

structure Left (w : Spacers (G:=G) S W V p) (a : Book lab e t)
    (R : Region M (branch J A tag cut true) j d) (E : Dictionary 2 l)
    (P : PositiveWord l) (wait : Nat) (y : Fin d) (B : PositiveWord l)
    (U : Ink (M.fee j).model.size t p → PositiveWord l) : Prop where
  same : ∀ θ, Variant E (U θ) B
  keep : ∀ θ, shared J A (diff G S (U θ) B)
  value : ∀ x, branch J A tag cut true x → ∀ θ,
    (O x).ψ (diff G S (U θ) B) = want w a R P wait y θ x
  freeze : ∀ x (hx : Here M (branch J A tag cut true) j d x),
    Good (named lab hx) S P V wait y p → ∀ k : Fin p,
      let u := named lab hx
      let i := path u (evalPositive G S V) y p k
      target u.act (evalPositive G S (B++B)) i = i

theorem halves (big : 2 ≤ K) (ore : ModelProbes.SimpleInputs) (width : SimultaneousLinear.ClassWidth v)
    (ok : AtEnd a S E J A tag cut P w true) (fit : p ≤ K^2)
    (pos : 0 < wait) (R : Region M (branch J A tag cut true) j d) (y : Fin d) :
    let B := half P V wait p K e v
    let Γ := child S E J A tag cut false P K e
    (∃ U, Left w a R E P wait y B U) ∧ TwoEnds.Served S E J Γ.A Γ.req B false := by
  have good : 0 < K := Nat.lt_of_lt_of_le (by decide) big
  have bound := Nat.le_trans (Trials.period_fit big fit)
    (Nat.pow_le_pow_right good (show 3 ≤ e+3 by omega))
  let Γ := child S E J A tag cut true P K e
  have ready : Ready w a Γ (branch J A tag cut true) := ok
  obtain ⟨i,hi⟩ := ready.available.1
  have words (θ) := Trials.realize (stated ready big ore R P wait y θ) big width bound pos
    (served _ _ _ _ true _ _ _) ⟨i,fun _ _ => hi _⟩
  choose U var resp using words
  have kept (θ) := restricted (A:=A) (tag:=tag) (cut:=cut) (dir:=true) (resp θ)
    (fun _ no => want_off (fun h => no h.1))
  refine ⟨⟨U,var,fun θ => OneSplit.passes (kept θ),fun x hx θ => (kept θ).selected _ hx,
    fun _ _ h => h.freeze K e v⟩,?_⟩
  exact TailRead.half (Γ:=child S E J A tag cut false P K e) (served _ _ _ _ false _ _ _)
    pos (bound_count big e v).1 V p

end

section
open SWP.AltInvert (Dictionary expand)
open SWP.ControlGate (Board)
variable {n l b q r K e L z v p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {S : Fin l → Fin n} {E : Dictionary 2 l} {A : Fin q → Prop}
  {V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.TailRead (Plan Situated alphabet)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}

/-! ## A common right probe plan indexed by the left requests -/

theorem tour (big : 2 ≤ K) :
    ∃ walk : PositiveWord 3, walk.length ≤ (K^2)^Boundary.degree 2 ∧
      Transport.Universal (K^2) walk := by
  have four : 4 ≤ K^2 := Nat.pow_le_pow_left big 2
  have large : 2 ≤ K^2 := by omega
  obtain ⟨w,len,ok⟩ := Transport.tour (show 0 < K^2 by omega) (by decide : 0 < 3)
  exact ⟨w,Nat.le_trans len (Boundary.budget large
    (Nat.le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_left large 2))),ok⟩

/-- Reindex the finite plan without charging for the number of tuples.
The same slots and right variants are used in every row. -/
theorem schedule [Finite Θ] (U : Θ → PositiveWord l) (V p) (st : Stops walk)
    (serve : TwoEnds.Served S E Γ.Z Γ.A Γ.req B false) :
    ∃ D : Plan Γ S E Θ walk.length, Situated D (alphabet U B V p) st B := by
  classical
  let _ := Fintype.ofFinite Θ
  let code := Fintype.equivFin Θ
  let F := fun i => U (code.symm i)
  obtain ⟨R,ref,go,v,hv,slots⟩ := TailRead.make (Γ:=Γ) (TailRead.common F B V p) st serve
  let D : Plan Γ S E Θ walk.length :=
    ⟨R.index,fun θ => R.ref (code θ),fun θ => R.go (code θ),
      fun θ => R.put (code θ),fun θ => R.actual (code θ)⟩
  have eq (θ) : alphabet F B V p (code θ) = alphabet U B V p θ := by
    funext i
    simp only [alphabet,F,Equiv.symm_apply_apply]
  refine ⟨D,fun θ => (ref _).trans (congrArg (fun L => expand L walk) (eq θ)),?_,v,hv,?_⟩
  · intro θ i
    change R.go (code θ) i = _
    rw [go,TailRead.PlaceAt,TailRead.PlaceAt,eq]
  intro θ i
  obtain ⟨b,z,hit,stop,e⟩ := slots (code θ) i
  rw [eq] at stop
  exact ⟨b,z,hit,stop,e⟩

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (diff)
open SWP.ControlGate (Board)
open SWP.RootBatch (Naming)
variable {n l m q r t K C e L z d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {j : Fin M.size} {x : Fin r} {o : Orbit G steps}
  {T : FinGroup m} {V : PositiveWord l}
variable {own : Fin r → Prop}
open SWP.BaseAction (base)
variable {g : Fin n} {u : Naming o T d}
variable {Γ : Board O q N}
open SWP.TailRead (Plan alphabet left plain)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {D : Plan Γ S E Θ walk.length}

/-! ## Right orbit data before the correction -/

structure Opposite (S : Fin l → Fin n) (O : Fin r → Orbit G steps) (own : Fin r → Prop)
    (U : Θ → PositiveWord l) (B V : PositiveWord l) (p : Nat) : Prop where
  prime : Periods.Prime p
  miss : ∀ x, own x → RootCycle.Misses (O x) (evalPositive G S V) p 0
  change : ∀ x, own x → ∀ θ, base (O x) (diff G S (U θ) B)

namespace Opposite
variable (h : Opposite (G:=G) S O own U B V p)

include h in
theorem undo (hx : own x) (θ) :
    let L := Erase.values G S (alphabet U B V p θ)
    base (O x) (Erase.undo G (L left) (L plain)) := by
  have eq : evalPositive G S (U θ ++ B) =
      G.mul (diff G S (U θ) B) (evalPositive G S (B++B)) := by
    rw [diff,word_eval_append,word_eval_append,G.mul_assoc,
      ← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]
  change base (O x) (Erase.undo G (evalPositive G S (U θ ++ B)) (evalPositive G S (B++B)))
  rw [eq,Erase.undo_left]
  exact (BaseAction.normal _).group.2.2 _ (h.change x hx θ)

noncomputable def atOrbit (h : Opposite (G:=G) S O own U B V p)
    (a : Book lab e t) (i : Fin d) (θ : Θ) (z : {x // Here M own j d x}) :
    Erase.World d (group M j) (a.offers j).probes p :=
  let u := named lab z.property
  ⟨⟨n,G,u.act,u.spin,tables a z.property,Erase.values G S (alphabet U B V p θ),i⟩,
    base (O z.val),u.π,u.coords,u.law,evalPositive G S V,
    TailRead.power_edge U B V p θ G S,(h.miss _ z.property.1).destinations h.prime u,
    h.undo z.property.1 θ⟩

noncomputable def world (h : Opposite (G:=G) S O own U B V p)
    (a : Book lab e t) (R : Region M own j d) (i : Fin d) (ω : Θ × Fin r) :=
  h.atOrbit a i ω.1 (R.sample ω.2)

include h in
theorem source (av : Available a Γ own) (R : Region M own j d) (i : Fin d) :
    TailRead.Source Γ S (alphabet U B V p) (R.place a i) (fun ω => (h.world a R i ω).D) := by
  intro k z
  refine ⟨_,(av.2 R k).full z,?_⟩
  intro θ x _
  by_cases hx : Here M own j d x
  · simp only [world,R.sample_eq hx]
    let u := named lab hx
    obtain ⟨g,hg,eq,c⟩ := placed R a hx k ((a.offers j).probes z)
    exact .inr ⟨id,u.π,base (O x),(O x).ψ,g,fun _ _ => rfl,(O x).node.action.map_mul,
      fun _ => rfl,fun _ => rfl,normal (O x),u.law,hg,eq,c,place_action R a hx i⟩
  exact .inl (R.away a i hx)

end Opposite

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.ControlGate (Stock Board)
variable {n l b q r t K C e h z d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {j : Fin M.size} {x : Fin r} {V : PositiveWord l}
open SWP.CosetReader (Wire)
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l}
variable {opp : Opposite S O own U B V p}

/-! ## Reading both directions of the spacer from the right child -/

theorem Opposite.record (opp : Opposite S O own U B V p) (ok : Ready w a Γ own)
    (R : Region M own j d) (i : Fin d) :
    ∃ ι : Type, ∃ input : Fin r → ι → Bool,
      Stock Γ (R.place a i) (a.offers j).probes input ∧
      Erase.Spacer (opp.world a R i) input 0 := by
  classical
  let X := w.scene a R i
  let ι := {F : Fin r → Prop // TwoEnds.Bit X F}
  let input := fun x (f : ι) => decide (f.val x)
  have known (F : Fin r → Prop) (test : TwoEnds.Bit X F) :
      Wire (fun ω : Θ × Fin r => input ω.2) 0 (fun ω => F ω.2) :=
    (Wire.bit _ (⟨F,test⟩ : ι)).congr (fun _ =>
      ⟨fun b => of_decide_eq_true b,fun b => decide_eq_true b⟩)
  have tests (k : ι) : TwoEnds.Bit X (fun x => input x k = true) := by
    have eq : (fun x => input x k = true) = k.val := by
      funext x
      exact propext ⟨fun b => of_decide_eq_true b,fun b => decide_eq_true b⟩
    rw [eq]
    exact k.property
  obtain ⟨b,eq⟩ := w.contains opp.prime.pos
  refine ⟨ι,input,ok.tests R i input tests,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j k
    have h := known _ (.point b j k)
    simp only [TwoEnds.Scene.table,eq] at h
    exact h
  · intro j y z
    have h := known _ (.label b j y z)
    simp only [TwoEnds.Scene.table,eq] at h
    exact h
  · intro j k
    have h := known _ (.inversePoint b j k)
    simp only [TwoEnds.Scene.back,eq] at h
    exact h
  intro j y z
  have h := known _ (.inverseLabel b j y z)
  simp only [TwoEnds.Scene.back,eq] at h
  exact h

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ControlGate (Board)
variable {n l m b q r t K C e h v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {j : Fin M.size} {V : PositiveWord l}
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p} {Γ : Board O q N}
open SWP.TailRead (Plan Situated alphabet)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}
variable {opp : Opposite S O own U B V p}

/-! ## Charging the right correction at one coordinate -/

def readDegree (e v : Nat) := e+v+3+Boundary.degree 2

def sliceDegree (e v : Nat) := 2*Erase.totalPower (readDegree e v) (readDegree e v)

structure Right (opp : Opposite S O own U B V p) (a : Book lab e t)
    (Γ : Board O q N) (W : Fin c → PositiveWord l)
    (walk : PositiveWord 3) (v : Nat) : Prop where
  big : 2 ≤ K
  ore : ModelProbes.SimpleInputs
  width : SimultaneousLinear.ClassWidth v
  ready : ∃ w : Spacers (G:=G) S W V p, Ready w a Γ own
  len : walk.length ≤ (K^2)^Boundary.degree 2
  all : Transport.Universal (K^2) walk

theorem Right.slice (h : Right opp a Γ W walk v) (ok : Situated D (alphabet U B V p) st B)
    (R : Region M own j d) (i : Fin d) (n : Nat) :
    D.Written (K^sliceDegree e v) (Erase.slice (opp.world a R i) (R.place a i) walk n) := by
  obtain ⟨w,ready⟩ := h.ready
  let _ := (a.offers j).cases
  obtain ⟨b,len,data⟩ := (a.offers j).data.reader
  obtain ⟨k,small,f,cover⟩ := outer M j
  have simple := (M.fee j).model.simple
  let H := readDegree e v
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) h.big
  have le : K ≤ K^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have big := Nat.le_trans h.big le
  have grow {d : Nat} (m : d ≤ H) : K^d ≤ (K^2)^H :=
    Nat.le_trans (Nat.pow_le_pow_right pos m) (Nat.pow_le_pow_left le H)
  have cost := grow (show e ≤ H by unfold H readDegree; omega)
  have bnd := Nat.le_trans len cost
  have count := Nat.le_trans data.count bnd
  have dim := Nat.le_trans (R.size lab) (grow (show 2 ≤ H by unfold H readDegree; omega))
  have outer := Nat.le_trans small (grow (show 3 ≤ H by unfold H readDegree; omega))
  have width : v ≤ (K^2)^H := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left h.big v)
      (grow (show v ≤ H by unfold H readDegree; omega)))
  have walkFit := Nat.le_trans h.len (Nat.pow_le_pow_right (Nat.pow_pos pos)
    (show Boundary.degree 2 ≤ H by unfold H readDegree; omega))
  have bits := Successive.scale_le (DyadicCalendar.ceilLog_spec (K^2)).1 H
  have inp : Erase.Inputs Γ S (alphabet U B V p) (R.place a i) (a.offers j).probes
      (opp.world a R i) walk (K^2) H H :=
    ⟨b,v,K^e,H*DyadicCalendar.ceilLog (K^2),0,k,f,cover,data,(h.ore simple).2.2,h.width,
      (a.offers j).data.powers,opp.source ready.available R i,R.size lab,
      Nat.le_trans dim bits,Nat.le_trans count bits,Nat.le_trans walkFit bits,
      bnd,width,count,cost,dim,outer,⟨Nat.zero_le _⟩,⟨Nat.le_refl _⟩,opp.record ready R i⟩
  rw [sliceDegree,Nat.pow_mul]
  exact inp.spell big walkFit h.all ok simple n

end

section
open SWP.AltInvert (Dictionary)
open SWP.ControlGate (Values Board)
variable {n l b q r L h d N : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {S : Fin l → Fin n} {E : Dictionary 2 l} {A : Fin q → Prop} {x : Fin r}
variable {own : Fin r → Prop}
variable {g : Fin n}
variable {Γ : Board O q N}
open SWP.TailRead (Plan)
variable {Θ : Type}
open SWP.ControlGate (stack)
variable {D' : Plan Γ S E Θ b}

/-! ## Combining common patterns over a partition -/

theorem concatenate {F : Fin d → Θ → Values O} (each : ∀ i, D'.Written L (F i)) :
    D'.Written (d*L) (fun θ => stack O ((List.finRange d).map (fun i => F i θ))) := by
  have aux (is : List (Fin d)) :
      D'.Written (is.length*L) (fun θ => stack O (is.map (fun i => F i θ))) := by
    induction is with
    | nil => exact Erase.idle _ _
    | cons i is ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Erase.join (each i) ih
  simpa only [List.length_finRange] using aux (List.finRange d)

noncomputable def masked (O : Fin r → Orbit G steps) (own : Fin r → Prop) (g : Θ → Fin n)
    (θ : Θ) : Values O := by
  classical
  exact fun x => if own x then (O x).ψ (g θ) else (O x).A.one

theorem divide {g : Θ → Fin n} {sub : Fin d → Fin r → Prop} (ix : Fin r → Fin d)
    (cover : ∀ i x, sub i x ↔ own x ∧ ix x = i)
    (each : ∀ i, D'.Written L (masked O (sub i) g)) :
    D'.Written (d*L) (masked O own g) := by
  apply Erase.rewrite_values (concatenate each)
  intro θ x _
  by_cases on : own x
  · have eq := solo (x:=x) (F:=fun i => masked O (sub i) g θ)
      (List.nodup_finRange d) (List.mem_finRange (ix x))
      (fun k ne => ite_eq_right (fun h => ne ((cover _ _).mp h).2.symm))
    exact eq.trans (by rw [masked,masked,ite_eq_left ((cover _ _).mpr ⟨on,rfl⟩),ite_eq_left on])
  rw [masked,ite_eq_right on]
  exact quiet _ (fun _ _ => ite_eq_right (fun h => on ((cover _ _).mp h).1))

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ControlGate (Board)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e h z v d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {j : Fin M.size} {x : Fin r} {o : Orbit G steps}
  {T : FinGroup m} {V : PositiveWord l}
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
open SWP.BaseAction (base)
open SWP.ReadingShift (singleton)
variable {u : Naming o T d}
variable {Γ : Board O q N}
open SWP.TailRead (Plan Situated alphabet)
open SWP.Boundary (Stops)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l} {walk : PositiveWord 3}
  {st : Stops walk} {D : Plan Γ S E Θ walk.length}
variable {opp : Opposite S O own U B V p}
open SWP.Erase (Z)

/-! ## Correcting every coordinate in one model and orbit size -/

theorem Opposite.project (opp : Opposite S O own U B V p) (a : Book lab e t)
    (i : Fin d) (hx : Here M own j d x) (θ walk n) :
    let X := opp.atOrbit a i θ ⟨x,hx⟩
    Z G S (alphabet U B V p θ) V walk n = X.targetValue walk n :=
  @Erase.projection _ _ _ _ _ _ G _ S _ V (opp.atOrbit a i θ ⟨x,hx⟩)
    (alphabet U B V p θ) id (fun _ _ => rfl) rfl (fun _ => rfl) walk n

theorem Opposite.coordinate (opp : Opposite S O own U B V p) (a : Book lab e t)
    (R : Region M own j d) (i : Fin d) (hx : Here M own j d x) (θ walk n) :
    let z := Z G S (alphabet U B V p θ) V walk n
    At (named lab hx) (Erase.slice (opp.world a R i) (R.place a i) walk n θ x)
      (singleton (group M j) i ((named lab hx).π i z)) := by
  dsimp only [Erase.slice,Opposite.world]
  rw [R.sample_eq hx,opp.project a i hx]
  exact placed R a hx i _

theorem Right.region (h : Right opp a Γ W walk v) (ok : Situated D (alphabet U B V p) st B)
    (j : Fin M.size) (d n : Nat) :
    D.Written (K^(2+sliceDegree e v))
      (masked O (Here M own j d) (fun θ => Z G S (alphabet U B V p θ) V walk n)) := by
  by_cases hit : Region M own j d
  · have b := concatenate (fun i => h.slice ok hit i n)
    rw [Nat.pow_add]
    apply Erase.shorter _ (Nat.mul_le_mul_right _ (hit.size lab))
    apply Erase.rewrite_values b
    intro θ x _
    by_cases hx : Here M own j d x
    · rw [masked,ite_eq_left hx]
      let z := Z G S (alphabet U B V p θ) V walk n
      have bz : base (O x) z := by
        let i : Fin d := ⟨0,hit.pos lab⟩
        unfold z
        rw [opp.project a i hx]
        exact (opp.atOrbit a i θ ⟨x,hx⟩).answer walk n
      have all := collect (u:=named lab hx) (f:=fun i => (named lab hx).π i z)
        (F:=fun i => Erase.slice (opp.world a hit i) (hit.place a i) walk n θ)
        (fun i => opp.coordinate a hit i hx θ walk n)
      exact all.eq ⟨z,bz,rfl,fun _ => rfl⟩
    rw [masked,ite_eq_right hx]
    exact quiet _ (fun i _ => hit.away a i hx _)
  apply Erase.rewrite_values (Erase.idle D _)
  intro θ x _
  rw [masked,ite_eq_right (fun hx => hit ⟨x,hx⟩)]
  rfl

end

end SWP.RootMix
