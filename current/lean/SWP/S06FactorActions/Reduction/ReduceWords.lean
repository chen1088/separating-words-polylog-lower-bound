import SWP.S04Periods.AbelianImages
import SWP.S08OrbitComparisons.Branches.SingleSplit
import SWP.S06FactorActions.Schedules.Termination

/-! # The common simple-test kernel and passage through a simple level -/

namespace SWP.Reduce
open SWP.PositiveWalk SWP.Counting
open SWP.Section (NormalIn Hom)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Derived Model Step term rounds)
open SWP.OrbitPull (series series_group)
open SWP.Earlier (Orbit Catalogue)
variable {a b c d e f h k l m n p q r s t u v B L : Nat} {G : FinGroup n} {T : FinGroup m}
  {H D : Fin n → Prop} {x y z g : Fin n} {π : Fin n → Fin m} {steps : List Step}
  {O : Fin b → Orbit G steps} {A₀ B₀ : Nat → List Model} {i j : Nat} {mods : List Model}
  {W : Fin a → Fin n} {P V : PositiveWord a}
open SWP.OrbitBudget (entry)
open SWP.OrbitTests (step_eq)

def kernel (O : Fin b → Orbit G steps) (x) := ∀ j, (O j).ψ x = (O j).A.one

instance kernelDec (O : Fin b → Orbit G steps) : DecidablePred (kernel O) :=
  fun x => Prepare.all_dec (fun j => (O j).ψ x = (O j).A.one)

theorem normal (O : Fin b → Orbit G steps) : NormalIn G Whole (kernel O) := by
  refine ⟨⟨fun j => (O j).node.action.one,?_,?_⟩,fun _ _ => trivial,?_⟩
  · intro x y hx hy j
    rw [(O j).node.action.map_mul,hx,hy,(O j).A.one_mul]
  · intro x hx j
    rw [(O j).node.action.inv,hx,inv_one]
  intro g _ x hx j
  rw [(O j).node.action.conj,hx,conjugate_identity]

theorem passes (cat : Catalogue O) (inD : kernel O x)
    (lev : entry steps i = some (.simple mods)) (hx : term G steps i x) :
    term G steps (i+1) x := by
  rw [step_eq G lev]
  refine ⟨hx,?_⟩
  intro T mem ρ ep
  obtain ⟨j,_,a⟩ := cat i T ρ ⟨mods,lev,mem⟩ ep
  have law : Hom G (term G steps i) T.group ρ := ep.mul
  apply Mixed.center T.simple
  intro z
  obtain ⟨y,hy,rfl⟩ := ep.surj z
  rw [← law.conj (Schedule.term_normal G steps i).group hx hy]
  exact a.fixed (inD j) ep _ hy

/-! ## Only derived steps contribute to the derived length -/

def fee : Step → Nat
  | .derived => 1
  | .simple _ => 0

def cost : List Step → Nat
  | [] => 0
  | a::l => fee a + cost l

theorem cost_append (l w) : cost (l++w) = cost l + cost w := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => rw [List.cons_append,cost,cost,ih,Nat.add_assoc]

theorem cost_rounds (A B : Nat → List Model) (t) : cost (rounds A B t) = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rounds,cost_append,ih];rfl

theorem after_prefix (l : List Step) (a : Step) (r) :
    entry (l ++ a::r) l.length = some a := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem progress (cat : Catalogue O) {a : Step} (e : entry steps i = some a)
    (h : ∀ x, series G (kernel O) t x → term G steps i x) :
    ∀ x, series G (kernel O) (t+fee a) x → term G steps (i+1) x := by
  cases a with
  | simple l =>
    intro x hx
    exact passes cat (OrbitPull.series_sub (normal O).group t x hx) e (h x hx)
  | derived =>
    intro x hx
    rw [step_eq G e]
    exact Schedule.derived_into (f:=id) (series_group (normal O).group t)
      (fun _ _ _ _ => rfl) h hx

theorem reassociate {α : Type} (l p q : List α) : (l++p)++q = l++(p++q) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (List.cons i) ih

theorem traverse (cat : Catalogue O) (l p : List Step)
    (e : steps = l++p)
    (h : ∀ x, series G (kernel O) t x → term G steps l.length x) :
    ∀ x, series G (kernel O) (t+cost p) x → term G steps steps.length x := by
  induction p generalizing l t with
  | nil =>
    have eq : steps.length = l.length := by rw [e,List.length_append];rfl
    rw [eq]
    exact h
  | cons a p ih =>
    have pos : entry steps l.length = some a := by rw [e];exact after_prefix _ _ _
    have eq : steps = (l++[a])++p := by rw [reassociate];exact e
    rw [cost,← Nat.add_assoc]
    apply ih (l++[a]) eq
    rw [List.length_append]
    exact progress cat pos h

theorem survives (cat : Catalogue O) (hx : series G (kernel O) (cost steps) x) :
    term G steps steps.length x := by
  have e := traverse (t:=0) cat [] steps rfl (fun _ _ => trivial)
  rw [Nat.zero_add] at e
  exact e x hx

section
open SWP.Schedule (Maps)
variable {D₀ : Fin m → Prop}

/-! ## Solubility of the kernel in each transition group -/

theorem image_series (a : Maps G D T D₀ π) (j) :
    Maps G (series G D j) T (series T D₀ j) π := by
  induction j with
  | zero => exact a
  | succ j ih => exact ih.derived

theorem series_normal (h : NormalIn G Whole H) (j) : NormalIn G Whole (series G H j) :=
  ⟨series_group h.group j,fun _ _ => trivial,
    fun _ z => (image_series (Schedule.conjugation (whole_subgroup _) h z) j).into⟩

theorem projected (h : NormalIn G Whole H) (ep : Epi G T π) :
    NormalIn T Whole (Image π H) ∧ Maps G H T (Image π H) π := by
  have e : Onto G Whole T π := ⟨fun x y _ _ => ep.map_mul x y,fun t => by
    obtain ⟨x,e⟩ := ep.onto t
    exact ⟨x,trivial,e⟩⟩
  have a := h.image (whole_subgroup G) e
  exact ⟨⟨a.1,fun _ _ => trivial,fun g _ z => (a.2 g z).mpr⟩,
    h.group,a.1,fun _ _ _ _ => ep.map_mul _ _,fun x h => ⟨x,h,rfl⟩,fun _ h => h⟩

def Vanishes (G : FinGroup n) (H : Fin n → Prop) (t : Nat) :=
  ∀ x, series G H t x → x = G.one

theorem Vanishes.image (a : Vanishes G H t) (h : NormalIn G Whole H) (ep : Epi G T π) :
    Vanishes T (Image π H) t := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (image_series (projected h ep).2 t).onto x hx
  rw [a y hy,ep.one]

theorem total (cat : Catalogue O)
    (end₀ : ∀ x, term G steps steps.length x → x = G.one) :
    Vanishes G (kernel O) (cost steps) :=
  fun x hx => end₀ x (survives cat hx)

theorem soluble {O : Fin b → Orbit G (rounds A₀ B₀ (DyadicCalendar.rounds k))}
    (input : Series.ProductInput) (all : Termination.Assignments G k A₀ B₀) (cat : Catalogue O) :
    Vanishes G (kernel O) (DyadicCalendar.rounds k) := by
  have e : ∀ x, term G (rounds A₀ B₀ (DyadicCalendar.rounds k))
      (rounds A₀ B₀ (DyadicCalendar.rounds k)).length x → x = G.one := by
    rw [Schedule.round_length]
    exact fun x => (Termination.termination input all x).mp
  have v := total cat e
  rw [cost_rounds] at v
  exact v

end

section
open SWP.Schedule (Maps)
variable {D₀ : Fin m → Prop}
open SWP.Abelian (AddGroup MapHom FiniteAction conjSeq maskList sumList recordLen ones)
open SWP.Section (normal_pull)

/-! ## Numbered abelian quotients on a subgroup without quotient axioms -/

theorem factor [DecidablePred H] [DecidablePred D] (h : FiniteSubgroup G H) (w : NormalIn G H D) :
    ∃ m, ∃ T : FinGroup m, ∃ π, Onto G H T π ∧ ∀ x, H x → (π x = T.one ↔ D x) := by
  obtain ⟨B,f,d,num,hom⟩ := Section.subgroup h
  let _ : DecidablePred (fun i => D (f i)) := fun i => inferInstanceAs (Decidable (D (f i)))
  obtain ⟨m,T,p,e,k⟩ := Subnormal.quotient (normal_pull num hom w)
  refine ⟨m,T,fun x => p (d x),⟨?_,?_⟩,?_⟩
  · intro x y hx hy
    have a : d (G.mul x y) = B.mul (d x) (d y) := by
      apply num.inj
      rw [num.decode _ (h.2.1 _ _ hx hy),hom,num.decode x hx,num.decode y hy]
    rw [a,e.map_mul]
  · intro t
    obtain ⟨i,rfl⟩ := e.onto t
    exact ⟨f i,num.valid i,congrArg p (num.encode i)⟩
  intro x hx
  have a := k (d x)
  rw [num.decode _ hx] at a
  exact a

theorem abelianize [DecidablePred H] (h : FiniteSubgroup G H) :
    ∃ m, ∃ B : Abelian.AddGroup (Fin m), ∃ p : MapHom G H (Fin m) B,
      ∀ x y, H x → H y → p.map x = p.map y → Derived G H (G.mul x (G.inv y)) := by
  obtain ⟨m,T,p,e,k⟩ := factor h (Schedule.derived_normal h)
  have u : Hom G H T p := e.mul
  have swap (i j) : T.mul i j = T.mul j i := by
    obtain ⟨x,hx,rfl⟩ := e.surj i
    obtain ⟨y,hy,rfl⟩ := e.surj j
    have a := Schedule.derived_mem (G:=G) hx hy
    apply (SimpleQuotients.comm_one _ _ _).mp
    rw [← Schedule.comm_map h u hx hy]
    exact (k _ (Schedule.derived_sub h _ a)).mpr a
  refine ⟨m,Abelian.AddGroup.ofTable T swap,
    ⟨p,u.one h,e.mul⟩,?_⟩
  intro x y hx hy a
  apply (k _ (h.2.1 _ _ hx (h.2.2 _ hy))).mp
  rw [e.mul _ _ hx (h.2.2 _ hy),u.inv h hy]
  exact (SimpleQuotients.ratio_one T _ _).mpr a

end

section
open SWP.Schedule (Maps)
variable {D₀ : Fin m → Prop}
open SWP.Abelian (AddGroup MapHom FiniteAction conjSeq maskList sumList recordLen ones)
open SWP.Section (normal_pull)
variable {I J : List Bool}
open SWP.Abelian (conjPow powG)
open SWP.ExtraCalls (Balanced)
open SWP.WordMerge (count)

/-! ## Uniform Boolean slot patterns in increasing position order -/

structure Pattern (k : Nat) (I J : List Bool) : Prop where
  left : I.length = recordLen k
  right : J.length = recordLen k
  same : ones I = ones J
  different : I ≠ J
  agree : ∀ {n : Nat} {G : FinGroup n} {H : Fin n → Prop}
      {A : Type} {B : Abelian.AddGroup A} (_act : FiniteAction G k) (_h : FiniteSubgroup G H)
      (φ : MapHom G H A B) (g : Fin n)
      (_norm : ∀ y, H y → H (conjugate G g y)) (z : Fin n), H z →
      sumList B (maskList 0 I) (conjSeq φ g z) = sumList B (maskList 0 J) (conjSeq φ g z)

theorem pattern (big : 2 ≤ k) : ∃ I J, Pattern k I J := by
  obtain ⟨I,J,r,t,live,same,apart,w⟩ := Abelian.equal_masks big
  refine ⟨I,J,r,t,same,?_,?_⟩
  · rintro rfl
    let L := maskList 0 I
    have pos : 0 < L.length := by rw [show L = maskList 0 I from rfl, Abelian.maskList_length]; exact live
    exact Abelian.maskList_disjoint apart 0 (List.get_mem L ⟨0,pos⟩) (List.get_mem L ⟨0,pos⟩)
  · intro n G H A B act h φ g norm z hz
    exact w act ⟨h.1,h.2.1,h.2.2⟩ φ g norm z hz

/-! ## Distinct balanced words by substitution in equal-size masks -/

def zeros : List Bool → Nat
  | [] => 0
  | true::l => zeros l
  | false::l => zeros l + 1

theorem total_bits (I) : ones I + zeros I = I.length := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    cases a
    · rw [ones,zeros,← Nat.add_assoc,ih];rfl
    rw [ones,zeros,Nat.add_right_comm,ih];rfl

def weave (P V : PositiveWord a) : List Bool → PositiveWord a
  | [] => []
  | true::l => P ++ weave P V l
  | false::l => V ++ weave P V l

theorem width (h : P.length = V.length) (I) :
    (weave P V I).length = I.length * P.length := by
  induction I with
  | nil => exact (Nat.zero_mul _).symm
  | cons c I ih =>
    cases c <;> rw [weave,List.length_append,ih,h,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem block_eq {α : Type} {p q r s : List α}
    (len : p.length = q.length) (e : p++r = q++s) : p = q ∧ r = s := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,e⟩
    | cons => cases len
  | cons i p ih =>
    cases q with
    | nil => cases len
    | cons j q =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨rfl,f⟩ := ih (Nat.succ.inj len) h
      exact ⟨rfl,f⟩

theorem faithful (ne : P ≠ V) (eq : P.length = V.length)
    (len : I.length = J.length) (e : weave P V I = weave P V J) : I = J := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil => rfl
    | cons => cases len
  | cons a I ih =>
    cases J with
    | nil => cases len
    | cons b J =>
      have l := Nat.succ.inj len
      cases a <;> cases b <;> rw [weave,weave] at e
      · exact congrArg _ (ih l (block_eq rfl e).2)
      · exact (ne (block_eq eq.symm e).1.symm).elim
      · exact (ne (block_eq eq e).1).elim
      exact congrArg _ (ih l (block_eq rfl e).2)

theorem weight (P V : PositiveWord a) (I) (i) :
    count i (weave P V I) = ones I * count i P + zeros I * count i V := by
  unfold count
  induction I with
  | nil => rw [ones,zeros,Nat.zero_mul,Nat.zero_mul];rfl
  | cons a I ih =>
    cases a
    · rw [weave,WordMerge.weight_append,ih,ones,zeros,Nat.succ_mul,
        Nat.add_comm (WordMerge.weight _ V),Nat.add_assoc]
    rw [weave,WordMerge.weight_append,ih,ones,zeros,Nat.succ_mul,Nat.add_right_comm,
      Nat.add_comm (WordMerge.weight _ P)]

theorem Pattern.balance (p : Pattern k I J) (P V : PositiveWord a) :
    ExtraCalls.Balanced (weave P V I) (weave P V J) := by
  have z : zeros I = zeros J := by
    apply Nat.add_left_cancel (n:=ones I)
    rw [total_bits,p.same,total_bits,p.left,p.right]
  intro i
  rw [weight,weight,p.same,z]

theorem Pattern.distinct (p : Pattern k I J) (ne : P ≠ V) (eq : P.length = V.length) :
    weave P V I ≠ weave P V J :=
  fun e => p.different (faithful ne eq (p.left.trans p.right.symm) e)

/-! ## Ordered changes in all selected blocks of a word -/

def changes (G : FinGroup n) (g z : Fin n) (i : Nat) : List Bool → Fin n
  | [] => G.one
  | false::l => changes G g z (i+1) l
  | true::l => G.mul (conjPow G g i z) (changes G g z (i+1) l)

theorem advance (G : FinGroup n) (g z i I) :
    changes G g z (i+1) I = conjugate G g (changes G g z i I) := by
  induction I generalizing i with
  | nil => exact (conjugate_identity _ _).symm
  | cons a I ih =>
    cases a
    · exact ih (i+1)
    rw [changes,changes,conjugate_product,Abelian.conjPow_succ,ih]
    rfl

theorem travel (G : FinGroup n) (g z h) :
    G.mul (conjugate G g z) (G.mul g h) = G.mul g (G.mul z h) := by
  rw [conjugate,G.mul_assoc,← G.mul_assoc (G.inv g),G.inv_mul,G.one_mul,G.mul_assoc]

theorem deliver (G : FinGroup n) (x g z h) :
    G.mul (G.mul x (G.inv g)) (G.mul (conjugate G g z) (G.mul g h)) =
      G.mul x (G.mul z h) := by
  rw [travel,G.mul_assoc,← G.mul_assoc (G.inv g),G.inv_mul,G.one_mul]

theorem evaluation (G : FinGroup n) (W : Fin a → Fin n) (P V I) :
    evalPositive G W (weave P V I) =
      G.mul (changes G (evalPositive G W V) (ExtraCalls.diff G W P V) 0 I)
        (powG G (evalPositive G W V) I.length) := by
  induction I with
  | nil => exact (G.one_mul G.one).symm
  | cons b I ih =>
    cases b
    · rw [weave,word_eval_append,ih,changes,advance,List.length_cons,
        Abelian.powG_succ,Abelian.powG_comm,travel]
    rw [weave,word_eval_append,ih,changes,advance,List.length_cons,
      Abelian.powG_succ,Abelian.powG_comm,Abelian.conjPow_zero,G.mul_assoc,ExtraCalls.diff]
    exact (deliver G _ _ _ _).symm

theorem remove (G : FinGroup n) (x y z) :
    G.mul (G.mul x z) (G.inv (G.mul y z)) = G.mul x (G.inv y) := by
  rw [inv_mul_rev,G.mul_assoc,← G.mul_assoc z,G.mul_inv,G.one_mul]

theorem difference (p : Pattern k I J) (G : FinGroup n) (W : Fin a → Fin n) (P V) :
    ExtraCalls.diff G W (weave P V I) (weave P V J) =
      G.mul (changes G (evalPositive G W V) (ExtraCalls.diff G W P V) 0 I)
        (G.inv (changes G (evalPositive G W V) (ExtraCalls.diff G W P V) 0 J)) := by
  unfold ExtraCalls.diff
  rw [evaluation,evaluation,p.left,p.right,remove]
  rfl

end

end SWP.Reduce
