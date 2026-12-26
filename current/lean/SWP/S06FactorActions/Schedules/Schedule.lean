import SWP.S03GroupWords.Classical.SimultaneousLinearLift

/-! # Surjections between subgroups and descent through a kernel -/

namespace SWP.Schedule
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.SimpleQuotients (Image NonabelianSimple comm)
open SWP.CosetWords (Whole whole_subgroup)
variable {n m a b r s i j t u v d : Nat} {G : FinGroup n} {F : FinGroup m} {T : FinGroup r}
  {H K M : Fin n → Prop} {L : Fin m → Prop} {f : Fin n → Fin m} {π : Fin n → Fin r} {x y : Fin n}
  {z : Fin m}

structure Maps (G : FinGroup n) (H : Fin n → Prop) (F : FinGroup m)
    (L : Fin m → Prop) (f : Fin n → Fin m) : Prop where
  source : FiniteSubgroup G H
  target : FiniteSubgroup F L
  hom : Hom G H F f
  into : ∀ x, H x → L (f x)
  onto : ∀ z, L z → ∃ x, H x ∧ f x = z

theorem whole (ep : SimpleQuotients.Epi G F f) : Maps G Whole F Whole f := by
  refine ⟨whole_subgroup _,whole_subgroup _,fun x y _ _ => ep.map_mul x y,
    fun _ _ => trivial,?_⟩
  intro z _
  obtain ⟨x,e⟩ := ep.onto z
  exact ⟨x,trivial,e⟩

theorem Maps.image (p : Maps G H F L f) (z) : Image f H z ↔ L z :=
  ⟨fun ⟨x,h,e⟩ => e ▸ p.into x h,p.onto z⟩

theorem Maps.pull (p : Maps G H F L f) {ρ : Fin m → Fin r} (ep : Onto F L T ρ) :
    Onto G H T (fun x => ρ (f x)) := by
  constructor
  · intro x y hx hy
    rw [p.hom _ _ hx hy,ep.mul _ _ (p.into _ hx) (p.into _ hy)]
  intro t
  obtain ⟨z,hz,e⟩ := ep.surj t
  obtain ⟨x,hx,rfl⟩ := p.onto _ hz
  exact ⟨_,hx,e⟩

theorem Maps.lifts [DecidablePred L] (p : Maps G H F L f) :
    ∃ g : Fin m → Fin n, ∀ z, L z → H (g z) ∧ f (g z) = z := by
  apply CosetWords.finite_selection (fun z x => L z → H x ∧ f x = z)
  intro z
  by_cases l : L z
  · obtain ⟨x,h,e⟩ := p.onto z l
    exact ⟨x,fun _ => ⟨h,e⟩⟩
  exact ⟨G.one,fun h => (l h).elim⟩

theorem Maps.descend [DecidablePred L] (p : Maps G H F L f) (ep : Onto G H T π)
    (kill : ∀ x, H x → f x = F.one → π x = T.one) :
    ∃ ρ, Onto F L T ρ ∧ ∀ x, H x → ρ (f x) = π x := by
  have a : Hom G H T π := ep.mul
  have same {x y} (hx : H x) (hy : H y) (e : f x = f y) : π x = π y := by
    have l := p.source.2.2 _ hy
    have h := kill _ (p.source.2.1 _ _ hx l) (by
      rw [p.hom _ _ hx l,p.hom.inv p.source hy,e,F.mul_inv])
    rw [a _ _ hx l,a.inv p.source hy] at h
    exact (SimpleQuotients.ratio_one _ _ _).mp h
  obtain ⟨g,h⟩ := p.lifts
  let ρ := fun t => π (g t)
  have agree (x) (hx : H x) : ρ (f x) = π x :=
    same (h _ (p.into _ hx)).1 hx (h _ (p.into _ hx)).2
  refine ⟨ρ,⟨?_,?_⟩,agree⟩
  · intro u v hu hv
    obtain ⟨x,hx,rfl⟩ := p.onto u hu
    obtain ⟨y,hy,rfl⟩ := p.onto v hv
    rw [← p.hom _ _ hx hy,agree _ (p.source.2.1 _ _ hx hy),a _ _ hx hy,agree _ hx,agree _ hy]
  intro t
  obtain ⟨x,hx,e⟩ := ep.surj t
  exact ⟨_,p.into _ hx,(agree _ hx).trans e⟩

/-! ## Images of intersections and the correction in the kernel of a surjection -/

theorem comm_map (h : FiniteSubgroup G H) (p : Hom G H F f) (hx : H x) (hy : H y) :
    f (SimpleQuotients.comm G x y) = SimpleQuotients.comm F (f x) (f y) := by
  rw [SimpleQuotients.comm,p _ _ ((normal_self h).stable _ hx _ hy) (h.2.2 _ hy),
    p.conj h hx hy,p.inv h hy,SimpleQuotients.comm]

theorem meet_onto (h : FiniteSubgroup G H) (a : NormalIn G H K) (b : NormalIn G H M)
    (ep : Onto G H T π) (hs : NonabelianSimple T) (u : Onto G K T π) (v : Onto G M T π) :
    Onto G (fun x => K x ∧ M x) T π := by
  obtain ⟨z,t,ne⟩ := hs.1
  obtain ⟨x,hx,rfl⟩ := u.surj z
  obtain ⟨y,hy,rfl⟩ := v.surj t
  have i := a.sub _ hx
  have j := b.sub _ hy
  apply (a.meet b).full h ep hs
  refine ⟨SimpleQuotients.comm G x y,⟨?_,?_⟩,?_⟩
  · rw [SimpleQuotients.comm_alt]
    exact a.group.2.1 _ _ hx (a.stable _ j _ (a.group.2.2 _ hx))
  · exact b.group.2.1 _ _ (b.stable _ i _ hy) (b.group.2.2 _ hy)
  rw [comm_map h (show Hom G H T π from ep.mul) i j]
  exact fun e => ne ((SimpleQuotients.comm_one _ _ _).mp e)

theorem Maps.correct [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (a : NormalIn G H K) (hx : K x) (ep : Onto G H T π) (hs : NonabelianSimple T)
    (ok : ∀ ρ, Onto F L T ρ → ρ (f x) = T.one) :
    ∃ y, K y ∧ π y = T.one ∧ f y = f x := by
  by_cases eq : π x = T.one
  · exact ⟨x,hx,eq,rfl⟩
  have b := p.hom.normal p.source
  have live : ∃ t, fiber H f F.one t ∧ π t ≠ T.one := by
    rcases casesOf (fun t => fiber H f F.one t ∧ π t ≠ T.one) with h|no
    · exact h
    have kill (t) (i : H t) (e : f t = F.one) : π t = T.one :=
      Decidable.byContradiction (fun ne => no t ⟨⟨i,e⟩,ne⟩)
    obtain ⟨ρ,g,d⟩ := p.descend ep kill
    exact (eq ((d _ (a.sub _ hx)).symm.trans (ok ρ g))).elim
  have z := meet_onto p.source a b ep hs (a.full p.source ep hs ⟨x,hx,eq⟩)
    (b.full p.source ep hs live)
  obtain ⟨y,⟨hy,ly,e⟩,val⟩ := z.surj (π x)
  have l := p.source.2.2 _ ly
  have i := a.sub _ hx
  have u : Hom G H T π := ep.mul
  refine ⟨_,a.group.2.1 _ _ hx (a.group.2.2 _ hy),?_,?_⟩
  · rw [u _ _ i l,u.inv p.source ly,val,T.mul_inv]
  rw [p.hom _ _ i l,p.hom.inv p.source ly,e,inv_one,F.mul_one]

section

/-! ## Finite lists of simple models and all maps onto them -/

set_option genInjectivity false in
structure Model where
  size : Nat
  group : FinGroup size
  simple : NonabelianSimple group

set_option genInjectivity false in
structure Candidate (n : Nat) where
  model : Model
  proj : Fin n → Fin model.size

def mapsTo (n : Nat) (T : Model) : List (Candidate n) :=
  (Catalog.vectors (Catalog.points T.size) n).map (Candidate.mk T)

def candidates (n : Nat) : List Model → List (Candidate n)
  | [] => []
  | T::l => mapsTo n T ++ candidates n l

theorem valid {l : List Model} {c : Candidate n} (mem : c ∈ candidates n l) :
    c.model ∈ l := by
  induction l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons T l ih =>
    rw [candidates] at mem
    rcases List.mem_append.mp mem with p|q
    · obtain ⟨_,_,rfl⟩ := Sweep.mem_map_cases p
      exact .head _
    exact .tail _ (ih q)

theorem occur {l : List Model} {D : Model} (mem : D ∈ l) (ρ : Fin n → Fin D.size) :
    ∃ σ, Candidate.mk D σ ∈ candidates n l ∧ ∀ i, σ i = ρ i := by
  induction mem with
  | head =>
    obtain ⟨σ,h,e⟩ := Catalog.vector Catalog.point ρ
    exact ⟨σ,Sampling.mem_append_left (Sweep.mem_map_of h (Candidate.mk D)) _,e⟩
  | tail _ _ ih =>
    obtain ⟨σ,h,e⟩ := ih
    exact ⟨σ,Sampling.mem_append_right _ h,e⟩

def Pass (G : FinGroup n) (H : Fin n → Prop) (l : List (Candidate n)) (x) :=
  H x ∧ ∀ c ∈ l, Onto G H c.model.group c.proj → c.proj x = c.model.group.one

def Simple (G : FinGroup n) (H : Fin n → Prop) (l : List Model) (x) :=
  H x ∧ ∀ T ∈ l, ∀ ρ, Onto G H T.group ρ → ρ x = T.group.one

theorem simple_iff (G : FinGroup n) (H : Fin n → Prop) (l : List Model) (x) :
    Simple G H l x ↔ Pass G H (candidates n l) x := by
  constructor
  · exact fun h => ⟨h.1,fun c mem => h.2 _ (valid mem) c.proj⟩
  rintro ⟨hx,p⟩
  refine ⟨hx,?_⟩
  intro D hd ρ onto
  obtain ⟨σ,h,e⟩ := occur hd ρ
  have q : Onto G H D.group σ := by
    constructor
    · intro a b ha hb
      rw [e,e,e,onto.mul _ _ ha hb]
    intro z
    obtain ⟨a,ha,j⟩ := onto.surj z
    exact ⟨a,ha,(e a).trans j⟩
  exact (e x).symm.trans (p _ h q)

variable [DecidablePred H]

def ontoDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (T : FinGroup r) (π : Fin n → Fin r) : Decidable (Onto G H T π) := by
  have iff : (Hom G H T π ∧ ∀ t, ∃ x, H x ∧ π x = t) ↔ Onto G H T π :=
    ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.mul,p.surj⟩⟩
  let _ : DecidablePred (fun t => ∃ x, H x ∧ π x = t) := fun _ => existsDec _
  let _ : Decidable (Hom G H T π) := by unfold Hom; infer_instance
  exact decidable_of_iff _ iff

def listDec {α : Type} (P : α → Prop) [DecidablePred P] (l : List α) :
    Decidable (∀ c ∈ l, P c) := by
  match l with
  | [] => exact .isTrue (fun _ h => (nomatch h))
  | i::l =>
    have iff : (P i ∧ ∀ c ∈ l, P c) ↔ (∀ c ∈ i::l, P c) := by
      constructor
      · intro p j m
        cases m with
        | head => exact p.1
        | tail _ h => exact p.2 _ h
      exact fun p => ⟨p _ (.head _),fun _ h => p _ (.tail _ h)⟩
    let _ := listDec P l
    exact decidable_of_iff _ iff

instance passDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (l : List (Candidate n)) : DecidablePred (Pass G H l) := by
  intro x
  let P (c : Candidate n) := Onto G H c.model.group c.proj → c.proj x = c.model.group.one
  let _ : DecidablePred P := fun c => by
    let _ := ontoDec G H c.model.group c.proj
    unfold P
    infer_instance
  let _ := listDec P l
  exact inferInstanceAs (Decidable (H x ∧ ∀ c ∈ l, P c))

instance simpleDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (l : List Model) : DecidablePred (Simple G H l) :=
  fun x => decidable_of_iff _ (simple_iff G H l x).symm

end

section
variable {l : List Model}

/-! ## Commuting a restricted simple step with a surjection -/

theorem pass_normal (h : FiniteSubgroup G H) (xs : List (Candidate n)) :
    NormalIn G H (Pass G H xs) := by
  have norm (c : Candidate n) (ep : Onto G H c.model.group c.proj) :=
    (show Hom G H c.model.group c.proj from ep.mul).normal h
  refine ⟨⟨⟨h.1,fun c _ ep => (norm c ep).group.1.2⟩,?_,?_⟩,fun _ a => a.1,?_⟩
  · intro x y a b
    refine ⟨h.2.1 _ _ a.1 b.1,?_⟩
    intro c hc ep
    exact ((norm c ep).group.2.1 _ _ ⟨a.1,a.2 c hc ep⟩ ⟨b.1,b.2 c hc ep⟩).2
  · intro x a
    refine ⟨h.2.2 _ a.1,?_⟩
    intro c hc ep
    exact ((norm c ep).group.2.2 _ ⟨a.1,a.2 c hc ep⟩).2
  intro x hx y b
  refine ⟨(normal_self h).stable _ hx _ b.1,?_⟩
  intro c hc ep
  exact ((norm c ep).stable _ hx _ ⟨b.1,b.2 c hc ep⟩).2

theorem normal_congr (norm : NormalIn G H K) (e : ∀ x, K x ↔ M x) : NormalIn G H M :=
  ⟨⟨(e _).mp norm.group.1,fun _ _ a b => (e _).mp
    (norm.group.2.1 _ _ ((e _).mpr a) ((e _).mpr b)),
    fun _ a => (e _).mp (norm.group.2.2 _ ((e _).mpr a))⟩,
    fun _ a => norm.sub _ ((e _).mpr a),
    fun _ h _ b => (e _).mp (norm.stable _ h _ ((e _).mpr b))⟩

theorem simple_normal (h : FiniteSubgroup G H) (l) : NormalIn G H (Simple G H l) :=
  normal_congr (pass_normal h (candidates _ l)) (fun x => (simple_iff _ _ _ x).symm)

theorem Maps.simple_into (p : Maps G H F L f) (a : Simple G H l x) :
    Simple F L l (f x) :=
  ⟨p.into _ a.1,fun _ h _ ep => a.2 _ h _ (p.pull ep)⟩

theorem Maps.pass_onto [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (hz : Simple F L l z) (xs : List (Candidate n)) (ok : ∀ c ∈ xs, c.model ∈ l) :
    ∃ x, Pass G H xs x ∧ f x = z := by
  induction xs with
  | nil =>
    obtain ⟨x,h,e⟩ := p.onto _ hz.1
    exact ⟨x,⟨h,fun _ m => (nomatch m)⟩,e⟩
  | cons c xs ih =>
    obtain ⟨x,hx,e⟩ := ih (fun _ m => ok _ (.tail c m))
    have a : ∃ y, Pass G H xs y ∧
        (Onto G H c.model.group c.proj → c.proj y = c.model.group.one) ∧ f y = z := by
      cases ontoDec G H c.model.group c.proj with
      | isFalse no => exact ⟨x,hx,fun b => (no b).elim,e⟩
      | isTrue ep =>
        obtain ⟨y,hy,u,v⟩ := p.correct (pass_normal p.source xs) hx ep c.model.simple
          (fun ρ g => by rw [e]; exact hz.2 _ (ok _ (.head _)) ρ g)
        exact ⟨y,hy,fun _ => u,v.trans e⟩
    obtain ⟨y,hy,u,v⟩ := a
    refine ⟨y,⟨hy.1,?_⟩,v⟩
    intro D mem
    cases mem with
    | head => exact u
    | tail _ m => exact hy.2 _ m

/-- No distinctness or nonemptiness assumption is made on the model list. -/
theorem Maps.simple [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (l : List Model) : Maps G (Simple G H l) F (Simple F L l) f := by
  refine ⟨(simple_normal p.source l).group,(simple_normal p.target l).group,
    p.hom.restrict (fun _ a => a.1),fun _ a => p.simple_into a,?_⟩
  intro z hz
  obtain ⟨x,a,e⟩ := p.pass_onto hz (candidates _ l) (fun _ m => valid m)
  exact ⟨x,(simple_iff _ _ _ _).mpr a,e⟩

end

section
open SWP.SimultaneousLinear (Lower lower_subgroup lower_le lower_normal bracket)

/-! ## Derived steps and their images -/

def Derived (G : FinGroup n) (H : Fin n → Prop) (x : Fin n) :=
  ∀ U, FiniteSubgroup G U → (∀ a b, H a → H b → U (comm G a b)) → U x

theorem derived_mem (hx : H x) (hy : H y) : Derived G H (comm G x y) :=
  fun _ _ a => a x y hx hy

theorem derived_group (G : FinGroup n) (H : Fin n → Prop) : FiniteSubgroup G (Derived G H) :=
  ⟨fun _ h _ => h.1,fun x y hx hy _ h a => h.2.1 x y (hx _ h a) (hy _ h a),
    fun x hx _ h a => h.2.2 x (hx _ h a)⟩

theorem derived_sub (h : FiniteSubgroup G H) (x) (hx : Derived G H x) : H x :=
  hx _ h (fun _ _ a b => h.2.1 _ _ ((normal_self h).stable _ a _ b) (h.2.2 _ b))

theorem derived_iff (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (x) :
    Derived G H x ↔ Lower G H H x :=
  ⟨fun h => h _ (lower_subgroup _ _ _) (fun _ _ a b => bracket a b),
    lower_le (derived_group _ _) (fun _ _ a b => derived_mem a b) _⟩

instance derivedDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] :
    DecidablePred (Derived G H) := fun x => decidable_of_iff _ (derived_iff G H x).symm

theorem derived_normal [DecidablePred H] (h : FiniteSubgroup G H) :
    NormalIn G H (Derived G H) :=
  normal_congr (lower_normal h (normal_self h)) (fun x => (derived_iff G H x).symm)

theorem preimage (h : FiniteSubgroup G H) (p : Hom G H F f) (a : FiniteSubgroup F L) :
    FiniteSubgroup G (fun x => H x ∧ L (f x)) := by
  refine ⟨⟨h.1,by rw [p.one h]; exact a.1⟩,?_,?_⟩
  · rintro x y ⟨hx,lx⟩ ⟨hy,ly⟩
    exact ⟨h.2.1 _ _ hx hy,by rw [p _ _ hx hy]; exact a.2.1 _ _ lx ly⟩
  rintro x ⟨hx,lx⟩
  exact ⟨h.2.2 _ hx,by rw [p.inv h hx]; exact a.2.2 _ lx⟩

theorem derived_into (h : FiniteSubgroup G H) (p : Hom G H F f)
    (into : ∀ x, H x → L (f x)) (a : Derived G H x) : Derived F L (f x) := by
  have b := preimage h p (derived_group F L)
  refine (a _ b ?_).2
  intro y z l v
  refine ⟨derived_sub h _ (derived_mem l v),?_⟩
  rw [comm_map h p l v]
  exact derived_mem (into _ l) (into _ v)

theorem Maps.derived (p : Maps G H F L f) : Maps G (Derived G H) F (Derived F L) f := by
  have q := p.hom.restrict (derived_sub p.source)
  refine ⟨derived_group _ _,derived_group _ _,q,
    fun _ => derived_into p.source p.hom p.into,?_⟩
  intro z hz
  apply hz _ (q.group (derived_group _ _))
  intro u v hu hv
  obtain ⟨x,hx,rfl⟩ := p.onto _ hu
  obtain ⟨y,hy,rfl⟩ := p.onto _ hv
  exact ⟨_,derived_mem hx hy,comm_map p.source p.hom hx hy⟩

end

/-! ## Iteration, restriction and normality for any finite schedule -/

set_option genInjectivity false in
inductive Step where
  | derived
  | simple (models : List Model)

def next (G : FinGroup n) (H : Fin n → Prop) : Step → Fin n → Prop
  | .derived => Derived G H
  | .simple l => Simple G H l

instance nextDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] :
    (s : Step) → DecidablePred (next G H s)
  | .derived => derivedDec _ _
  | .simple l => simpleDec _ _ l

def run (G : FinGroup n) (H : Fin n → Prop) : List Step → Fin n → Prop
  | [] => H
  | s::l => run G (next G H s) l

instance runDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (l : List Step) : DecidablePred (run G H l) := by
  match l with
  | [] => exact inferInstanceAs (DecidablePred H)
  | s::l => exact runDec G (next G H s) l

theorem next_sub (h : FiniteSubgroup G H) (s) (x) (hx : next G H s x) : H x := by
  cases s with
  | derived => exact derived_sub h x hx
  | simple l => exact hx.1

theorem next_group (h : FiniteSubgroup G H) (s) : FiniteSubgroup G (next G H s) := by
  cases s with
  | derived => exact derived_group _ _
  | simple l => exact (simple_normal h l).group

theorem run_sub (h : FiniteSubgroup G H) (l) (x) : run G H l x → H x := by
  induction l generalizing H with
  | nil => exact fun p => p
  | cons s l ih => exact fun p => next_sub h s _ (ih (next_group h s) p)

theorem run_group (h : FiniteSubgroup G H) (l) : FiniteSubgroup G (run G H l) := by
  induction l generalizing H with
  | nil => exact h
  | cons s l ih => exact ih (next_group h s)

theorem append (G : FinGroup n) (H : Fin n → Prop) (l w : List Step) :
    run G H (l++w) = run G (run G H l) w := by
  induction l generalizing H with
  | nil => rfl
  | cons s l ih => exact ih _

theorem Maps.step [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (s) : Maps G (next G H s) F (next F L s) f := by
  cases s with
  | derived => exact p.derived
  | simple l => exact p.simple l

theorem Maps.along [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (l) : Maps G (run G H l) F (run F L l) f := by
  induction l generalizing H L with
  | nil => exact p
  | cons s l ih => exact ih (p.step s)

theorem conjugation (h : FiniteSubgroup G H) (a : NormalIn G H K) (hx : H x) :
    Maps G K G K (conjugate G x) := by
  refine ⟨a.group,a.group,fun y z _ _ => conjugate_product _ _ _ _,a.stable _ hx,?_⟩
  intro z hz
  exact ⟨_,a.stable _ (h.2.2 _ hx) _ hz,by rw [← conjugate_mul,G.mul_inv,conjugate_one]⟩

theorem run_normal [DecidablePred K] (h : FiniteSubgroup G H) (a : NormalIn G H K)
    (l) : NormalIn G H (run G K l) :=
  ⟨run_group a.group l,fun x p => a.sub x (run_sub a.group _ _ p),
    fun _ hx => ((conjugation h a hx).along l).into⟩

/-! ## Lemma 6.2, images of all scheduled terms in a quotient -/

/-- In each round the two families can have arbitrary finite lists
of eligible models. The lists need only be the same on both sides. -/
def round (a b : List Model) : List Step := [.derived,.simple a,.simple b]

def rounds (A B : Nat → List Model) : Nat → List Step
  | 0 => []
  | i+1 => rounds A B i ++ round (A (i+1)) (B (i+1))

theorem round_length (A B : Nat → List Model) (i) : (rounds A B i).length = 3*i := by
  induction i with
  | zero => exact (Nat.mul_zero _).symm
  | succ i ih => rw [rounds,List.length_append,ih,Nat.mul_succ]; rfl

def term (G : FinGroup n) (steps : List Step) (i : Nat) := run G Whole (steps.take i)

instance termDec (G : FinGroup n) (steps : List Step) (i) : DecidablePred (term G steps i) :=
  runDec _ _ _

theorem term_normal (G : FinGroup n) (steps : List Step) (i) :
    NormalIn G Whole (term G steps i) :=
  run_normal (whole_subgroup G) (normal_self (whole_subgroup G)) _

/-- This also applies to a restriction of a quotient map between two
earlier terms. Empty schedules and empty intersections are included. -/
theorem restriction [DecidablePred H] [DecidablePred L] (p : Maps G H F L f)
    (steps : List Step) (z) : Image f (run G H steps) z ↔ run F L steps z :=
  (p.along steps).image z

theorem quotient (ep : SimpleQuotients.Epi G F f) (steps : List Step) (i z) :
    Image f (term G steps i) z ↔ term F steps i z :=
  restriction (whole ep) (steps.take i) z

theorem scheduled (ep : SimpleQuotients.Epi G F f) (A B : Nat → List Model) (t i z) :
    Image f (term G (rounds A B t) i) z ↔ term F (rounds A B t) i z :=
  quotient ep _ i z

end SWP.Schedule
