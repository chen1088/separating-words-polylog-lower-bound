import SWP.S05SimpleGroups.DegreeSection
import SWP.S06FactorActions.Orbits.OrbitAction
import SWP.S06FactorActions.Orbits.PrimitiveLayers

/-! # A charge between two subgroup terms -/

namespace SWP.OrbitBudget
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Image Epi)
open SWP.Schedule (Model Maps)
variable {n m b k d s r t l : Nat} {G : FinGroup n} {T : FinGroup m} {Q : FinGroup r}
  {H K L : Fin n → Prop} {x g h : Fin n} {f : Fin n → Fin m}

/-- For nonabelian simple groups any epimorphism between models
is an isomorphism. -/
def Different (a b : Model) := ¬∃ f, Epi a.group b.group f

set_option genInjectivity false in
structure Fee where
  model : Model
  degree : Nat
  minimum : Series.Minimum model.group degree

set_option genInjectivity false in
structure Event (n : Nat) where
  fee : Fee
  top : Fin n → Prop
  bot : Fin n → Prop
  test : DecidablePred top

instance (e : Event n) : DecidablePred e.top := e.test

def Apart (e p : Event n) :=
  Different e.fee.model p.fee.model ∨ (∀ x, e.top x → p.bot x) ∨ (∀ x, p.top x → e.bot x)

def mass : List (Event n) → Nat
  | [] => 1
  | e :: es => e.fee.degree * mass es

def Bound (P : Event n → Prop) (c : Nat) :=
  ∀ es, (∀ e ∈ es, P e) → es.Pairwise Apart → mass es ≤ c

structure Preserves (p : Event n → Event m) : Prop where
  cost : ∀ e, (p e).fee.degree = e.fee.degree
  apart : ∀ e u, Apart e u → Apart (p e) (p u)

def Event.image (f : Fin n → Fin m) (e : Event n) : Event m :=
  ⟨e.fee, Image f e.top, Image f e.bot, inferInstance⟩

def Event.pull (a : Fin m → Fin n) (e : Event n) : Event m :=
  ⟨e.fee,fun x => e.top (a x),fun x => e.bot (a x),fun _ => e.test _⟩

def Event.cut (K : Fin n → Prop) [DecidablePred K] (e : Event n) : Event n :=
  ⟨e.fee,fun x => e.top x ∧ K x,fun x => e.bot x ∧ K x,
    fun x => inferInstanceAs (Decidable (e.top x ∧ K x))⟩

theorem image_preserves (f : Fin n → Fin m) : Preserves (Event.image f) := by
  refine ⟨fun _ => rfl,?_⟩
  intro e u rel
  rcases rel with a|a|a
  · exact .inl a
  · exact .inr (.inl (fun _ ⟨x,hx,eq⟩ => ⟨x,a _ hx,eq⟩))
  exact .inr (.inr (fun _ ⟨x,hx,eq⟩ => ⟨x,a _ hx,eq⟩))

theorem pull_preserves (a : Fin m → Fin n) : Preserves (Event.pull a) := by
  refine ⟨fun _ => rfl,?_⟩
  intro e u rel
  rcases rel with c|c|c
  · exact .inl c
  · exact .inr (.inl (fun _ => c _))
  exact .inr (.inr (fun _ => c _))

theorem cut_preserves (K : Fin n → Prop) [DecidablePred K] : Preserves (Event.cut K) := by
  refine ⟨fun _ => rfl,?_⟩
  intro e u rel
  rcases rel with c|c|c
  · exact .inl c
  · exact .inr (.inl (fun _ hx => ⟨c _ hx.1,hx.2⟩))
  exact .inr (.inr (fun _ hx => ⟨c _ hx.1,hx.2⟩))

section

/-! ## Charging an event on exactly one side of a split -/

structure Part (P : Event m → Prop) (p : Event n → Event m) (es : List (Event n))
    (xs : List (Event m)) : Prop where
  valid : ∀ x ∈ xs, P x
  related : xs.Pairwise Apart
  source : ∀ x ∈ xs, ∃ e ∈ es, x = p e

variable {P : Event m → Prop} {R : Event r → Prop} {S : Event n → Prop} {p : Event n → Event m}
  {q : Event n → Event r} {es : List (Event n)} {xs : List (Event m)} {e : Event n}

theorem Part.empty : Part P p [] [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim,.nil,fun _ h => (List.not_mem_nil h).elim⟩

theorem Part.skip (a : Part P p es xs) (e : Event n) : Part P p (e::es) xs := by
  refine ⟨a.valid,a.related,?_⟩
  intro x hx
  obtain ⟨u,hu,v⟩ := a.source x hx
  exact ⟨u,.tail _ hu,v⟩

theorem Part.add (a : Part P p es xs) (pres : Preserves p)
    (rel : ∀ u ∈ es, Apart e u) (ok : P (p e)) : Part P p (e::es) (p e::xs) := by
  refine ⟨?_,.cons ?_ a.related,?_⟩
  · intro x hx
    cases hx with
    | head => exact ok
    | tail _ h => exact a.valid x h
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := a.source x hx
    exact pres.apart _ _ (rel u hu)
  intro x hx
  cases hx with
  | head => exact ⟨e,.head _,rfl⟩
  | tail _ h => exact (a.skip e).source x h

theorem partition (left : Preserves p) (right : Preserves q)
    (either : ∀ e, S e → P (p e) ∨ R (q e))
    (valid : ∀ e ∈ es, S e) (rel : es.Pairwise Apart) :
    ∃ xs ys, Part P p es xs ∧ Part R q es ys ∧ mass es = mass xs * mass ys := by
  induction rel with
  | nil => exact ⟨[],[],.empty,.empty,rfl⟩
  | @cons e es off _ ih =>
    obtain ⟨xs,ys,a,b,h⟩ := ih (fun u hu => valid u (.tail _ hu))
    rcases either e (valid e (.head _)) with c|c
    · refine ⟨_,_,a.add left off c,b.skip e,?_⟩
      rw [mass,h,mass,left.cost,Nat.mul_assoc]
    refine ⟨_,_,a.skip e,b.add right off c,?_⟩
    rw [mass,h,mass,right.cost,Nat.mul_left_comm]

theorem combine (left : Preserves p) (right : Preserves q)
    (either : ∀ e, S e → P (p e) ∨ R (q e)) (up : Bound P s) (low : Bound R t) :
    Bound S (s*t) := by
  intro es h rel
  obtain ⟨xs,ys,a,b,e⟩ := partition left right either h rel
  rw [e]
  exact Nat.mul_le_mul (up _ a.valid a.related) (low _ b.valid b.related)

end

section

/-! ## Simple quotients between given subgroup terms -/

def Witness (G : FinGroup n) (e : Event n) :=
  (∀ x, e.bot x → e.top x) ∧
  ∃ p, Onto G e.top e.fee.model.group p ∧ ∀ x, e.bot x → p x = e.fee.model.group.one

def Valid (G : FinGroup n) (e : Event n) :=
  Subnormal.Chain G Whole e.top ∧ Witness G e

variable {e : Event n} {p : Fin n → Fin e.fee.model.size}

theorem Witness.live (a : Witness G e) (h : FiniteSubgroup G e.top) :
    Minimal.Live G e.top := by
  obtain ⟨_,p,ep,_⟩ := a
  obtain ⟨z,ne⟩ := Coord.nonidentity e.fee.model.simple
  obtain ⟨x,hx,rfl⟩ := ep.surj z
  have hom : Hom G e.top e.fee.model.group p := ep.mul
  exact ⟨x,hx,fun eq => ne ((congrArg p eq).trans (hom.one h))⟩

theorem Valid.live (a : Valid G e) : Minimal.Live G e.top :=
  a.2.live (a.1.group (whole_subgroup _))

theorem on_image (h : FiniteSubgroup G H) (hom : Hom G H T f) :
    Maps G H T (Image f H) f :=
  ⟨h,hom.group h,hom,fun x hx => ⟨x,hx,rfl⟩,fun _ hx => hx⟩

theorem witness_image (sub : ∀ x, e.bot x → e.top x) (h : FiniteSubgroup G e.top)
    (hom : Hom G e.top T f) (ep : Onto G e.top e.fee.model.group p)
    (kills : ∀ x, e.bot x → p x = e.fee.model.group.one)
    (ker : ∀ x, e.top x → f x = T.one → p x = e.fee.model.group.one) :
    Witness T (e.image f) := by
  obtain ⟨q,a,w⟩ := (on_image h hom).descend ep ker
  refine ⟨fun _ ⟨x,hx,eq⟩ => ⟨x,sub _ hx,eq⟩,q,a,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (w x (sub x hx)).trans (kills x hx)

theorem unit_bound (all : ∀ x, x = G.one) : Bound (Valid G) 1 := by
  intro es valid _
  cases es with
  | nil => exact Nat.le_refl _
  | cons e es =>
    obtain ⟨x,_,ne⟩ := (valid _ (.head _)).live
    exact (ne (all x)).elim

end

section
variable {e u : Event n}

/-! ## At most one charge on a simple leaf -/

theorem Valid.whole (a : Valid G e) (hs : Powers.Simple G) : ∀ x, e.top x :=
  a.1.full hs a.live

theorem Valid.epi (a : Valid G e) (hs : Powers.Simple G) :
    ∃ f, Epi G e.fee.model.group f ∧ ∀ x, e.bot x → f x = e.fee.model.group.one := by
  obtain ⟨p,ep,h⟩ := a.2.2
  have all := a.whole hs
  refine ⟨p,⟨fun x y => ep.mul x y (all _) (all _),?_⟩,h⟩
  intro z
  obtain ⟨x,_,e⟩ := ep.surj z
  exact ⟨x,e⟩

theorem kernel_trivial (hs : Powers.Simple G) (live : ∃ z, z ≠ T.one) (ep : Epi G T f)
    (x) (eq : f x = T.one) : x = G.one := by
  by_cases u : x = G.one
  · exact u
  obtain ⟨z,ne⟩ := live
  obtain ⟨y,rfl⟩ := ep.onto z
  exact (ne (hs _ ep.ker ⟨x,eq,u⟩ y)).elim

theorem disjoint (hs : Powers.Simple G) (a : Valid G e) (c : Valid G u) :
    ¬∀ x, e.top x → u.bot x := by
  intro inc
  obtain ⟨x,hx,ne⟩ := a.live
  obtain ⟨f,ep,kill⟩ := c.epi hs
  exact ne (kernel_trivial hs (Coord.nonidentity u.fee.model.simple) ep x (kill _ (inc _ hx)))

theorem unique (hs : Powers.Simple G) (a : Valid G e) (c : Valid G u) : ¬Apart e u := by
  intro apart
  rcases apart with diff|sub|sub
  · obtain ⟨f,ep,_⟩ := a.epi hs
    obtain ⟨g,h,_⟩ := c.epi hs
    have onto : Onto G Whole u.fee.model.group g :=
      ⟨fun x y _ _ => h.map_mul x y,fun z => (Schedule.whole h).onto z trivial⟩
    obtain ⟨q,eq,_⟩ := (Schedule.whole ep).descend onto (fun x _ hx =>
      (congrArg g (kernel_trivial hs (Coord.nonidentity e.fee.model.simple) ep x hx)).trans h.one)
    apply diff
    refine ⟨q,⟨fun x y => eq.mul x y trivial trivial,?_⟩⟩
    intro z
    obtain ⟨x,_,hx⟩ := eq.surj z
    exact ⟨x,hx⟩
  · exact disjoint hs a c sub
  exact disjoint hs c a sub

theorem simple_bound (hs : Powers.Simple G) (μ : Series.Minimum G d) : Bound (Valid G) d := by
  intro es valid rel
  cases es with
  | nil => exact Nat.le_trans (by decide : 1 ≤ 2) μ.1.1
  | cons e es =>
    have a := valid e (.head _)
    cases es with
    | cons u us =>
      have off := (List.pairwise_cons.mp rel).1 u (.head _)
      exact (unique hs a (valid u (.tail _ (.head _))) off).elim
    | nil =>
      obtain ⟨_,A,g,x,mv⟩ := μ.1
      obtain ⟨f,ep,_⟩ := a.epi hs
      have onto : Onto G Whole e.fee.model.group f :=
        ⟨fun x y _ _ => ep.map_mul x y,fun z => (Schedule.whole ep).onto z trivial⟩
      obtain ⟨k,least,le⟩ := Degree.section_degree (Coord.nonidentity e.fee.model.simple)
        (whole_subgroup G) (Degree.faithful_of_move hs mv) onto
      rw [mass,mass,Nat.mul_one]
      exact Nat.le_trans (e.fee.minimum.2 k least.degree) le

end

section
open SWP.Subnormal (Exact Chain)
variable {a : Fin r → Fin n} {c : Fin n → Fin r}

/-! ## Splitting a list of charges along an exact sequence -/

theorem pull_chain (hom : KernelTests.Hom Q G a) (ch : Chain G Whole H) :
    Chain Q Whole (fun x => H (a x)) := by
  induction ch with
  | top => exact .top
  | @step M L _ norm ih =>
    apply ih.step
    refine ⟨⟨?_,?_,?_⟩,fun _ hx => norm.sub _ hx,?_⟩
    · change L (a Q.one)
      rw [hom.one]; exact norm.group.1
    · intro x y hx hy
      rw [hom]; exact norm.group.2.1 _ _ hx hy
    · intro x hx
      rw [hom.inv]; exact norm.group.2.2 _ hx
    intro g hg x hx
    rw [hom.conj]; exact norm.stable _ hg _ hx

theorem exact_choice (ex : Exact G T Q f a c) (e : Event n) (ok : Valid G e) :
    Valid T (e.image f) ∨ Valid Q (e.pull a) := by
  obtain ⟨ch,sub,p,ep,kill⟩ := ok
  have h := ch.group (whole_subgroup G)
  have hom : Hom G e.top T f := fun x y _ _ => ex.epi.map_mul x y
  let L := fiber e.top f T.one
  rcases casesOf (fun x => L x ∧ p x ≠ e.fee.model.group.one) with live|none
  · have onto := (hom.normal h).full h ep e.fee.model.simple live
    refine .inr ⟨pull_chain (H:=e.top) ex.inc ch,fun _ hx => sub _ hx,fun x => p (a x),
      ⟨?_,?_⟩,fun _ hx => kill _ hx⟩
    · intro x y hx hy
      exact (congrArg p (ex.inc x y)).trans (ep.mul _ _ hx hy)
    intro z
    obtain ⟨x,⟨hx,eq⟩,rfl⟩ := onto.surj z
    obtain ⟨y,rfl⟩ := (ex.range _).mp eq
    exact ⟨y,hx,rfl⟩
  have onto : Onto G Whole T f :=
    ⟨fun x y _ _ => ex.epi.map_mul x y,fun z => (Schedule.whole ex.epi).onto z trivial⟩
  exact .inl ⟨ch.onto (whole_subgroup _) onto,witness_image sub h hom ep kill
    (fun x hx eq => Decidable.byContradiction (fun ne => none _ ⟨⟨hx,eq⟩,ne⟩))⟩

/-- At a split a simple quotient either descends to the image
or restricts onto the same simple group in the kernel. -/
theorem factors (series : Series.Factors G k d) : Bound (Valid G) d := by
  induction series with
  | unit all => exact unit_bound all
  | simple hs _ μ => exact simple_bound hs μ
  | @step n m l i j s t G T Q f a c ex _ _ up low =>
    exact combine (image_preserves f) (pull_preserves a) (exact_choice ex) up low

end

section
open SWP.Outer (Kernel)
variable {A : Action G b} {B : Action G d} {e : Event n}

/-! ## Restricting a charge to the next block kernel -/

structure At (B : Action G d) (e : Event n) : Prop where
  top : NormalIn G Whole e.top
  bot : NormalIn G Whole e.bot
  contained : ∀ x, e.top x → Kernel B x
  witness : Witness G e

theorem normal_kernel (A : Action G b) : NormalIn G Whole (Kernel A) :=
  ⟨(Split.kernel_normal A).1,fun _ _ => trivial,
    fun g _ x => ((Split.kernel_normal A).2 g x).mpr⟩

theorem At.cut (a : At B e) {p : Fin n → Fin e.fee.model.size}
    (ep : Onto G e.top e.fee.model.group p) (kill : ∀ x, e.bot x → p x = e.fee.model.group.one)
    (live : ∃ x, (e.top x ∧ Kernel A x) ∧ p x ≠ e.fee.model.group.one) :
    At A (e.cut (Kernel A)) := by
  have norm := normal_kernel A
  have rel : NormalIn G e.top (fun x => e.top x ∧ Kernel A x) :=
    ⟨(a.top.meet norm).group,fun _ h => h.1,fun g _ => (a.top.meet norm).stable g trivial⟩
  exact ⟨a.top.meet norm,a.bot.meet norm,fun _ h => h.2,
    fun _ h => ⟨a.witness.1 _ h.1,h.2⟩,p,
    rel.full a.top.group ep e.fee.model.simple live,fun _ h => kill _ h.1⟩

theorem At.stab (a : At B e) (z) (x) (hx : e.top x) : Stab B Whole z x :=
  ⟨trivial,a.contained x hx z⟩

theorem At.subnormal (a : At B e) {z} (ep : Onto G (Stab B Whole z) T f) :
    Subnormal.Chain T Whole (Image f e.top) := by
  have ch : Subnormal.Chain G Whole e.top := .step .top a.top
  have h := stabilizer B (whole_subgroup _) z
  exact (ch.inside h (a.stab z)).onto h ep

theorem At.conj (a : At B e) (g) : Maps G e.top G e.top (conjugate G g) :=
  Schedule.conjugation (whole_subgroup _) a.top trivial

theorem At.image (a : At B e) {z} (onto : Onto G (Stab B Whole z) T f)
    {p : Fin n → Fin e.fee.model.size} (ep : Onto G e.top e.fee.model.group p)
    (kill : ∀ x, e.bot x → p x = e.fee.model.group.one)
    (g : Fin n) (ker : ∀ x, e.top x → f (conjugate G g x) = T.one →
      p x = e.fee.model.group.one) : Valid T (e.image f) := by
  have hom : Hom G e.top T f := fun x y hx hy => onto.mul _ _ (a.stab _ x hx) (a.stab _ y hy)
  refine ⟨a.subnormal onto,witness_image a.witness.1 a.top.group hom
    ((a.conj (G.inv g)).pull ep) (fun _ h => kill _ (a.bot.stable _ trivial _ h)) ?_⟩
  intro x hx eq
  apply ker _ ((a.conj _).into _ hx)
  rw [← conjugate_mul,G.mul_inv,conjugate_one,eq]

end

section
open SWP.Outer (Kernel)
variable {A : Action G b} {B : Action G d} {e : Event n} {v : Blocks.Map A B} {z : Fin d}
  {C : Action T (v.size z)}

/-! ## Detecting a simple image in one block -/

theorem detect (tr : Blocks.Transitive B) (mod : Layers.Model v z C f) (a : At B e)
    {x} (hx : e.top x) (all : ∀ g, f (conjugate G g x) = T.one) : Kernel A x := by
  intro y
  obtain ⟨g,go⟩ := tr (v.atBlock y) z
  have mem := (a.conj g).into _ hx
  have fix := (mod.kernel (a.contained _ mem z)).mp (all g)
  have eq := fix _ (v.acts (x:=y) rfl go)
  unfold conjugate at eq
  rw [A.mul,A.undo,A.mul] at eq
  exact A.inj _ _ _ eq

theorem pass (tr : Blocks.Transitive B) (mod : Layers.Model v z C f) (a : At B e)
    {p : Fin n → Fin e.fee.model.size} (ep : Onto G e.top e.fee.model.group p)
    (kill : ∀ x, e.bot x → p x = e.fee.model.group.one)
    (ker : ∀ x, e.top x → Kernel A x → p x = e.fee.model.group.one) :
    Valid T (e.image f) := by
  let L := fun g => fiber e.top (fun x => f (conjugate G g x)) T.one
  have norm (g) : NormalIn G e.top (L g) := by
    have hom : Hom G e.top T (fun x => f (conjugate G g x)) := by
      intro x y hx hy
      change f (conjugate G g (G.mul x y)) = _
      rw [conjugate_product,mod.onto.mul _ _ (a.stab z _ ((a.conj g).into _ hx))
        (a.stab z _ ((a.conj g).into _ hy))]
    exact hom.normal a.top.group
  let P := fun g => ∃ x, L g x ∧ p x ≠ e.fee.model.group.one
  let _ : DecidablePred P := fun g => existsDec (fun x => L g x ∧ p x ≠ e.fee.model.group.one)
  rcases casesOf (fun g => ¬P g) with ⟨g,no⟩ | none
  · exact a.image mod.onto ep kill g (fun x hx h =>
      Decidable.byContradiction fun ne => no ⟨x,⟨hx,h⟩,ne⟩)
  have full (g) : Onto G (L g) e.fee.model.group p :=
    (norm g).full a.top.group ep e.fee.model.simple (Decidable.byContradiction (none g))
  obtain ⟨y,ne⟩ := Coord.nonidentity e.fee.model.simple
  obtain ⟨x,hx,h,rfl⟩ := intersection_onto a.top.group e.fee.model.simple ep norm full y
  exact (ne (ker x hx (detect tr mod a hx (fun g => (h g).2)))).elim

theorem block_choice (tr : Blocks.Transitive B) (mod : Layers.Model v z C f)
    (e : Event n) (a : At B e) : Valid T (e.image f) ∨ At A (e.cut (Kernel A)) := by
  obtain ⟨p,ep,kill⟩ := a.witness.2
  rcases casesOf (fun x => (e.top x ∧ Kernel A x) ∧ p x ≠ e.fee.model.group.one) with h|no
  · exact .inr (a.cut ep kill h)
  exact .inl (pass tr mod a ep kill (fun x hx hx' =>
    Decidable.byContradiction fun ne => no x ⟨⟨hx,hx'⟩,ne⟩))

end

section
variable {U : Action G r} {A : Action G b} {q : Blocks.Map U A} {vs ds : List Nat}

/-! ## A uniform bound for a chain of block systems -/

theorem Bound.mono {P : Event n → Prop} (p : Bound P s) (le : s ≤ t) : Bound P t :=
  fun es h e => Nat.le_trans (p es h e) le

theorem chain (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (h : Blocks.Chain U q vs ds) :
    Bound (At A) ((Blocks.prod vs)^5) := by
  induction h with
  | discrete =>
    intro es valid _
    cases es with
    | nil => exact Nat.le_refl _
    | cons e es =>
      have a := valid e (.head _)
      obtain ⟨x,hx,ne⟩ := a.witness.live a.top.group
      exact (ne (faith _ trivial (a.contained _ hx))).elim
  | @step a d A B f vs ds labels prev p z proper adj record ih =>
    have big := Blocks.strict_step (f.transitive tr) p z proper
    have prim := Blocks.primitive_step tr adj z
    obtain ⟨m,T,C,ψ,mod⟩ := Layers.model p z
    obtain ⟨k,len⟩ := Series.length_exists T
    obtain ⟨s,series,le⟩ := input C big mod.faith (mod.transitive prim) (mod.primitive prim) k len
    have up := (factors series).mono (Nat.le_of_lt le)
    have rule := block_choice ((f.thenMap p).transitive tr) mod
    change Bound (At B) ((p.size z * Blocks.prod vs)^5)
    rw [Nat.mul_pow]
    exact combine (image_preserves ψ) (cut_preserves (Outer.Kernel A)) rule up ih

def NormalEvent (G : FinGroup n) (e : Event n) :=
  NormalIn G Whole e.top ∧ NormalIn G Whole e.bot ∧ Witness G e

theorem normal_bound (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (pos : 0 < r) : Bound (NormalEvent G) (r^5) := by
  obtain ⟨B,q,vs,h⟩ := Layers.chain_exists tr pos
  have bound := chain input tr faith h
  rw [Blocks.block_product tr h] at bound
  intro es valid rel
  apply bound es _ rel
  intro e mem
  obtain ⟨top,bot,w⟩ := valid e mem
  exact ⟨top,bot,fun _ _ _ => (show ∀ x y : Fin 1, x = y by decide) _ _,w⟩

end

end SWP.OrbitBudget
