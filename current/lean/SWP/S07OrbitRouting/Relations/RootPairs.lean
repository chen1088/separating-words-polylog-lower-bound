import SWP.S08OrbitComparisons.Root.Scene

/-! # Bounded family of assignment pairs

Index a separating family by the two images of the generators in a
common symmetric group. Taking all ordered pairs now includes each
diagonal, with a bound independent of the size of the simultaneous group.
-/
namespace SWP.RootPairs
open SWP.Counting SWP.PositiveWalk SWP.Section
open SWP.CosetWords (SignedGenerates)
open SWP.LevelNames (Inside reading)
open SWP.Extract (pack)

variable {n m k b a K : Nat} {G : FinGroup n} {T : FinGroup m} {H : Fin n → Prop}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {Y : Fin a → SignedWord b}

set_option genInjectivity false in
structure Family (G : FinGroup n) (K : Nat) where
  m : Nat
  T : FinGroup m
  small : m ≤ 2^(K^2)
  F : Fin (m*m) → Fin n → Fin m
  hom : ∀ i, KernelTests.Hom G T (F i)
  sep : ∀ x, (∀ i, F i x = T.one) → x = G.one
  values : Gain.Pair m m
  indices : Gain.Pair (m*m) (m*m)

theorem choices (j : Reduce.Separating G gen K) :
    Nonempty (Family G K) := by
  obtain ⟨m,T,U,faith,s,R,hom,sep⟩ := ModelList.separate j
  obtain ⟨D⟩ := Gain.pairs m m
  obtain ⟨I⟩ := Gain.pairs (m*m) (m*m)
  let tag (p : Fin n → Fin m) := pack (p (gen 0)) (p (gen 1))
  have unique {p q : Fin n → Fin m} (u : KernelTests.Hom G T p) (v : KernelTests.Hom G T q)
      (e : tag p = tag q) : p = q := by
    have at_gen (i) : p (gen i) = q (gen i) := by
      have c := Extract.unpack e
      have d : i = 0 ∨ i = 1 := by omega
      rcases d with rfl | rfl
      · exact c.1
      exact c.2
    funext x
    obtain ⟨w,rfl⟩ := j.generated x
    exact (CosetWords.map_eval G T p u gen (fun i => q (gen i)) at_gen w).trans
      (CosetWords.map_eval G T q v gen _ (fun _ => rfl) w).symm
  have each (i : Fin (m*m)) : ∃ p, KernelTests.Hom G T p ∧ ∀ z, tag (R z) = i → p = R z := by
    by_cases h : ∃ z, tag (R z) = i
    · obtain ⟨z,rfl⟩ := h
      exact ⟨R z, hom z, fun y e => unique (hom z) (hom y) e.symm⟩
    exact ⟨fun _ => T.one, fun _ _ => (T.one_mul _).symm, fun z e => (h ⟨z,e⟩).elim⟩
  obtain ⟨F,ok⟩ := CosetWords.finite_selection _ each
  refine ⟨⟨m,T,Nat.le_trans (Primitive.faith_order faith) (OrbitAction.factorial _),
    F,fun i => (ok i).1,?_,D,I⟩⟩
  intro x hx
  apply sep x
  intro z
  rw [← (ok _).2 z rfl]
  exact hx _

namespace Family
variable (A : Family G K)

def count := (A.m*A.m)*(A.m*A.m)
def target := A.values.table A.T A.T
def pair (i : Fin A.count) (x) :=
  pack (A.F (A.indices.left i) x) (A.F (A.indices.right i) x)

theorem hom_pair (i) : KernelTests.Hom G A.target (A.pair i) := by
  intro x y
  unfold pair target
  rw [A.hom, A.hom, A.values.mul]

theorem size : A.m*A.m ≤ 2^(2*K^2) := by
  rw [Nat.two_mul (K^2),Nat.pow_add]
  exact Nat.mul_le_mul A.small A.small

theorem limit : A.count ≤ 2^(4*K^2) := by
  rw [show 4*K^2 = 2*K^2 + 2*K^2 by omega, Nat.pow_add]
  exact Nat.mul_le_mul A.size A.size

/-- Joint generation in the actual images, expressed by lifting each
element simultaneously on both assignments. -/
def Joint (S : Fin b → Fin n) (H : Fin n → Prop) (Y : Fin a → SignedWord b) :=
  ∀ i x, H x → ∃ w, A.pair i (evalWord G S (CosetWords.lift Y w)) = A.pair i x

theorem detects [DecidablePred H] (sub : FiniteSubgroup G H)
    {π : Fin n → Fin m} (simple : SimpleQuotients.NonabelianSimple T) (onto : Onto G H T π) :
    ∃ i, ∀ x, H x → A.F i x = A.T.one → π x = T.one := by
  obtain ⟨D,_⟩ := Extract.choose
    (fun i => fun _ : RootScene.ImageData G A.T (A.F i) => True)
    (fun i => RootScene.imageData (A.F i) (A.hom i))
  have fam : OrbitAction.Family G (fun i => (D i).group) (fun i => (D i).map) := by
    refine ⟨fun i => (D i).epi,?_⟩
    intro x hx
    apply A.sep x
    intro i
    rw [← (D i).link,hx,(D i).hom.one]
  obtain ⟨i,hit⟩ := OrbitAction.detect fam sub simple onto
  refine ⟨i,fun x hx e => hit x hx ((D i).injective _ _ ?_)⟩
  rw [(D i).link,e,(D i).hom.one]

theorem agrees {π : Fin n → Fin m} (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (i) (kill : ∀ z, H z → A.F i z = A.T.one → π z = T.one)
    {x y} (hx : H x) (hy : H y) (e : A.F i x = A.F i y) : π x = π y := by
  have h := kill _ (sub.2.1 _ _ hx (sub.2.2 _ hy)) (by
    rw [A.hom,CosetWords.map_inv G A.T _ (A.hom i),e,A.T.mul_inv])
  rw [hom _ _ hx (sub.2.2 _ hy),hom.inv sub hy] at h
  exact (SimpleQuotients.ratio_one _ _ _).mp h

variable {A} {P : FinGroup k} {π : Fin n → Fin m} {ρ : Fin n → Fin k}

theorem Joint.lift [DecidablePred H] (joint : A.Joint S H Y)
    (sub : FiniteSubgroup G H) (inside : ∀ i, Inside G S H (Y i))
    (hs : SimpleQuotients.NonabelianSimple T) (p : Onto G H T π)
    (ht : SimpleQuotients.NonabelianSimple P) (q : Onto G H P ρ)
    (x) (hx : H x) : ∃ w, π (evalWord G S (CosetWords.lift Y w)) = π x ∧
      ρ (evalWord G S (CosetWords.lift Y w)) = ρ x := by
  obtain ⟨i,u⟩ := A.detects sub hs p
  obtain ⟨j,v⟩ := A.detects sub ht q
  obtain ⟨w,e⟩ := joint (pack i j) x hx
  unfold pair at e
  rw [A.indices.fst,A.indices.snd] at e
  have mem := (LevelNames.project sub p.mul inside w).1
  exact ⟨w,A.agrees sub p.mul i u mem hx (Extract.unpack e).1,
    A.agrees sub q.mul j v mem hx (Extract.unpack e).2⟩

theorem Joint.generates [DecidablePred H] (joint : A.Joint S H Y)
    (sub : FiniteSubgroup G H) (inside : ∀ i, Inside G S H (Y i))
    (hs : SimpleQuotients.NonabelianSimple T) (p : Onto G H T π) :
    SignedGenerates T (reading G S π Y) := by
  intro t
  obtain ⟨x,hx,rfl⟩ := p.surj t
  obtain ⟨w,h,_⟩ := joint.lift sub inside hs p hs p x hx
  exact ⟨w,(LevelNames.project sub p.mul inside w).2.symm.trans h⟩

end Family
end SWP.RootPairs
