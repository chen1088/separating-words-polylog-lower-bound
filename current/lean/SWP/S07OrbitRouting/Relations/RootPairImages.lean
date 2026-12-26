import SWP.S07OrbitRouting.Relations.RootCompression
import SWP.S07OrbitRouting.Relations.RootPairs

/-! # Joint lists throughout a subgroup step

We number the image of the current subgroup afresh. The next subgroup
maps to exactly the next term in that numbering. Thus compression on
the numbered groups implies joint generation for the original pairs.
-/
namespace SWP.RootPairs.Family
open SWP.PositiveWalk SWP.Section SWP.Counting
open SWP.CosetWords (Whole whole_subgroup SignedGenerates)
open SWP.LevelNames (Inside Short reading)
open SWP.Schedule (Maps Step Model Derived Simple)
open SWP.Probability (sumFin)

variable {n b a K L h f : Nat} {G : FinGroup n} {H : Fin n → Prop} {S : Fin b → Fin n}
  {Y : Fin a → SignedWord b} {W : Fin f → SignedWord b} {A : Family G K} {mods : List Model}

set_option genInjectivity false in
structure Image (A : Family G K) (H : Fin n → Prop) (i : Fin A.count) where
  size : Nat
  T : FinGroup size
  π : Fin n → Fin size
  small : size ≤ 2^(2*K^2)
  maps : Maps G H T Whole π
  exact : ∀ x y, H x → H y → (π x = π y ↔ A.pair i x = A.pair i y)

theorem numbered [DecidablePred H] (A : Family G K) (sub : FiniteSubgroup G H)
    (i : Fin A.count) : Nonempty (A.Image H i) := by
  have hom : Hom G H A.target (A.pair i) := fun x y _ _ => A.hom_pair i x y
  have im := hom.group sub
  obtain ⟨v,d,e⟩ := number _ im.1
  let T := subgroupTable im e
  let π := fun x => d (A.pair i x)
  have dec (x) (hx : H x) : v (π x) = A.pair i x := e.decode _ ⟨x,hx,rfl⟩
  have m : Maps G H T Whole π := by
    refine ⟨sub, whole_subgroup _, ?_, fun _ _ => trivial, ?_⟩
    · intro x y hx hy
      change d (A.pair i (G.mul x y)) = d (A.target.mul (v (π x)) (v (π y)))
      rw [hom x y hx hy,dec x hx,dec y hy]
    intro y _
    obtain ⟨x,hx,r⟩ := e.valid y
    exact ⟨x,hx,(congrArg d r).trans (e.encode _)⟩
  refine ⟨⟨_,T,π,Nat.le_trans (coreCard_le_n _) A.size,m,?_⟩⟩
  intro x y hx hy
  exact ⟨fun eq => (dec x hx).symm.trans ((congrArg v eq).trans (dec y hy)), congrArg d⟩

noncomputable def images [DecidablePred H] (A : Family G K) (sub : FiniteSubgroup G H)
    (i : Fin A.count) := Classical.choice (A.numbered sub i)

variable {i : Fin A.count}

theorem Image.generates (d : A.Image H i) (joint : A.Joint S H Y)
    (ys : ∀ i, Inside G S H (Y i)) : SignedGenerates d.T (reading G S d.π Y) := by
  intro t
  obtain ⟨x,hx,rfl⟩ := d.maps.onto t trivial
  obtain ⟨w,e⟩ := joint i x hx
  obtain ⟨mem,eq⟩ := LevelNames.project d.maps.source d.maps.hom ys w
  exact ⟨w,eq.symm.trans ((d.exact _ _ mem hx).mpr e)⟩

theorem joint_next [DecidablePred H] (D : ∀ i, A.Image H i) (step : Step)
    (ys : ∀ i, Inside G S (Schedule.next G H step) (Y i))
    (span : ∀ i x, Powers.Span (D i).T (reading G S (D i).π Y) x ↔
      Schedule.next (D i).T Whole step x) : A.Joint S (Schedule.next G H step) Y := by
  intro i x hx
  have sub := (D i).maps.source
  obtain ⟨w,e⟩ := (span i _).mpr (((D i).maps.step step).into _ hx)
  obtain ⟨mem,eq⟩ := LevelNames.project sub (D i).maps.hom
    (fun j => Schedule.next_sub sub step _ (ys j)) w
  exact ⟨w,((D i).exact _ _ mem (Schedule.next_sub sub step _ hx)).mp (eq.trans e)⟩

theorem Joint.derived [DecidablePred H] (joint : A.Joint S H Y)
    (big : 2 ≤ K) (alphabet : a ≤ K^h) (sub : FiniteSubgroup G H)
    (ys : ∀ i, Short G S H L (Y i)) :
    ∃ l, l ≤ CellProof.trials K ∧ ∃ Z : Fin l → SignedWord b,
      (∀ j, Short G S (Derived G H) (2 * (K^(h+26) * L) + a*a*(4*L)) (Z j)) ∧
      A.Joint S (Derived G H) Z := by
  let D := A.images sub
  obtain ⟨l,count,Z,cost,span⟩ := RootCompression.derived big alphabet A.limit sub ys
    (fun i => (D i).T) (fun i => (D i).π) (fun i => (D i).small)
    (fun i => (D i).maps.hom) (fun i => (D i).generates joint (fun j => (ys j).1))
  exact ⟨l,count,Z,cost,joint_next D .derived (fun i => (cost i).1) span⟩

/-- The spellings of all relators are fixed before the joint image
is chosen. Only their normal closure is computed in that image. -/
theorem Joint.simple [DecidablePred H] (joint : A.Joint S H Y)
    (big : 2 ≤ K) (alphabet : a ≤ K^h) (sub : FiniteSubgroup G H)
    (ys : ∀ i, Short G S H L (Y i))
    (ws : ∀ i, Inside G S (Simple G H mods) (W i))
    (done : ∀ i, ∀ x,
      Compression.Closure (A.images sub i).T (reading G S (A.images sub i).π W) x ↔
        Simple (A.images sub i).T Whole mods x) :
    ∃ l, l ≤ CellProof.trials K ∧ ∃ Z : Fin l → SignedWord b,
      (∀ j, Short G S (Simple G H mods)
        (2 * (K^(h+26) * L) + sumFin f (fun i => (W i).length)) (Z j)) ∧
      A.Joint S (Simple G H mods) Z := by
  let D := A.images sub
  obtain ⟨l,count,Z,cost,span⟩ := RootCompression.compress big alphabet A.limit sub
    (Schedule.simple_normal sub mods) ys ws (fun i => (D i).T) (fun i => (D i).π)
    (fun i => (D i).small) (fun i => (D i).maps.hom)
    (fun i => (D i).generates joint (fun j => (ys j).1))
  exact ⟨l,count,Z,cost,joint_next D (.simple mods) (fun i => (cost i).1)
    (fun i x => (span i x).trans (done i x))⟩

end SWP.RootPairs.Family
