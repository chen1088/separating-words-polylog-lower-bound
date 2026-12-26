import SWP.S08OrbitComparisons.Root.Layer

/-! # Charge both naming rules and discharge the relation input of a layer -/
namespace SWP.RootLevel.Layer
open SWP.PositiveWalk
open SWP.RootPairs (Family ListAt)
open SWP.LevelNames (Short)
open SWP.Schedule (Model)
open SWP.RootRelations (Context)
variable {n b K Q h L i e : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {A : Family G K} {mods : List Model}

private theorem charge {X : Context} (pos : 0 < Q)
    (le : e ≤ Naming.orderExp 8 + Naming.naturalExp 72)
    (fixed : X.Named (Q^e*(Q^14*L)))
    (src : ∀ t, Q^14*L ≤ t → ∀ h, X.Source t h (Q^e*4^h*t)) :
    X.Names Q L nameCost := by
  constructor
  · apply Context.fixed_raise fixed
    rw [← Nat.mul_assoc,← Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.add_le_add_right le 14))
  intro t len h
  have room : Q^14*L ≤ t := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.le_add_left _ _))) len
  apply Context.source_raise (src t room h)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right pos (Nat.le_trans le (Nat.le_add_right _ _))))

variable (p : Layer G S H mods Q L)

theorem shortAt {t} (le : Q^14*L ≤ t) (j) : Short G S H t (p.Z j) :=
  ⟨(p.short j).1,Nat.le_trans (p.short j).2 le⟩

theorem names (sub : FiniteSubgroup G H) (pos : 0 < Q) :
    (p.chart.context sub S).Names Q L nameCost := by
  have simple (j) : SimpleQuotients.NonabelianSimple (group mods j) := (mods.get j).simple
  have hom j π (ok : p.chart.valid j π) := (p.chart.onto j π ok).mul
  cases p.coding with
  | order C small models supply ok =>
    have given j π h := And.intro (hom j π h) (ok j π h)
    apply charge (e:=Naming.orderExp 8) pos (Nat.le_add_right _ _)
    · exact LevelNames.fixed_order supply sub p.short simple given
    exact fun _ ht => LeafWords.order_source supply sub (p.shortAt ht) simple given
  | natural C small supply d act alt low le distinct ok =>
    have given j π h := And.intro (hom j π h)
      (And.intro (Nat.le_trans (by decide : 9 ≤ 10) (low j)) (ok j π h))
    apply charge (e:=Naming.naturalExp 72) pos (Nat.le_add_left _ _)
    · exact LevelNames.fixed_natural supply sub p.short act alt distinct given
    exact fun _ ht => LeafWords.natural_source supply sub (p.shortAt ht) act alt distinct given

theorem models (sub : FiniteSubgroup G H) : (p.chart.context sub S).Models Q := by
  refine ⟨p.few,fun i => ⟨p.degree i,?_⟩⟩
  cases p.coding with
  | order _ _ ms _ _ => exact .inl (ms.size i)
  | natural _ _ _ d act alt low le _ _ => exact .inr ⟨d i,low i,le i,act i,alt i⟩

include p in
theorem relations [DecidablePred H] (sub : FiniteSubgroup G H) (big : 2 ≤ Q) (ge : K ≤ Q)
    (y : ListAt A S H h L) (count : y.a ≤ Q) :
    RootPairs.Relations y sub mods (Q^Context.exponent nameCost) := by
  let _ : DecidablePred (p.chart.context sub S).H := (inferInstance : DecidablePred H)
  exact Context.relations (X:=p.chart.context sub S) (A:=A) big ge (p.models sub) y count
    (p.names sub (by omega))

end SWP.RootLevel.Layer
