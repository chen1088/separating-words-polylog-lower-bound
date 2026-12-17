import DFA.FormGenerators
import DFA.LinearGenerators
import DFA.ReaderRow
import DFA.HighVisit

/-!
# Classical rows from the natural representations

Only ordinary structural facts about the full group and its
projective section enter the model. The paired block, the word
with constants, the column reductions, the scalar choice and the
reader are constructed in the proof. So are a bounded list of
generators and the proof of absolute irreducibility.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Sampling Series MatrixGroup

/-- Classical groups of large dimension in their natural coordinates.
Here q is the field size for the entries, including the extension
of degree two in the unitary case. -/
structure NaturalModel (T : Type) [Group T] (q d : ℕ) where
  F : Type
  I : Type
  K : Type
  G : Type
  Q : Type
  [field : Field F]
  [finiteF : Fintype F]
  [finiteI : Fintype I]
  [dec : DecidableEq I]
  [covering : Group K]
  [full : Group G]
  [quotient : Group Q]
  [solvable : IsSolvable Q]
  [finiteK : Fintype K]
  [finiteG : Fintype G]
  [finiteQ : Fintype Q]
  ρ : K →* Square I F
  τ : G →* Square I F
  p : K →* T
  π : G →* Q
  order : Fintype.card F=q
  dimension : Fintype.card I=d
  large : 128≤d
  proj : Projective ρ p
  geometry : Ambient τ
  sequence : Cover ρ τ π
  index : Fintype.card Q≤q^36

def Natural : Feature := fun T _ _ q d => ∃ m≤d, Nonempty (NaturalModel T q m)

theorem geometry_forces {I F G Q : Type} [Field F] [Fintype F] [Fintype I]
    [DecidableEq I] [Group G] [Group Q] [IsSolvable Q]
    {τ : G →* Square I F} {π : G →* Q}
    (geom : Ambient τ) (faith : Injective τ) (large : 128≤Fintype.card I) :
    Forces π.ker 11 (MatrixGroup.Enough τ) := by
  rcases geom with full|⟨H,n,_,⟨D⟩,full⟩
  · exact (Elementary.generated full faith (by omega)).raise (by decide)
  have hn : 8≤n := by have := Block.space D.order; omega
  obtain ⟨B⟩ := Geometry.frame (π:=π) D hn faith full
  exact Geometry.Frame.generated (D:=B) faith

theorem natural_properties {I F K G Q T : Type} [Field F] [Fintype F] [Fintype I]
    [DecidableEq I] [Group K] [Group G] [Group Q] [IsSolvable Q] [Group T] [IsSimpleGroup T]
    {ρ : K →* Square I F} {τ : G →* Square I F} {π : G →* Q} {p : K →* T}
    (geom : Ambient τ) (seq : Cover ρ τ π) (proj : Projective ρ p)
    (large : 128≤Fintype.card I) : Seeds T ∧ Absolute ρ :=
  discharge seq proj (geometry_forces geom seq.faith large)

theorem natural_seeds : Seeded Natural := by
  rintro T _ _ _ q d ⟨m,dim,⟨F,I,K,G,Q,ρ,τ,p,π,rfl,rfl,large,proj,geom,seq,_⟩⟩
  exact (natural_properties geom seq proj large).1

def naturalRate := MatrixGroup.rowRate (Nat.factorial 8) 64 16

theorem natural_rows (length : Descent.CoarseLength) (out : Assembly.OuterBound)
    : RowEstimates Natural naturalRate 2 := by
  rintro T _ _ _ nt q d ⟨m,dim,⟨F,I,K,G,Q,ρ,τ,p,π,rfl,rfl,large,proj,geom,seq,index⟩⟩ w limit
  have abs := (natural_properties geom seq proj large).2
  obtain ⟨l,steps,⟨R⟩⟩ := geom.reduce (by omega)
  obtain ⟨a,⟨A⟩,inj⟩ := Block.factors geom seq proj large
  letI := Block.simple
  apply MatrixGroup.rows length out proj abs seq index R steps
    (J:=Block.Slot) (by rw [Block.slots]; omega) A inj Block.na nt Block.small
  rw [Block.slots]
  have l := Nat.mul_le_mul_right (gain (Fintype.card F)) (Nat.succ_le_succ dim)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ l))
    (Nat.pow_le_pow_left (gain_mono l) _)).trans limit

end
end DFA.Revision
