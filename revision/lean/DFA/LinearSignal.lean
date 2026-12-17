import DFA.CommonNames

/-!
# A two-component Boolean signal with constant cost per gate

The input on finite simple groups below is the covering assertion
of Guralnick and Malle, *Products of conjugacy classes and fixed point
spaces*, arXiv:1005.3756v3, Theorem 1.4. The order restrictions from
that theorem are not used.
-/
namespace DFA.Linear
noncomputable section
open Classical Sampling

variable {G X : Type} [Group G]

def Copies (x y : G) := x*y*x⁻¹

def Covers (z : G × G) :=
  ∀ g : G, g ≠ 1 → ∃ x y : G, Copies x z.1 * Copies y z.2 = g

def TwoClasses : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    Nonabelian G → ∃ z : G × G, Covers z

abbrev Name (X : Type) := Option (X × X)
abbrev Rule (X : Type) := (X × X) × Name X × Name X
abbrev Program (X : Type) := (X × X) × (Rule X × Rule X) × Name X

def read (a : X → G) (z : G × G) : Name X → G
  | none => 1
  | some (i,j) => Copies (a i) z.1 * Copies (a j) z.2

def node (a : X → G) (r : Rule X) (x y : G × G) :=
  let u := Copies (a r.1.1) x.1
  let v := Copies (a r.1.2) x.2
  u*v*(Copies (read a y r.2.1) u * Copies (read a y r.2.2) v)⁻¹

def gate (a : X → G) (r : Rule X × Rule X) (x y : G × G) :=
  (node a r.1 x y,node a r.2 x y)

def atHeight (a : X → G) (p : Program X) : ℕ → G × G
  | 0 => (a p.1.1, a p.1.2)
  | n+1 => gate a p.2.1 (atHeight a p n) (atHeight a p n)

def output (a : X → G) (p : Program X) (n : ℕ) :=
  read a (atHeight a p n) p.2.2

lemma read_one (a : X → G) (m : Name X) : read a 1 m=1 := by
  rcases m with _|⟨i,j⟩ <;> simp [read,Copies]

lemma gate_left (a : X → G) (r : Rule X × Rule X) (y : G × G) :
    gate a r 1 y=1 := by
  apply Prod.ext <;> simp [gate,node,Copies]

lemma gate_right (a : X → G) (r : Rule X × Rule X) (x : G × G) :
    gate a r x 1=1 := by
  apply Prod.ext <;> simp only [gate,node,Copies,read_one,inv_one,mul_one,one_mul,mul_inv_cancel,Prod.fst_one,Prod.snd_one]

variable {a : X → G} {z : G × G}

lemma read_all (full : Function.Surjective a) (cover : Covers z) (g : G) :
    ∃ m : Name X, read a z m = g := by
  by_cases e : g=1
  · exact ⟨none,e.symm⟩
  obtain ⟨x,y,rfl⟩ := cover g e
  obtain ⟨i,rfl⟩ := full x
  obtain ⟨j,rfl⟩ := full y
  exact ⟨some (i,j),rfl⟩

lemma avoid_two (nonab : Nonabelian G) (g : G) : ∃ u : G, u ≠ 1 ∧ g*u ≠ 1 := by
  obtain ⟨x,y,h⟩ := nonab
  have nx : x ≠ 1 := by rintro rfl; exact h (Commute.one_left _)
  have ny : y ≠ 1 := by rintro rfl; exact h (Commute.one_right _)
  by_cases e : g*x=1
  · exact ⟨y,ny,fun t => h (by rw [mul_left_cancel (t.trans e.symm)])⟩
  exact ⟨x,nx,e⟩

lemma copies_move (x y z : G) : Copies (y*x⁻¹) (Copies x z) = Copies y z := by
  simp [Copies,mul_assoc]

lemma node_all (full : Function.Surjective a) (nonab : Nonabelian G)
    (cover : Covers z) (g : G) : ∃ r : Rule X, node a r z z=g := by
  obtain ⟨u,nu,ng⟩ := avoid_two nonab g
  obtain ⟨x,y,e⟩ := cover (g*u) ng
  obtain ⟨c,d,f⟩ := cover u nu
  obtain ⟨v,hv⟩ := read_all full cover (c*x⁻¹)
  obtain ⟨w,hw⟩ := read_all full cover (d*y⁻¹)
  obtain ⟨i,rfl⟩ := full x
  obtain ⟨j,rfl⟩ := full y
  refine ⟨((i,j),v,w),?_⟩
  simp only [node,hv,hw,copies_move,e,f,mul_inv_cancel_right]

/-- One choice of the data works at every height on the given input. -/
theorem program (full : Function.Surjective a) (nonab : Nonabelian G)
    (cover : Covers z) (g : G) : ∃ p : Program X, ∀ n, output a p n=g := by
  obtain ⟨i,h⟩ := full z.1
  obtain ⟨j,k⟩ := full z.2
  obtain ⟨r,hr⟩ := node_all full nonab cover z.1
  obtain ⟨s,hs⟩ := node_all full nonab cover z.2
  obtain ⟨v,hv⟩ := read_all full cover g
  let p : Program X := ((i,j),(r,s),v)
  have good (n : ℕ) : atHeight a p n=z := by
    induction n with
    | zero => exact Prod.ext h k
    | succ n ih =>
      rw [atHeight,ih]
      exact Prod.ext hr hs
  exact ⟨p,fun n => by rw [output,good]; exact hv⟩

end
end DFA.Linear
