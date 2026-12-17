import DFA.ProperImages

/-!
# Row data for small simple factors

A finite simple group contains a nontrivial set closed under
conjugation in which each element is a single commutator of two
others from the set. Taking a minimal bracket-closed invariant set
gives this weaker assertion without a commutator theorem.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Sampling Rows Control Bounds
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {r : ℕ}

def Stable (S : Set G) : Prop :=
  (∃ x ∈ S, x≠1) ∧ (∀ g x, x∈S → g*x*g⁻¹∈S) ∧
  ∀ x∈S, ∀ y∈S, Sampling.bracket x y∈S

theorem closed_set (ha : Nonabelian G) :
    ∃ S : Set G, ClosedTargets S ∧ Diameter S (Fintype.card G) := by
  have full : Stable (Set.univ : Set G) := by
    obtain ⟨x,hx⟩ := exists_ne (1 : G)
    exact ⟨⟨x,Set.mem_univ _,hx⟩,fun _ _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _⟩
  let U := {S : Set G | Stable S}
  obtain ⟨S,hS,min⟩ := Set.Finite.exists_minimal_wrt id U (Set.toFinite _) ⟨_,full⟩
  obtain ⟨⟨x,hx,nx⟩,conj,stay⟩ := hS
  let T := {z : G | ∃ y∈S, ∃ t∈S, Sampling.bracket y t=z}
  have sub : T ⊆ S := by
    rintro _ ⟨y,hy,t,ht,rfl⟩
    exact stay y hy t ht
  have next : Stable T := by
    obtain ⟨g,hg⟩ := conjugate_noncommuting simple_diameter ha nx nx
    refine ⟨⟨_,⟨x,hx,_,conj g x hx,rfl⟩,hg⟩,?_,fun y hy t ht => ⟨y,sub hy,t,sub ht,rfl⟩⟩
    rintro k _ ⟨u,hu,v,hv,rfl⟩
    refine ⟨_,conj k u hu,_,conj k v hv,?_⟩
    exact (bracket_map (MulAut.conj k).toMonoidHom u v).symm
  refine ⟨S,fun _ h => (min T next sub).le h,fun z => Cost.mono (simple_diameter x nx z) ?_⟩
  rintro _ ⟨g,rfl⟩
  exact conj g _ hx

structure RowData (G : Type) [Group G] [Fintype G] (r : ℕ) where
  n : ℕ
  d : ℕ
  e : ℕ
  model : Rows.Model G n d e
  prime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p ≤ 2^r
  index : Upper r 1637 n
  pieces : Upper r 2 d
  read : Upper r 168 e

theorem finite_data (ha : Nonabelian G) (cap : Fintype.card G ≤ 2^r) :
    Nonempty (RowData G r) := by
  let m := Fintype.card G
  let n := m * Mixed.duration m
  have big : Mixed.duration m < n+1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨c,hc,law⟩ := Mixed.bounded_mixed le_rfl ha _ big
  obtain ⟨S,cl,diam⟩ := closed_set ha
  have v : Upper r 1 m := Upper.initial cap
  have prod : Upper r 17 (productCost m m) :=
    v.mul (v.mul ((v.times 2).add (((v.plus.pow 2).times 4).mul (v.times 4).plus)))
  refine ⟨n,m,productCost m m,⟨S,c,by simpa using hc,law,?_,cl,diam,bounded_read ha⟩,
    fun _ _ dv => (Nat.le_of_dvd Fintype.card_pos dv).trans cap,
    (v.mul (short_duration v)).mono (by decide),v.mono (by decide),prod.mono (by decide)⟩
  intro z _
  rw [pow_succ,show n=m*Mixed.duration m from rfl,pow_mul,pow_card_eq_one,one_pow,one_mul]

variable {D E : ℕ} {P : Finset Splitting.Resilient.Key}

abbrev Selected (D r : ℕ) (P : Finset Splitting.Resilient.Key) :=
  {t : Case D r // t.selected P}
def factors (t : Selected D r P) : Power t.val.G := Classical.choice (simple_power t.property.2)

lemma factor_size (c : Config D r E) (t : Selected D r P) (i : (factors t).I) :
    Fintype.card (factors t).T ≤ 2^r :=
  (Fintype.card_le_of_surjective _ ((factors t).onto i)).trans
    ((Fintype.card_le_of_injective _ t.val.N.subtype_injective).trans
      ((t.val.section_of.size c.cap).trans (Nat.pow_le_pow_right (by decide) c.exponent)))

abbrev Axis (D r : ℕ) (P : Finset Splitting.Resilient.Key) :=
  Σ t : Selected D r P, (factors t).I

def data (c : Config D r E) (t : Axis D r P) : RowData (factors t.1).T r :=
  Classical.choice (finite_data (factors t.1).nonab (factor_size c _ t.2))

def grid (c : Config D r E) (t : Axis D r P) : Physical.Grid Unit where
  G := (factors t.1).T
  Y := Unit
  h := t.1.val.h
  pos := t.1.val.pos
  n := (data c t).n
  d := (data c t).d
  e := (data c t).e
  model := (data c t).model
  spell z := Classical.choose (spells_of_cost ((data c t).model.diam z))
  spells z := Classical.choose_spec (spells_of_cost ((data c t).model.diam z))
  s _ := spin _ t.1.val.pos
  v _ := 1
  shift _ := Stream.rotate_shift _ _
  period _ := Stream.rotate_period _ 1
  a _ _ := 1

lemma grid_size (c : Config D r E) : Physical.Size (grid (P:=P) c) r r :=
  ⟨le_rfl,fun t => t.1.val.small,fun t => (data c t).prime,
    fun t => (data c t).index,fun t => (data c t).pieces,fun t => (data c t).read⟩

end
end DFA.Deep
