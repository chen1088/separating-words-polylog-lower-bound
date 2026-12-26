import DFA.OrbitSlots

/-!
# Converting a prescribed interval into row data

The signed reader may query arbitrary constants. We first
expand each constant into the chosen conjugation-invariant
set. In particular the reader is independent of the duration
of the positive mixed law ultimately requested.
-/
namespace DFA.Revision.Orbit
noncomputable section
open Classical Function Sampling Mixed
open DFA.Schedule

variable {C K T : Type} [Group C] [Group K] [Group T] {n m e d r : ℕ}

def Expand (S : Set T) (n : ℕ) :=
  ∀ j, ∀ z∈S, Slots n (diag T j z) ∧ Slots n (diag T j z⁻¹)

lemma Expand.all {S : Set T} (s : Expand S n) (diam : Diameter S m) (j : ℕ) (x : T) :
    Slots (m*n) (diag T j x) :=
  assemble (diag T j) (diam x) (s j)

def atPower (T : Type) [Group T] (j : ℕ) : (T → T) →* (T → T) where
  toFun f x := f (x^j)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma query (i j : ℕ) (z : T) : atPower T j (diag T i z)=diag T (j*i) z := by
  funext x
  change MulAut.conj ((x^j)^i) z=MulAut.conj (x^(j*i)) z
  rw [pow_mul]

theorem spell {S : Set T} (s : Expand S n) (diam : Diameter S m)
    (read : Control.ReadCost T e) (j : ℕ) :
    Slots (e*(m*n)) (fun x : T => x^j) := by
  apply assemble (atPower T j) (x:=fun x : T => x) read
  rintro _ ⟨i,_,h⟩
  obtain ⟨z,rfl⟩ := MonoidHom.mem_range.mp h
  rw [← map_inv,query,query]
  exact ⟨s.all diam _ _,s.all diam _ _⟩

lemma finish {L : ℕ} (s : Slots n (fun x : T => (x^L)⁻¹)) (large : n<L) :
    ∃ c : ℕ → T, c (L-1)=1 ∧ ∀ g, evaluate g c L=1 := by
  obtain ⟨a,h⟩ := s 1
  let c (i : ℕ) := if i<n then a i else 1
  have last (i) (hi : n ≤ i) : c i=1 := if_neg (not_lt.mpr hi)
  have eq : realize c n=(fun g : T => (g^L)⁻¹) :=
    Eq.trans (Control.prod_agree fun i hi => by simp only [c,if_pos hi]) h
  refine ⟨c,last _ (by omega),fun g => ?_⟩
  rw [telescope,Mixed.pad large.le last,eq,inv_mul_cancel]

theorem mixed_law [Fintype T] {S : Set T} (s : Expand S n) (diam : Diameter S m)
    (read : Control.ReadCost T e) (L : ℕ) (large : e*(m*n)<L) :
    ∃ c : ℕ → T, c (L-1)=1 ∧ ∀ g, evaluate g c L=1 := by
  apply finish _ large
  have pos : 0<Fintype.card T := Fintype.card_pos
  have eq : (fun x : T => (x^L)⁻¹) = (fun x : T => x^(L*(Fintype.card T-1))) := by
    funext x
    rw [pow_mul,inv_eq_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel pos,pow_card_eq_one]
  rw [eq]
  exact spell s diam read _

def saturation (a : C →* T) (S : Set C) :=
  {x | ∃ h c, c∈S ∧ x=MulAut.conj h (a c)}

lemma sat_sub (a : C →* T) (S : Set C) : saturation a S ⊆ letters a := by
  rintro _ ⟨h,c,_,rfl⟩
  exact ⟨h,c,rfl⟩

lemma sat_closed (a : C →* T) {S : Set C} (cl : Rows.ClosedTargets S) :
    Rows.ClosedTargets (saturation a S) := by
  rintro _ ⟨h,c,hc,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := cl c hc
  exact ⟨_,⟨h,x,hx,rfl⟩,_,⟨h,y,hy,rfl⟩,
    (bracket_map ((MulAut.conj h).toMonoidHom.comp a) x y).symm⟩

lemma sat_keep [Fintype C] {a : C →* T} {S : Set C} (t : ℕ)
    (z : T) (hz : z∈saturation a S) : z^(Fintype.card C*t+1)=z := by
  obtain ⟨h,c,_,rfl⟩ := hz
  rw [pow_succ,pow_mul,← map_pow,← map_pow a,pow_card_eq_one,map_one,map_one,one_pow,one_mul]

lemma sat_diam {a : C →* T} (inj : Injective a) {S : Set C} (diam : Diameter S m)
    (na : Nonabelian C) (cl : ClassDiameter T d) : Diameter (saturation a S) d := by
  obtain ⟨x,y,ne⟩ := na
  have ex : ∃ z∈S, z≠1 := by
    by_contra! all
    have one (g : C) : g=1 := by
      obtain ⟨w,rfl,_,h⟩ := diam g
      apply List.prod_eq_one
      intro t ht
      rcases h t ht with h|h
      · exact all _ h
      exact inv_eq_one.mp (all _ h)
    exact ne ((one x).symm ▸ Commute.one_left y)
  obtain ⟨z,hz,nz⟩ := ex
  have non : a z≠1 := fun e => nz (inj (e.trans (map_one a).symm))
  intro g
  apply Sampling.Cost.mono (cl _ non g)
  rintro _ ⟨h,rfl⟩
  exact ⟨h,z,hz,rfl⟩

def index (M e m n : ℕ) := M*(e*(m*n))

theorem model [Fintype T] [Fintype C] [IsSimpleGroup C] (a : C →* T)
    (inj : Injective a) (na : Nonabelian C) (cl : ClassDiameter T m)
    (read : Control.ReadCost T e) (expands : Expand (letters a) n) :
    Nonempty (Rows.Model T (index (Fintype.card C) e m n) m e) := by
  obtain ⟨S,closed,small⟩ := Deep.closed_set na
  have diam := sat_diam inj small na cl
  have allowed : Expand (saturation a S) n :=
    fun j z h => expands j z (sat_sub a S h)
  let l := index (Fintype.card C) e m n
  have big : e*(m*n)<l+1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨c,hc,h⟩ := mixed_law allowed diam read (l+1) big
  exact ⟨⟨_,c,hc,h,sat_keep _,sat_closed a closed,diam,read⟩⟩

end
end DFA.Revision.Orbit
