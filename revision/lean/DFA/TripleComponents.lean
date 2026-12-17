import DFA.SmallSupport

/-!
# Finding a large component of triples in a dense family
-/

/-! A 3-cycle in swap notation, including the exact support. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv Perm
variable {E : Type} [Fintype E] [DecidableEq E] {u : Perm E}

lemma triple_form (h : u.IsThreeCycle) :
    ∃ x y z : E, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ u.support = {x,y,z} ∧
      u = swap x z * swap x y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.support.card by rw [h.card_support]; decide)
  let y := u x
  let z := u y
  have xy : x ≠ y := (mem_support.mp hx).symm
  have yz : y ≠ z := u.injective.ne xy
  have back : u z=x := by
    have p : u^3 = 1 := h.orderOf ▸ pow_orderOf_eq_one u
    rw [show 3=2+1 from rfl,pow_succ',pow_two] at p
    exact DFunLike.congr_fun p x
  have xz : x ≠ z := fun e => xy (back.symm.trans (congrArg u e.symm))
  have s : u.support = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset (apply_mem_support.mpr hx)
        (singleton_subset_iff.mpr (apply_mem_support.mpr (apply_mem_support.mpr hx))))
    simp [h.card_support,xy,xz,yz]
  refine ⟨x,y,z,xy,xz,yz,s,?_⟩
  apply Perm.ext
  intro a
  rw [Perm.mul_apply]
  by_cases ax : a=x
  · rw [ax,swap_apply_left,swap_apply_of_ne_of_ne xy.symm yz]
  by_cases ay : a=y
  · rw [ay,swap_apply_right,swap_apply_left]
  by_cases az : a=z
  · rw [az,swap_apply_of_ne_of_ne xz.symm yz.symm,swap_apply_right,back]
  rw [swap_apply_of_ne_of_ne ax ay,swap_apply_of_ne_of_ne ax az]
  exact not_mem_support.mp (by simp [s,ax,ay,az])

end
end DFA.DiameterProof

/-! Elementary index estimates, avoiding Stirling's formula. For m large
and j=floor(m/10), a loss of (10/9)^m is less than 4^j. -/
namespace DFA.DiameterProof
variable {j k m t : ℕ}

lemma index_loss (big : 2000 ≤ m) : 10^m < 9^m*4^(m/10) := by
  let j := m/10
  have h : m ≤ 12*j := by unfold j; omega
  have p : 0 < j := by unfold j; omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (9^(12*j-m)))
  calc
    _ ≤ 10^(12*j-m)*10^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 9≤10) _)
    _ = (10^12)^j := by rw [←pow_add,Nat.sub_add_cancel h,pow_mul]
    _ < (9^12*4)^j := Nat.pow_lt_pow_left (by decide) p.ne'
    _ = _ := by rw [mul_pow,←pow_mul,←mul_assoc,←pow_add (9:ℕ) (12*j-m),Nat.sub_add_cancel h]

lemma factorial_exp (h : 64 ≤ t) : 16^t ≤ t.factorial := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ',Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

lemma large_factorial (big : 2000 ≤ m) (le : m/10 ≤ 2*t) :
    10^m < 9^m*t.factorial := by
  apply (index_loss big).trans_le
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) le).trans ?_)
  rw [pow_mul]
  exact factorial_exp (by omega)

lemma spread_choose (le : 8*j ≤ m) : 8^j ≤ m.choose j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    obtain _|n := m
    · omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    rw [←Nat.succ_mul_choose_eq,pow_succ',mul_comm (8:ℕ),mul_assoc,mul_comm (8:ℕ)]
    simpa [mul_comm] using Nat.mul_le_mul (ih (m:=n) (by omega)) le

lemma monotone_choose (le : j ≤ k) (hi : k ≤ m/2) : m.choose j ≤ m.choose k := by
  induction k,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma separate_choose (lo : m/10 ≤ k) (hi : m/10 ≤ m-k) (top : k ≤ m) :
    8^(m/10) ≤ m.choose k := by
  apply (spread_choose (m:=m) (by omega)).trans
  by_cases d : k ≤ m/2
  · exact monotone_choose lo d
  rw [← Nat.choose_symm top]
  exact monotone_choose hi (by omega)

lemma large_subset_index (big : 2000 ≤ m) (lo : m/10 ≤ k) (hi : m/10 ≤ m-k)
    (top : k ≤ m) : 10^m*2^(m/10) < 9^m*m.choose k := by
  apply (Nat.mul_lt_mul_of_pos_right (index_loss big) (Nat.two_pow_pos _)).trans_le
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (separate_choose lo hi top)

end DFA.DiameterProof

/-! A minimal base argument inside an arbitrary large set of points. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)} {U B : Finset E}

def Dense (P : Set (Perm E)) : Prop :=
  9^Fintype.card E*(Fintype.card E).factorial ≤ 10^Fintype.card E*Fintype.card P

def BaseOn (P : Set (Perm E)) (U B : Finset E) : Prop :=
  ∀ g : Perm E, Sampling.Cost P 2 g → g.support ⊆ U → (∀ x ∈ B, g x=x) → g=1

lemma point_bound (base : BaseOn P U B) :
    (U \ B).card.factorial * Fintype.card P ≤ (Fintype.card E).factorial := by
  let A := (U \ B)ᶜ
  let f (g : P) : ↥A ↪ E := (Function.Embedding.subtype (· ∈ A)).trans g.val.toEmbedding
  have inj : Function.Injective f := by
    intro g h e
    have eq (x : E) (a : x ∈ A) : g.val x = h.val x := DFunLike.congr_fun e ⟨x,a⟩
    have fix (x : E) (a : x ∈ A) : (g.val⁻¹*h.val) x=x := by
      rw [Perm.mul_apply,←eq _ a,Perm.inv_apply_self]
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply base _ ((Sampling.Cost.letter g.property).inv.mul (Sampling.Cost.letter h.property))
    · intro x hx
      by_contra ne
      exact mem_support.mp hx (fix x (by simp [A,ne]))
    exact fun x hx => fix x (by simp [A,hx])
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_embedding_eq,Fintype.card_coe] at h
  have a : Fintype.card E - A.card = (U \ B).card := by
    have s := card_le_univ (U \ B)
    unfold A
    rw [card_compl]
    omega
  apply (Nat.mul_le_mul_left _ h).trans
  rw [←a,Nat.factorial_mul_descFactorial (card_le_univ A)]

lemma base_long (big : 2000 ≤ Fintype.card E) (dense : Dense P)
    (base : BaseOn P U B) : 2*(U \ B).card < Fintype.card E/10 := by
  by_contra! hi
  have l := large_factorial big hi
  have p : 0 < Fintype.card P := by
    by_contra! e
    unfold Dense at dense
    rw [show Fintype.card P = 0 by omega,mul_zero] at dense
    exact (not_le_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _))) dense
  have q := Nat.mul_lt_mul_of_pos_right l p
  rw [mul_assoc] at q
  exact (not_le_of_gt q) ((Nat.mul_le_mul_left _ (point_bound base)).trans dense)

lemma no_base (bad : ¬BaseOn P U B) :
    ∃ g, Sampling.Cost P 2 g ∧ g.support ⊆ U ∧ (∀ x ∈ B, g x=x) ∧ g ≠ 1 := by
  unfold BaseOn at bad
  push_neg at bad
  exact bad

lemma minimal_base (P : Set (Perm E)) (U : Finset E) :
    ∃ D ⊆ U, BaseOn P U D ∧ ∀ B ⊆ U, B.card < D.card → ¬ BaseOn P U B := by
  let F := U.powerset.filter (BaseOn P U)
  have full : BaseOn P U U := by
    intro g _ sub fix
    ext x
    by_contra ne
    exact ne (fix x (sub (mem_support.mpr ne)))
  obtain ⟨D,h,le⟩ := exists_min_image F card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,full⟩⟩
  exact ⟨D,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,
    fun B u b p => (Nat.not_le.mpr b) (le B (mem_filter.mpr ⟨mem_powerset.mpr u,p⟩))⟩

end
end DFA.DiameterProof

/-! The components of the triples in a permutation group. The proof
uses multiplication of two transpositions and conjugation. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm
variable {E : Type} [DecidableEq E] {G : Subgroup (Perm E)} {x y z w b : E}

def Trip (G : Subgroup (Perm E)) (x y z : E) : Prop := swap x y * swap x z ∈ G

lemma Trip.flip (h : Trip G x y z) : Trip G x z y := by
  unfold Trip at *
  simpa using G.inv_mem h

lemma Trip.rotate (h : Trip G x y z) (xz : x ≠ z) (yz : y ≠ z) :
    Trip G y x z := by
  unfold Trip
  rw [swap_comm y x,mul_swap_eq_swap_mul,swap_apply_right,swap_apply_of_ne_of_ne xz.symm yz.symm]
  exact h.flip

lemma Trip.replace (h : Trip G x y z) (f : Trip G x z w) : Trip G x y w := by
  have g := G.mul_mem h f
  unfold Trip at *
  rwa [mul_assoc,swap_mul_self_mul] at g

lemma Trip.transport (h : Trip G x y z) {g : Perm E} (hg : g ∈ G) :
    Trip G (g x) (g y) (g z) := by
  have q := G.mul_mem (G.mul_mem hg h) (G.inv_mem hg)
  unfold Trip at *
  rwa [← mul_assoc g,mul_swap_eq_swap_mul g x y,mul_assoc _ g,
    mul_swap_eq_swap_mul g x z,←mul_assoc,mul_inv_cancel_right] at q

def Linked (G : Subgroup (Perm E)) (x y : E) : Prop :=
  x=y ∨ ∃ z, x ≠ z ∧ y ≠ z ∧ Trip G x y z

lemma Linked.symm (h : Linked G x y) : Linked G y x := by
  rcases h with rfl|⟨z,a,b,t⟩
  · exact .inl rfl
  exact .inr ⟨z,b,a,t.rotate a b⟩

lemma Linked.transport (h : Linked G x y) {g : Perm E} (hg : g ∈ G) :
    Linked G (g x) (g y) := by
  rcases h with rfl|⟨z,a,b,t⟩
  · exact .inl rfl
  exact .inr ⟨g z,g.injective.ne a,g.injective.ne b,t.transport hg⟩

lemma Linked.triple (h : Linked G x y) (f : Linked G x z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Trip G x y z := by
  obtain ⟨a,xa,ya,s⟩ := h.resolve_left xy
  obtain ⟨b,xb,zb,t⟩ := f.resolve_left xz
  by_cases az : a=z
  · exact az ▸ s
  by_cases by' : b=y
  · exact by' ▸ t.flip
  by_cases same : a=b
  · subst b
    exact s.replace t.flip
  let g := swap x b * swap x z
  have v : Trip G (g x) (g y) (g a) := s.transport t.flip
  have gx : g x=z := by simp [g,swap_apply_of_ne_of_ne xz.symm zb]
  have gy : g y=y := by
    simp [g,swap_apply_of_ne_of_ne xy.symm yz,swap_apply_of_ne_of_ne xy.symm (Ne.symm by')]
  have ga : g a=a := by
    simp [g,swap_apply_of_ne_of_ne xa.symm az,swap_apply_of_ne_of_ne xa.symm same]
  rw [gx,gy,ga] at v
  exact ((s.rotate xa ya).replace (v.rotate (Ne.symm az) ya).flip).rotate yz xz

lemma Linked.trans (h : Linked G x y) (f : Linked G y z) : Linked G x z := by
  by_cases xy : x=y
  · exact xy.symm ▸ f
  by_cases yz : y=z
  · exact yz ▸ h
  by_cases xz : x=z
  · exact .inl xz
  exact .inr ⟨y,xy,Ne.symm yz,((h.symm.triple f (Ne.symm xy) yz xz).rotate yz xz).flip⟩

end
end DFA.DiameterProof

/-! Every sufficiently large subset supports a short 3-cycle. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)} {U : Finset E}

lemma triple_of_long (length : ∀ D ⊆ U, BaseOn P U D → (U \ D).card < D.card) :
    ∃ g, Sampling.Cost P 8 g ∧ g.IsThreeCycle ∧ g.support ⊆ U := by
  obtain ⟨D,du,base,small⟩ := minimal_base P U
  have less := length D du base
  obtain ⟨u,cu,su,fu,nu⟩ := no_base (small (U \ D) sdiff_subset (by omega))
  have inc : u.support ⊆ D := by
    intro y hy
    by_contra ne
    exact mem_support.mp hy (fu y (mem_sdiff.mpr ⟨su hy,ne⟩))
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0<1) (one_lt_card_support_of_ne_one nu))
  have dx := inc hx
  obtain ⟨v,cv,sv,fv,nv⟩ := no_base
    (small (D.erase x) ((erase_subset _ _).trans du) (card_erase_lt_of_mem dx))
  have vx : x ∈ v.support := by
    by_contra bad
    apply nv
    apply base _ cv sv
    intro y hy
    by_cases n : y=x
    · rw [n]; exact not_mem_support.mp bad
    exact fv y (mem_erase.mpr ⟨n,hy⟩)
  have one : u.support ∩ v.support = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,vx⟩))
    intro y hy
    apply mem_singleton.mpr
    by_contra ne
    exact mem_support.mp (mem_inter.mp hy).2
      (fv y (mem_erase.mpr ⟨ne,inc (mem_inter.mp hy).1⟩))
  refine ⟨bracket u v, (cv.mul cu).inv.mul (cu.mul cv),meet_once (by rw [one,card_singleton]),?_⟩
  intro y hy
  by_contra ne
  have a : u y=y := not_mem_support.mp (fun h => ne (su h))
  have b : v y=y := not_mem_support.mp (fun h => ne (sv h))
  exact (bracket_moved y).mp hy (by rw [a,b,a])

lemma triple_in (big : 2000 ≤ Fintype.card E) (dense : Dense P)
    (large : Fintype.card E/10 ≤ U.card) :
    ∃ g, Sampling.Cost P 8 g ∧ g.IsThreeCycle ∧ g.support ⊆ U := by
  apply triple_of_long
  intro D du base
  have less := base_long big dense base
  have ls := card_sdiff_add_card_eq_card du
  omega

lemma linked_pair (big : 2000 ≤ Fintype.card E) (dense : Dense P)
    (large : Fintype.card E/10 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ Linked (Subgroup.closure P) x y := by
  obtain ⟨g,w,t,s⟩ := triple_in big dense large
  obtain ⟨x,y,z,h,a,b,e,eq⟩ := triple_form t
  rw [e] at s
  have mem := (short_iff g).mpr (show ∃ n, Sampling.Cost P n g from ⟨8,w⟩)
  rw [eq] at mem
  have tr : Trip (Subgroup.closure P) x z y := mem
  exact ⟨x,s (by simp),y,s (by simp),h,.inr ⟨z,a,b,tr.flip⟩⟩

end
end DFA.DiameterProof

/-! An invariant partition with many parts would have a large set
meeting each part at most once. A partition with only small parts has
a union of parts of intermediate size. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv
variable {E : Type} [Fintype E] [DecidableEq E] {G P : Set (Perm E)}

def blockOf (G : Subgroup (Perm E)) (x : E) := univ.filter fun y => Linked G x y

lemma block_mem {G : Subgroup (Perm E)} {x y : E} :
    y ∈ blockOf G x ↔ Linked G x y := by simp [blockOf]

def Solid (G : Subgroup (Perm E)) (A : Finset E) :=
  ∀ x ∈ A, ∀ y, Linked G x y → y ∈ A

lemma solid_block (G : Subgroup (Perm E)) (x : E) : Solid G (blockOf G x) :=
  fun _ hx _ e => block_mem.mpr ((block_mem.mp hx).trans e)

lemma middle_block {G : Subgroup (Perm E)}
    (bad : ∀ x, 10*(blockOf G x).card < 9*Fintype.card E) :
    ∃ A : Finset E, Solid G A ∧ Fintype.card E/10 ≤ A.card ∧
      Fintype.card E/10 ≤ Fintype.card E-A.card := by
  let F := univ.filter fun A : Finset E => Solid G A ∧ 10*A.card ≤ 9*Fintype.card E
  have empty : (∅ : Finset E) ∈ F := by simp [F,Solid]
  obtain ⟨A,h,top⟩ := exists_max_image F card ⟨_,empty⟩
  obtain ⟨s,hi⟩ := (mem_filter.mp h).2
  refine ⟨A,s,?_,by omega⟩
  by_contra! small
  obtain ⟨x,hx⟩ := exists_mem_not_mem_of_card_lt_card
    (show A.card < (univ : Finset E).card by rw [card_univ]; omega)
  have lim := top (blockOf G x) (mem_filter.mpr ⟨mem_univ _,
    solid_block G x,(bad x).le⟩)
  have more : Solid G (A ∪ blockOf G x) := by
    intro y hy z e
    rcases mem_union.mp hy with h|h
    · exact mem_union_left _ (s y h z e)
    exact mem_union_right _ (solid_block G x y h z e)
  have bound := card_union_le A (blockOf G x)
  have le := top (A ∪ blockOf G x) (mem_filter.mpr ⟨mem_univ _,more,by omega⟩)
  have eq := eq_of_subset_of_card_le subset_union_left le
  exact hx.2 (eq.symm ▸ (mem_union_right A (block_mem.mpr (.inl rfl))))

lemma representatives (big : 2000 ≤ Fintype.card E) (dense : Dense P) :
    ∃ R : Finset E, R.card < Fintype.card E/10 ∧
      ∀ x, ∃ y ∈ R, Linked (Subgroup.closure P) x y := by
  let G := Subgroup.closure P
  let free := fun R : Finset E => ∀ x ∈ R, ∀ y ∈ R, Linked G x y → x=y
  let F := univ.filter free
  have empty : (∅ : Finset E) ∈ F := by simp [F,free]
  obtain ⟨R,h,top⟩ := exists_max_image F card ⟨_,empty⟩
  have good := (mem_filter.mp h).2
  refine ⟨R,?_,?_⟩
  · by_contra! large
    obtain ⟨x,hx,y,hy,ne,e⟩ := linked_pair big dense large
    exact ne (good x hx y hy e)
  intro x
  by_contra! bad
  have fresh : x∉R := fun a => bad x a (.inl rfl)
  have ext : free (insert x R) := by
    intro y hy z hz l
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · rfl
    · exact (bad _ b l).elim
    · exact (bad _ a l.symm).elim
    · exact good _ a _ b l
  have b := top _ (mem_filter.mpr ⟨mem_univ _,ext⟩)
  rw [card_insert_of_not_mem fresh] at b
  omega

end
end DFA.DiameterProof

/-! Size of a family when the image of one subset has a short description. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset

lemma fiber_count {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} (f : X → Y)
    (bound : ∀ y : Y, ∀ _ : {x // f x = y}, Fintype.card {x // f x=y} ≤ d) :
    Fintype.card X ≤ Fintype.card Y*d := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  apply le_trans (b:=∑ _ : Y, d)
  · apply sum_le_sum
    intro y _
    by_cases h : Nonempty {x // f x=y}
    · exact bound y (Classical.choice h)
    haveI : IsEmpty {x // f x=y} := not_nonempty_iff.mp h
    exact (Fintype.card_eq_zero (α:={x // f x=y})).le.trans (Nat.zero_le _)
  simp

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
  {P : Set (Perm E)}

lemma subset_count (A : Finset E) (f : P → I)
    (same : ∀ p q : P, f p = f q → ∀ x, x ∈ A ↔ (q.val⁻¹*p.val) x ∈ A) :
    Fintype.card P ≤ Fintype.card I * (A.card.factorial*(Fintype.card E-A.card).factorial) := by
  apply fiber_count f
  intro i q
  let X := {x // f x=i}
  let a (p : X) := q.val.val⁻¹*p.val.val
  have ok (p : X) : ∀ x, x ∈ A ↔ a p x ∈ A := same _ _ (p.property.trans q.property.symm)
  have out (p : X) : ∀ x, x ∈ Aᶜ ↔ a p x ∈ Aᶜ := fun x => by
    rw [mem_compl,mem_compl]; exact not_congr (ok p x)
  let v (p : X) : Perm (↥A) × Perm (↥(Aᶜ)) := ((a p).subtypePerm (ok p),
    (a p).subtypePerm (out p))
  have inj : Function.Injective v := by
    intro p t e
    apply Subtype.ext
    apply Subtype.ext
    apply mul_left_cancel (a:=q.val.val⁻¹)
    apply Perm.ext
    intro x
    by_cases h : x∈A
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst e) ⟨x,h⟩)
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.snd e) ⟨x,mem_compl.mpr h⟩)
  have h := Fintype.card_le_of_injective v inj
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_coe,
    Fintype.card_coe,card_compl] at h
  exact h

end
end DFA.DiameterProof

/-! A dense family of permutations has a component containing
at least nine tenths of the points. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)}

lemma invariant_count (big : 2000 ≤ Fintype.card E) (dense : Dense P)
    {A : Finset E} (solid : Solid (Subgroup.closure P) A) :
    Fintype.card P ≤ 2^(Fintype.card E/10) *
      (A.card.factorial*(Fintype.card E-A.card).factorial) := by
  obtain ⟨R,sm,meet⟩ := representatives big dense
  let f (p : P) : Set (↥R) := {y | p.val⁻¹ y ∈ A}
  have eq (p q : P) (e : f p=f q) (x : E) : x∈A ↔ (q.val⁻¹*p.val) x∈A := by
    obtain ⟨y,hy,r⟩ := meet (p.val x)
    have same (g : P) : g.val⁻¹ (p.val x) ∈ A ↔ g.val⁻¹ y ∈ A := by
      have link := r.transport ((Subgroup.closure P).inv_mem (Subgroup.subset_closure g.property))
      exact ⟨fun h => solid _ h _ link,fun h => solid _ h _ link.symm⟩
    have atp := same p
    rw [Perm.inv_apply_self] at atp
    exact atp.trans ((Set.ext_iff.mp e (⟨y,hy⟩ : ↥R)).trans (same q).symm)
  apply (subset_count A f eq).trans
  rw [Fintype.card_set,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) sm.le)

theorem giant (big : 2000 ≤ Fintype.card E) (dense : Dense P) :
    ∃ D : Finset E, 9*Fintype.card E ≤ 10*D.card ∧
      ∀ x ∈ D, ∀ y ∈ D, Linked (Subgroup.closure P) x y := by
  by_cases ok : ∃ x, 9*Fintype.card E ≤ 10*(blockOf (Subgroup.closure P) x).card
  · obtain ⟨x,h⟩ := ok
    exact ⟨_,h,fun _ a _ b => (block_mem.mp a).symm.trans (block_mem.mp b)⟩
  push_neg at ok
  obtain ⟨A,s,lo,hi⟩ := middle_block ok
  have h := large_subset_index big lo hi (card_le_univ A)
  let m := Fintype.card E
  have e := Nat.mul_lt_mul_of_pos_right h
    (Nat.mul_pos (Nat.factorial_pos A.card) (Nat.factorial_pos (m-A.card)))
  rw [mul_assoc (10^m),mul_assoc (9^m),← mul_assoc (m.choose A.card),
    Nat.choose_mul_factorial_mul_factorial (card_le_univ _)] at e
  exfalso
  exact (not_le_of_gt e) (dense.trans (Nat.mul_le_mul_left _ (invariant_count big dense s)))

end
end DFA.DiameterProof
