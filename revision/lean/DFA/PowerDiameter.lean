import DFA.Products
import DFA.CoordinateBound
import DFA.OrbitMixing
import DFA.ListAccounting
import DFA.Sampling
import DFA.DiameterRecursion

/-!
# Subdirect powers of finite groups
-/

/-! Keep the class diameter separate from the ordinary diameter.
In the alternating case the latter must enter the answer only once. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Sampling
variable {I G T : Type} [Group G] [Group T] {S : Set G}
  {π : I → G →* T} {b d : ℕ}

def singlePrice (r b d : ℕ) := b*(2*d + 4*(r+1)^2*(4*d+1))

lemma one_target (h : Marking (Q:=fun _ : I => T) S π d)
    (cls : ClassDiameter T b) (i : I) (t : T) (s : Finset I)
    (hi : i ∉ s) (r : ℕ) (hr : s.card ≤ r) :
    ∃ z ∈ quietAt (Q:=fun _ => T) π s, Sampling.Cost S (singlePrice r b d) z ∧ π i z = t := by
  obtain ⟨m,x,small,cx,hx⟩ := h.isolate i (Nat.clog 2 r) s hi
    (hr.trans (Nat.le_pow_clog (by decide) _))
  have mc : m ≤ 4*(r+1)^2*(4*d+1) :=
    (Nat.le_add_right _ _).trans (small.trans (Nat.mul_le_mul_right _ (power_bound r)))
  apply lift_cost (d:=2*d + 4*(r+1)^2*(4*d+1)) (cls (π i x) hx.1 t) (π i)
  rintro _ ⟨y,rfl⟩
  obtain ⟨g,cg,pg⟩ := lift_one (π i) (h.diam i y)
  refine ⟨g*x*g⁻¹,?_,cg.conjugate (cx.weaken mc),by rw [map_mul,map_inv,map_mul,pg]⟩
  intro j hj
  rw [map_mul,map_inv,map_mul,hx.2 _ hj,mul_one,mul_inv_cancel]

theorem many_targets (h : Marking (Q:=fun _ : I => T) S π d)
    (cls : ClassDiameter T b) (t : I → T) (s : Finset I) (r : ℕ) (hr : s.card ≤ r) :
    ∃ z, Sampling.Cost S (s.card*singlePrice r b d) z ∧ ∀ i ∈ s, π i z = t i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Sampling.Cost.one _ _,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at hr
    obtain ⟨v,cv,hv⟩ := ih (by omega)
    obtain ⟨z,hz,cz,pz⟩ := one_target h cls i ((π i v)⁻¹ * t i) s hi r (by omega)
    refine ⟨v*z,(cv.mul cz).weaken ?_,?_⟩
    · rw [card_insert_of_not_mem hi,Nat.succ_mul]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [map_mul,pz,mul_inv_cancel_left]
      · rw [map_mul,hv j hj,hz j hj,mul_one]

end
end DFA.DiameterProof

/-! Retain a minimal subfamily with the same joint kernel. Each
remaining map is then nontrivial and can be separated from all others. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Finset Sampling Descent
variable {G T I : Type} [Group G] [Group T] [Fintype I] {S : Set G}
  {p : I → G →* T} {s : Finset I}

def detects (p : I → G →* T) (s : Finset I) :=
  ∀ x, (∀ i ∈ s, p i x=1) → ∀ i, p i x=1

def essential (p : I → G →* T) (s : Finset I) :=
  ∀ i ∈ s, ∃ x, p i x ≠ 1 ∧ ∀ j ∈ s, i ≠ j → p j x=1

theorem minimal_maps (p : I → G →* T) :
    ∃ s, detects p s ∧ essential p s := by
  let F := univ.filter (detects p)
  have full : (univ : Finset I) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun _ h i => h i (mem_univ _)⟩
  obtain ⟨s,h,small⟩ := exists_min_image F card ⟨univ,full⟩
  have use := (mem_filter.mp h).2
  refine ⟨s,use,?_⟩
  intro i hi
  have bad : ¬ detects p (s.erase i) := by
    intro d
    exact (not_le_of_gt (card_erase_lt_of_mem hi)) (small _ (mem_filter.mpr ⟨mem_univ _,d⟩))
  unfold detects at bad
  push_neg at bad
  obtain ⟨x,zero,k,ne⟩ := bad
  refine ⟨x,?_,fun j hj a => zero j (mem_erase.mpr ⟨a.symm,hj⟩)⟩
  intro e
  apply ne
  apply use x _ k
  intro j hj
  by_cases eq : j=i
  · exact eq.symm ▸ e
  exact zero j (mem_erase.mpr ⟨eq,hj⟩)

omit [Fintype I] in
lemma essential.marking [IsSimpleGroup T] {d : ℕ} (h : essential p s)
    (a : ∀ i, Below ⊤ (p i).range) (gen : Subgroup.closure S=⊤)
    (nonab : Nonabelian T) (cls : ClassDiameter T d)
    (diam : ∀ A : Set T, Subgroup.closure A = ⊤ → Diameter A d) :
    Marking (Q:=fun _ : ↥s => T) S (fun i : ↥s => p i.val) d := by
  refine ⟨?_,fun _ => cls,fun _ => nonab,?_⟩
  · intro i
    have onto : Surjective (p i.val) := by
      obtain ⟨x,hx,_⟩ := h _ i.property
      exact (a i.val).dichotomy.resolve_left (fun e => hx (e x))
    apply diam
    rw [←MonoidHom.map_closure,gen,Subgroup.map_top_of_surjective _ onto]
  intro i j ne
  obtain ⟨x,hx,q⟩ := h _ i.property
  exact ⟨x,gen.ge (Subgroup.mem_top _),q _ j.property (fun v => ne (Subtype.ext v)),hx⟩

end
end DFA.DiameterProof

/-! A polynomial bound for subdirect powers of a nonabelian simple
group, linear in the ordinary diameter with the class diameter fixed. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Finset Sampling Descent
variable {T : Type} [Group T] {b d r : ℕ}

lemma single_price_bound (pos : 1 ≤ b) (le : b ≤ d) (r : ℕ) :
    2*(r*singlePrice r b d)+1 ≤ 64*(r+1)^3*b*d := by
  have db := pos.trans le
  have v : 1 ≤ (r+1)^2 := Nat.pow_pos (by omega)
  have e : 2*d+4*(r+1)^2*(4*d+1) ≤ 22*(r+1)^2*d := by
    have u := Nat.le_mul_of_pos_left d v
    have l := Nat.le_mul_of_pos_right ((r+1)^2) db
    linarith
  have m : r*singlePrice r b d ≤ 22*(r+1)^3*b*d := by
    apply (Nat.mul_le_mul (Nat.le_succ r) (Nat.mul_le_mul_left b e)).trans_eq
    rw [Nat.succ_eq_add_one]; ring
  have c : 1 ≤ (r+1)^3*b*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) pos) db
  linarith

theorem nonabelian_power [IsSimpleGroup T] (nonab : Nonabelian T)
    (cls : ClassDiameter T b) (pos : 1 ≤ b) (le : b ≤ d)
    (diam : ∀ A : Set T, Subgroup.closure A = ⊤ → Diameter A d) (r : ℕ) :
    CoordinateBound T r (64*(r+1)^3*b*d) := by
  intro G _ _ S gen I _ maxI p sub
  obtain ⟨s,det,h⟩ := minimal_maps p
  have m := h.marking sub gen nonab
    (d:=d) (fun x hx => (cls x hx).weaken le) diam
  have cap : (univ : Finset (↥s)).card ≤ r := by
    rw [card_univ,Fintype.card_coe]
    exact (card_le_univ s).trans maxI
  refine ⟨_,single_price_bound pos le r,?_⟩
  intro x
  obtain ⟨z,c,eq⟩ := many_targets m cls (fun i => p i.val x) univ r cap
  refine ⟨z,c.weaken (Nat.mul_le_mul_right _ cap),ker_coords.mpr (det _ ?_)⟩
  intro i hi
  have v : p i z=p i x := eq ⟨i,hi⟩ (mem_univ _)
  rw [map_mul,map_inv,v,inv_mul_cancel]

end
end DFA.DiameterProof

/-! A polynomial bound for an abelian subgroup of a direct power.
At most the binary logarithm of the order many generators are needed,
and their exponents are bounded by the order of the target. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Sampling Descent

lemma cyclic_word {G : Type} [Group G] [Fintype G] {x y : G} {S : Set G} {n : ℕ}
    (hx : x∈S) (p : x^n=1) (pos : 0<n) (h : y∈Subgroup.closure ({x} : Set G)) :
    Sampling.Cost S n y := by
  rw [← Subgroup.zpowers_eq_closure] at h
  obtain ⟨t,k,rfl⟩ := mem_image.mp
    ((isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf.mp h)
  apply ((Sampling.Cost.letter hx).pow t).weaken
  rw [one_mul]
  exact (mem_range.mp k).le.trans (Nat.le_of_dvd pos (orderOf_dvd_iff_pow_eq_one.mpr p))

lemma comm_word {G : Type} [CommGroup G] [Fintype G] {S : Set G} {n : ℕ}
    (p : ∀ x : G, x^n=1) (pos : 0<n) (B : Finset G) (sub : (B : Set G) ⊆ S)
    {y : G} (hy : y∈Subgroup.closure (B : Set G)) :
    Sampling.Cost S (B.card*n) y := by
  induction B using Finset.induction_on generalizing y with
  | empty =>
    rw [coe_empty,Subgroup.closure_empty,Subgroup.mem_bot] at hy
    rw [hy]; exact .one _ _
  | @insert x B hx ih =>
    rw [coe_insert,Set.insert_eq,Subgroup.closure_union,Subgroup.mem_sup] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    rw [card_insert_of_not_mem hx,Nat.succ_mul,add_comm]
    exact (cyclic_word (sub (mem_insert_self _ _)) (p x) pos ha).mul
      (ih (fun _ h => sub (mem_insert_of_mem h)) hb)

theorem comm_power (T : Type) [CommGroup T] [Fintype T] (r : ℕ) :
    CoordinateBound T r (2*(Fintype.card T*r*Fintype.card T)+1) := by
  intro G _ _ S gen I _ size p _
  let n := Fintype.card T
  have ub : Fintype.card (I → T) ≤ 2^(n*r) := by
    rw [Fintype.card_fun,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _).trans
      (Nat.pow_le_pow_right (by positivity) size)
  let f := coords p
  obtain ⟨B,sub,le,full⟩ := subalphabet (f '' S) ub
  have e (u : I → T) : u^n=1 := by
    funext i
    rw [Pi.pow_apply]; exact pow_card_eq_one
  refine ⟨n*r*n,le_rfl,?_⟩
  intro x
  have mem : f x ∈ Subgroup.closure (B : Set (I → T)) := by
    rw [full,←MonoidHom.map_closure,gen]
    exact ⟨x,Subgroup.mem_top _,rfl⟩
  obtain ⟨v,c,q⟩ := lift_one (S:=S) f (comm_word e Fintype.card_pos B sub mem)
  refine ⟨v,c.weaken (Nat.mul_le_mul_right n le),MonoidHom.mem_ker.mpr ?_⟩
  change f (v⁻¹*x)=1
  rw [map_mul,map_inv,q,inv_mul_cancel]

end
end DFA.DiameterProof

/-! The price for any subdirect power of a bounded group is exponential
in log(order) times the binary length of the number of coordinates. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Sampling Descent
variable {n r : ℕ}

lemma power_order (p : 2 ≤ n) (r : ℕ) :
    64*(r+1)^3*n*n ≤ 2^(16*bits r*Nat.log 2 n) := by
  have q := (Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : n≠0)).mp
    (show 2^1 ≤ n from p)
  have a := bits_pos r
  have s := Nat.le_mul_of_pos_right (bits r) q
  have t := Nat.le_mul_of_pos_left (Nat.log 2 n) a
  calc
    _ ≤ 2^6*(2^bits r)^3*2^bits n*2^bits n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (Nat.pow_le_pow_left (bits_up r) _)) (bits_up n).le) (bits_up n).le
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold bits at *
      linarith

lemma comm_price (p : 1 ≤ n) (r : ℕ) :
    2*(n*r*n)+1 ≤ 64*(r+1)^3*n*n := by
  have v : r+1 ≤ (r+1)^3 := Nat.le_self_pow (by decide) _
  have h := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n v)
  have a := Nat.mul_pos p p
  linarith [Nat.zero_le (r*n*n)]

lemma simple_power (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (r : ℕ) :
    CoordinateBound T r (2^(16*bits r*Nat.log 2 (Nat.card T))) := by
  letI := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  apply CoordinateBound.weaken _ (power_order Fintype.one_lt_card r)
  by_cases h : Nonabelian T
  · exact nonabelian_power h simple_diameter Fintype.card_pos le_rfl
      (fun _ gen => finite_diameter gen) r
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := commutative h }
  exact (comm_power T r).weaken (comm_price Fintype.card_pos r)

theorem small_power (T : Type) [Group T] [Finite T] (r : ℕ) :
    CoordinateBound T r (2^(16*bits r*Nat.log 2 (Nat.card T))) := by
  induction h : Nat.card T using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases subsingleton_or_nontrivial T with a|a
    · intro G _ _ S gen I _ size p _
      apply ((Covers.top S).weaken (Nat.two_pow_pos _)).enlarge
      exact fun _ _ => ker_coords.mpr fun _ => Subsingleton.elim _ _
    by_cases simple : IsSimpleGroup T
    · rw [←h]; exact simple_power T r
    have proper : ∃ H : Subgroup T, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
      by_contra! bad
      apply simple
      exact ⟨fun H normal => or_iff_not_imp_left.mpr (bad H normal)⟩
    obtain ⟨H,norm,b,t⟩ := proper
    have p := H.one_lt_card_iff_ne_bot.mpr b
    have q := Subgroup.one_lt_index_of_ne_top t
    rw [Subgroup.index_eq_card] at q
    have eq := H.card_eq_card_quotient_mul_card_subgroup.symm.trans h
    have left : Nat.card (T ⧸ H) < n := by nlinarith
    have right : Nat.card H < n := by nlinarith
    have small := ih _ right H rfl
    have out := ih _ left (T ⧸ H) rfl
    have sub : Below ⊤ (QuotientGroup.mk' H).range := by
      rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective H)]; exact .same
    have inner : CoordinateBound (QuotientGroup.mk' H).ker r
        (2^(16*bits r*Nat.log 2 (Nat.card H))) := by
      rw [QuotientGroup.ker_mk']; exact small
    apply (CoordinateBound.extension _ sub out inner).weaken
    rw [←pow_add,←mul_add,←eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (log_product (by omega) (by omega)))

end
end DFA.DiameterProof

/-! A subdirect power of a symmetric group pays for one alternating
diameter, regardless of the number of linked coordinates. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Sampling Ranking Descent
variable {m r : ℕ}

lemma worst_pos (lo : 5 ≤ m) : 1 ≤ worst m := by
  obtain ⟨x,hx⟩ := involution (n:=m) (by omega)
  have h := realise m Set.univ Subgroup.closure_univ x
  obtain ⟨w,e,l,_⟩ := h
  by_contra! small
  rw [List.length_eq_zero_iff.mp (show w.length=0 by omega),List.prod_nil] at e
  rw [←e,orderOf_one] at hx
  contradiction

lemma alt_power (lo : 9 ≤ m) (r : ℕ) :
    CoordinateBound (A m) r (64*(r+1)^3*(m*4)*(m*4*worst m)) := by
  have big : 8 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  letI := Alt.alt_simple big
  have a := Alt.alt_class big
  rw [Fintype.card_fin] at a
  apply nonabelian_power (Alt.alt_nonab (by omega : 4 ≤ Fintype.card (Fin m))) a (by omega)
    (Nat.le_mul_of_pos_right _ (worst_pos (by omega)))
  intro S h
  exact (realise m S h).weaken (Nat.le_mul_of_pos_left _ (by omega))

theorem sym_power (lo : 9 ≤ m) (r : ℕ) :
    CoordinateBound (Perm (Fin m)) r
      (2^(16*bits r) * (64*(r+1)^3*(m*4)*(m*4*worst m))) := by
  haveI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have small := small_power ℤˣ r
  rw [Nat.card_eq_fintype_card,Fintype.card_units_int,show Nat.log 2 2=1 by simpa using Nat.log_pow (by decide : 1<2) 1,mul_one] at small
  exact CoordinateBound.extension sign (by
    rw [MonoidHom.range_eq_top.mpr (sign_surjective (Fin m))]; exact .same) small (alt_power lo r)

end
end DFA.DiameterProof
