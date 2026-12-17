import DFA.ComponentOrbits
import DFA.LargeFactors

/-!
# The abelian case and a second verification of the degree induction
-/

/-! If there is a nontrivial solvable normal subgroup, take a minimal
normal subgroup inside it. Its action bounds the order of the primitive group. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup Socle
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {N : Subgroup U}

lemma solvable_atom (h : Atom ⊤ N) [IsSolvable N] :
    N ≤ centralizer (N : Set U) := by
  haveI : N.Normal := h.normal
  haveI : Nontrivial N := (nontrivial_iff_ne_bot _).mpr h.ne
  rw [←commutator_eq_bot_iff_le_centralizer]
  by_contra ne
  have eq := h.least _ (commutator_le_left _ _) le_normalizer_of_normal ne
  have i : (commutator N).map N.subtype = (⊤ : Subgroup N).map N.subtype := by
    rw [map_subtype_commutator,eq,←MonoidHom.range_eq_map,range_subtype]
  exact (IsSolvable.commutator_lt_top_of_nontrivial N).ne (map_injective N.subtype_injective i)

lemma short_generators {G : Type} [Group G] [Finite G] (size : Nat.card G ≤ n) :
    ∃ s : Finset G, s.card≤Nat.log 2 n ∧ Subgroup.closure (s : Set G)=⊤ := by
  have go (j : ℕ) :
      (∃ s : Finset G, s.card<j ∧ Subgroup.closure (s : Set G)=⊤) ∨
      ∃ s : Finset G, s.card≤j ∧ 2^j≤Nat.card (Subgroup.closure (s : Set G)) := by
    induction j with
    | zero => exact .inr ⟨∅,le_rfl,by rw [pow_zero]; exact Nat.card_pos⟩
    | succ j ih =>
      rcases ih with ⟨s,c,h⟩|⟨s,c,h⟩
      · exact .inl ⟨s,by omega,h⟩
      by_cases full : Subgroup.closure (s : Set G)=⊤
      · exact .inl ⟨s,by omega,full⟩
      rw [Subgroup.eq_top_iff'] at full
      push_neg at full
      obtain ⟨g,hg⟩ := full
      refine .inr ⟨insert g s,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ c),?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ h).trans (twice (closure_mono (by
        intro z hz; exact Finset.mem_insert_of_mem hz))
        (fun le => hg (le (subset_closure (Finset.mem_insert_self _ _)))))
  rcases go (Nat.log 2 n+1) with ⟨s,c,h⟩|⟨s,_,h⟩
  · exact ⟨s,by omega,h⟩
  have upper := Nat.card_le_card_of_injective _
    (Subgroup.closure (s : Set G)).subtype_injective
  exact (not_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
    (h.trans (upper.trans size))).elim

theorem abelian_bound (nontriv : N≠⊥) (norm : N.Normal) (tr : transitive N) (x : Fin n)
    (ab : N ≤ centralizer (N : Set U)) : Fintype.card U < n^(1+Nat.log 2 n) := by
  have size := centralizer_bound tr x ab
  obtain ⟨s,small,full⟩ := short_generators size
  let act : U → MulAut N := fun g => N.normalizerMonoidHom
    ⟨g,(normalizer_eq_top_iff.mpr norm).ge (mem_top _)⟩
  let code := fun g : U => (g.val x,fun b : s => act g b)
  have inj : Injective code := by
    intro g h same
    have agree : g.val x=h.val x := congrArg Prod.fst same
    have action : ∀ b : N, act g b=act h b := by
      intro b
      have hb : b ∈ Subgroup.closure (s : Set N) := full.ge (mem_top _)
      induction hb using Subgroup.closure_induction with
      | mem y hy => exact congrFun (congrArg Prod.snd same) ⟨y,hy⟩
      | one => rw [map_one,map_one]
      | inv a _ ih => rw [map_inv,map_inv,ih]
      | mul a b _ _ ia ib => rw [map_mul,map_mul,ia,ib]
    apply Subtype.ext
    apply Perm.ext
    intro y
    obtain ⟨z,hz,rfl⟩ := tr x y
    have eq : g*z*g⁻¹=h*z*h⁻¹ := congrArg Subtype.val (action ⟨z,hz⟩)
    have e : (g*z*g⁻¹).val (g.val x) = (h*z*h⁻¹).val (h.val x) := by rw [eq,agree]
    change (g*z*g⁻¹*g).val x=(h*z*h⁻¹*h).val x at e
    rw [inv_mul_cancel_right,inv_mul_cancel_right] at e
    exact e
  have pos : 0<n := by have := x.isLt; omega
  have qty : Fintype.card N ≤ n := by rwa [← Nat.card_eq_fintype_card]
  have miss : ¬ Surjective code := by
    intro surj
    obtain ⟨g,hg⟩ := surj (x,fun _ => 1)
    have bot : Subgroup.closure (s : Set N) ≤ ⊥ := by
      apply (Subgroup.closure_le _).mpr
      intro z hz
      have t : act g z = 1 := congrFun (congrArg Prod.snd hg) ⟨z,hz⟩
      exact Subgroup.mem_bot.mpr ((act g).injective (t.trans (map_one _).symm))
    apply nontriv
    apply bot_unique
    intro z hz
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp
      (bot (full.ge (mem_top (⟨z,hz⟩ : N))))))
  apply (Fintype.card_lt_of_injective_not_surjective code inj miss).trans_le
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply (Nat.mul_le_mul_left n (Nat.pow_le_pow_left qty s.card)).trans
  rw [←pow_succ']
  rw [Nat.add_comm 1]
  exact Nat.pow_le_pow_right pos (Nat.succ_le_succ small)

theorem affine_strict_or_reduced (prim : MulAction.IsPreprimitive U (Fin n)) (x : Fin n) :
    Fintype.card U < n^(1+Nat.log 2 n) ∨ Reduced U := by
  by_cases red : Reduced U
  · exact .inr red
  unfold Reduced at red
  push_neg at red
  obtain ⟨M,norm,sol,ne⟩ := red
  obtain ⟨B,le,h⟩ := has_atom le_top (normalizer_eq_top_iff.mpr norm).ge ne
  haveI : IsSolvable M := sol
  haveI : IsSolvable B := solvable_of_solvable_injective (Subgroup.inclusion_injective le)
  exact .inl (abelian_bound h.ne h.normal (normal_transitive prim h.normal h.ne) x (solvable_atom h))

theorem affine_or_reduced (prim : MulAction.IsPreprimitive U (Fin n)) (x : Fin n) :
    Fintype.card U ≤ Descent.smallOrder n ∨ Reduced U := by
  rcases affine_strict_or_reduced prim x with h|r
  · left
    rw [Nat.add_comm 1] at h
    exact h.le.trans (Nat.pow_le_pow_right (by have := x.isLt; omega) (le_max_right _ _))
  exact .inr r

end
end DFA.Verification

/-! A replacement for the primitive order theorem. Only the orders and
minimum permutation degrees of individual simple groups enter this argument. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Socle Descent MulAction
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}

/-- A constant rescaling of the logarithmic degree budget. The
subgroup-index tables use c = 1. A weaker bound obtained by counting
fixed points will use c = 16. -/
def degreeBits (c n : ℕ) := max 64 (c * Nat.log 2 n)
def capacity (c n : ℕ) := 2^((degreeBits c n+1)^2)

def DegreeBound (c : ℕ) : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T], Sampling.Nonabelian T →
    ∀ B : Subgroup T, B ≠ ⊤ →
      Fintype.card T ≤ capacity c B.index ∨
      ∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))

abbrev SimpleDegree := DegreeBound 1
abbrev maxSize := capacity 1

lemma capacity_mono {a b k : ℕ} (ha : a≤b) (hk : k≤n) :
    capacity a k ≤ capacity b n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left
    (Nat.succ_le_succ (max_le_max_left 64 (Nat.mul_le_mul ha (Nat.log_mono_right hk)))) 2)

lemma DegreeBound.weaken {a b : ℕ} (data : DegreeBound a) (h : a≤b) : DegreeBound b := by
  intro T _ _ _ g K proper
  exact (data T g K proper).imp_left fun e => e.trans (capacity_mono h le_rfl)

lemma degree_le_capacity {c : ℕ} (pos : 1≤c) (n : ℕ) : n ≤ capacity c n := by
  apply (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
  apply Nat.pow_le_pow_right (by decide)
  have h : Nat.log 2 n ≤ degreeBits c n :=
    (Nat.le_mul_of_pos_left _ pos).trans (le_max_right _ _)
  exact (Nat.succ_le_succ h).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

def Moderate (c : ℕ) (U : Subgroup (Perm (Fin n))) : Prop :=
  Reduced U ∧ Fintype.card (Pieces U) ≤ 2*Nat.log 2 n ∧
  ∀ a : Pieces U, Fintype.card a.val ≤ capacity c n

variable {c : ℕ}

theorem primitive_alternative (data : DegreeBound c) (pos : 1≤c) (lo : 2≤n)
    (prim : Primitive U.subtype) :
    Fintype.card U≤smallOrder n ∨ (64<n ∧ Moderate c U) ∨
    (64<n ∧ alternatingGroup (Fin n)≤U) ∨ Reduces U n := by
  by_cases large : 64<n
  · let x : Fin n := ⟨0,by omega⟩
    have standard := Reference.standard_primitive prim
    rcases affine_or_reduced standard x with small|red
    · exact .inl small
    have tr := full_socle standard x ⟨⟨1,by omega⟩,fun eq => by
      have : (0:ℕ)=1 := congrArg Fin.val eq
      contradiction⟩
    by_cases all : ∀ a : Pieces U, Fintype.card a.val ≤ capacity c n
    · exact .inr (.inl ⟨large,red,component_count red tr x,all⟩)
    push_neg at all
    obtain ⟨a,huge⟩ := all
    haveI : IsSimpleGroup a.val := a.property.simple
    have proper : stabilizer a.val x ≠ ⊤ := by
      obtain ⟨g,hg,ne⟩ := moves_point tr a x
      intro eq
      exact ne (mem_stabilizer_iff.mp (show (⟨g,hg⟩ : a.val) ∈ stabilizer a.val x
        from eq.ge (Subgroup.mem_top _)))
    rcases data a.val (a.property.nonabelian red) _ proper with bound|⟨m,base,⟨e⟩⟩
    · have idx : (stabilizer a.val x).index≤n := by
        rw [index_stabilizer]; exact volume_bound a.val x
      exact (not_le.mpr huge (bound.trans (capacity_mono le_rfl idx))).elim
    have big : n < Nat.card a.val := by
      rw [Nat.card_eq_fintype_card]
      exact (degree_le_capacity pos _).trans_lt huge
    exact .inr (.inr ((large_alternating standard tr red x big base e).imp
      (fun h => ⟨large,h⟩) id))
  have b := (Fintype.card_le_of_injective U.subtype U.subtype_injective).trans (perm_size n)
  exact .inl (b.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end
end DFA.Verification

/-! Clearing the components uses the same comparison schedule. The
degree has room for the time spent on their permutation action. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Socle Descent Assembly
variable {P : Type} [Group P] {H : ℕ → Subgroup P}
    {n d r t c : ℕ} {U : Subgroup (Perm (Fin n))}

lemma budget (smallC : c≤16) (big : 64<n) (small : d≤2*Nat.log 2 n) :
    d<n ∧ longTime 15 d + (2*degreeBits c n+(2*degreeBits c n+3)) ≤ longTime 15 n := by
  have lo : 6 ≤ Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : n≠0)).mp (by norm_num; omega)
  have power (l : ℕ) (p : 3≤l) : 4*l+2≤2^(l+1) := by
    induction l,p using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have e : d≤2^(Nat.log 2 n/2+1) :=
    small.trans ((show 2*Nat.log 2 n ≤ 4*(Nat.log 2 n/2)+2 by omega).trans
      (power _ (by omega)))
  have bound := log_cap e
  constructor
  · by_contra! le
    have := Nat.log_mono_right (b:=2) le
    omega
  unfold longTime timeFor degreeBits
  have : c*Nat.log 2 n ≤ 16*Nat.log 2 n := Nat.mul_le_mul_right _ smallC
  omega

theorem moderate_steps (out : OuterBound) (C : StrongCalendar r H)
    (big : 64≤r) (large : 64<n) (smallC : c≤16) (room : c*Nat.log 2 n≤r)
    (ih : ∀ d<n, LongClears H 15 d) (m : Moderate c U) (f : H t →* U) (chain : Below ⊤ f.range) :
    Gone H t (longTime 15 n) f := by
  obtain ⟨red,count,orders⟩ := m
  have fit : degreeBits c n≤r := max_le big room
  obtain ⟨less,price⟩ := budget smallC large count
  have hit := ih _ less t ((arrange U).comp f)
  apply C.extend _ price
  apply C.land_join hit
  intro z hz
  apply jointly_faithful red
  intro a
  haveI : IsSimpleGroup a.val := a.property.simple
  exact auto_steps out C.toCalendar (le_max_left 64 _) fit
    (a.property.nonabelian red) (orders a) (onPiece a) (covers_inners a) (C.land hit)
    (C.land_subnormal chain hit) z hz

theorem actions (data : DegreeBound c) (pos : 1≤c) (smallC : c≤16) (out : OuterBound) (C : StrongCalendar r H)
    (big : 64≤r) (up : n≤2^r) (room : c*Nat.log 2 n≤r) : LongClears H 15 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases tiny : n≤1
    · exact fun t f => C.extend (small_degree tiny t f) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have lo : 2≤n := by omega
    have prior (m) (le : m<n) :=
      ih m le (le.le.trans up) ((Nat.mul_le_mul_left c (Nat.log_mono_right le.le)).trans room)
    intro t f
    let V := f.range
    have split : Reduces V n → Gone H t (longTime 15 n) f :=
      fun h => from_range f (reduce_multiple C.toCalendar prior h _ f.rangeRestrict)
    by_cases prim : Primitive V.subtype
    · have chain : Below ⊤ f.rangeRestrict.range := by
        rw [MonoidHom.range_eq_top_of_surjective _ f.rangeRestrict_surjective]
        exact .same
      rcases primitive_alternative data pos lo prim with small|⟨large,m⟩|⟨large,nat⟩|red
      · exact from_range f (small_strong out C big lo up prior small f.rangeRestrict chain)
      · exact from_range f (moderate_steps out C big large smallC room prior m f.rangeRestrict chain)
      · exact C.extend (natural_steps C.toCalendar (by omega) up f nat)
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact split red
    apply split
    by_cases tr : Transitive V.subtype
    · exact imprimitive V.subtype_injective tr (by by_contra no; exact prim ⟨tr,no⟩)
    exact intransitive lo V.subtype_injective tr

theorem vanish (data : SimpleDegree) (out : OuterBound) (big : 64≤r)
    {B : ℕ → Subgroup (Sym (2^r))} (C : StrongCalendar r B) (t : ℕ) :
    B (t+256*r)=⊥ := by
  have done := actions data le_rfl (by decide) out C big le_rfl
    (by rw [one_mul,Nat.log_pow (by decide : 1<2)]) t (B t).subtype
  rw [longTime,timeFor,Nat.log_pow (by decide : 1<2)] at done
  rw [show (15+1)*(16*r)=256*r by ring] at done
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr (done ⟨x,C.dec (Nat.le_add_right _ _) hx⟩ hx)

end
end DFA.Verification
