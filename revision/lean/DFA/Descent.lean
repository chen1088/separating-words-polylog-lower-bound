import DFA.Socle
import DFA.Automorphisms
import DFA.Calendar

/-!
# The degree induction and vanishing after a linear number of stages
-/

/-! The simultaneous action on the components is faithful.
A nontrivial common centralizer would contain a minimal normal
subgroup, hence a nonabelian component centralizing itself. -/
namespace DFA.Socle
noncomputable section
open Classical Function Subgroup Descent
variable {G : Type} [Group G]

def silent (G : Type) [Group G] : Subgroup G :=
  ⨅ a : Pieces G, centralizer (a.val : Set G)

lemma silent_le (a : Pieces G) : silent G≤centralizer (a.val : Set G) :=
  iInf_le _ a

lemma silent_normal (G : Type) [Group G] : (silent G).Normal := by
  constructor
  intro x hx g
  have inc : move g (silent G)≤silent G := by
    apply le_iInf
    intro a
    have key := move_comm g (silent_le (shift g⁻¹ a))
    change move g (silent G)≤centralizer ((shift g (shift g⁻¹ a)).val : Set G) at key
    simpa only [show shift g (shift g⁻¹ a)=a by
      simpa only [inv_inv] using shift_cancel g⁻¹ a] using key
  exact inc (in_move g hx)

theorem silent_trivial [Finite G] (red : Reduced G) : silent G=⊥ := by
  by_contra ne
  obtain ⟨N,le,h⟩ := has_atom le_top (normalizer_eq_top_iff.mpr (silent_normal G)).ge ne
  obtain ⟨A,sub,m⟩ := has_atom (le_refl N) le_normalizer h.ne
  let a : Pieces G := ⟨A,N,h,m⟩
  have ab := sub.trans (le.trans (silent_le a))
  obtain ⟨x,y,no⟩ := a.property.nonabelian red
  exact no (Subtype.ext (mem_centralizer_iff.mp (ab y.property) x x.property))

theorem jointly_faithful [Fintype G] (red : Reduced G) (x : (arrange G).ker)
    (ok : ∀ a : Pieces G, onPiece a x=1) : x=1 := by
  have z : x.val∈silent G := Subgroup.mem_iInf.mpr (fun a => (onPiece_one a x).mp (ok a))
  rw [silent_trivial red] at z
  exact Subtype.ext (mem_bot.mp z)

end
end DFA.Socle

/-! After clearing the permutation of the components, we can
apply the same stretch of time to all of them in parallel. -/
namespace DFA.Descent
noncomputable section
open Classical Function Assembly Socle
variable {G P : Type} [Group G] [Group P] {H : ℕ → Subgroup P}
  {r t s n : ℕ}

theorem simultaneous_steps [Fintype G] (red : Reduced G) (out : OuterBound)
    (C : Calendar r H) (big : 64≤s) (up : s≤r) (cap : Fintype.card G≤2^((s+1)^2))
    (f : H t →* (arrange G).ker) (chain : Below ⊤ f.range) :
    Gone H t (2*s+(2*s+3)) f := by
  intro x hx
  apply jointly_faithful red
  intro a
  haveI : IsSimpleGroup a.val := a.property.simple
  have size := (Fintype.card_le_of_injective _ a.val.subtype_injective).trans cap
  exact auto_steps out C big up (a.property.nonabelian red) size
    (onPiece a) (covers_inners a) f chain x hx

lemma half_degree [Fintype G] (red : Reduced G) (big : 64≤Nat.log 2 n)
    (cap : Fintype.card G≤2^((Nat.log 2 n+1)^2)) :
    Fintype.card (Pieces G)<n ∧ Nat.log 2 (Fintype.card (Pieces G))≤Nat.log 2 n/2 := by
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((piece_count red).trans cap)
  have le := bound.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (poly_cap big))
  refine ⟨?_,log_cap le⟩
  by_contra! h
  have := (Nat.log_mono_right (b:=2) h).trans (log_cap le)
  omega

theorem reduced_group_steps [Fintype G] (red : Reduced G) (out : OuterBound)
    (C : Calendar r H) (big : 64≤Nat.log 2 n) (up : Nat.log 2 n≤r)
    (ih : ∀ d<n, LongClears H 15 d)
    (cap : Fintype.card G≤2^((Nat.log 2 n+1)^2))
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (longTime 15 (Fintype.card (Pieces G))+
      (2*Nat.log 2 n+(2*Nat.log 2 n+3))) f := by
  have less := (half_degree red big cap).1
  have hit := ih _ less t ((arrange G).comp f)
  exact C.land_join hit (simultaneous_steps red out C big up cap (C.land hit)
    (C.land_subnormal chain hit))

end
end DFA.Descent

/-! Small-order groups are cleared using the permutation action
on components of a quotient by a solvable subgroup. This works
for every group of the stated order, with no primitivity condition. -/
namespace DFA.Descent
noncomputable section
open Classical Function Assembly Socle
variable {G P : Type} [Group G] [Group P] {H : ℕ → Subgroup P}
  {r t s n : ℕ}

theorem large_log_steps [Fintype G] (out : OuterBound) (C : StrongCalendar r H)
    (big : 64≤Nat.log 2 n) (up : Nat.log 2 n≤r) (ih : ∀ d<n, LongClears H 15 d)
    (cap : Fintype.card G≤2^((Nat.log 2 n+1)^2))
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (longTime 15 n) f := by
  obtain ⟨Q,gr,fin,p,onto,red,sol⟩ := Socle.quotient G
  have size := (Fintype.card_le_of_surjective p onto).trans cap
  have last := (half_degree red big size).2
  have hit := reduced_group_steps red out C.toCalendar big up ih size (p.comp f)
    (chain.project _ onto)
  have cost : (Nat.log 2 n+1)^2 ≤ (r+1)*(Nat.log 2 n+1) := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ up)
  have bound := ((Fintype.card_le_of_injective _ p.ker.subtype_injective).trans cap).trans
      (Nat.pow_le_pow_right (by decide) cost)
  have rest := C.many _ (Nat.log 2 n+1) p.ker bound (C.land hit)
  apply C.extend (C.land_join hit (b:=Nat.log 2 n+1) rest)
  unfold longTime timeFor
  omega

theorem small_strong [Fintype G] (out : OuterBound) (C : StrongCalendar r H)
    (_big : 64≤r) (lo : 2≤n) (up : n≤2^r) (ih : ∀ d<n, LongClears H 15 d)
    (small : Fintype.card G≤smallOrder n)
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (longTime 15 n) f := by
  have pos : 1≤Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp (by simpa using lo)
  have lr := log_cap up
  have cap := small.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le _)
  rw [← pow_mul] at cap
  by_cases large : 64≤Nat.log 2 n
  · rw [max_eq_right (by omega : 64≤Nat.log 2 n+1),← pow_two] at cap
    exact large_log_steps out C large lr ih cap f chain
  rw [max_eq_left (by omega : Nat.log 2 n+1≤64)] at cap
  have fit : (Nat.log 2 n+1)*64≤64*(r+1) := by omega
  apply C.extend (order_steps C.toCalendar fit cap f chain)
  unfold longTime timeFor
  omega

end
end DFA.Descent

/-! Reduction through the permutation degree without a primitive
composition-length estimate. The allowance is 256 times log degree. -/
namespace DFA.Descent
noncomputable section
open Classical
variable {P : Type} [Group P] {H : ℕ → Subgroup P} {n t a r : ℕ}

theorem reduce_multiple {G : Type} [Group G] {w : ℕ} (C : Calendar r H) (ih : ∀ i<n, LongClears H w i) (red : Reduces G n)
    (t : ℕ) (u : H t →* G) : Gone H t (longTime w n) u := by
  obtain ⟨d,f,sd,sf,pd,pf,cap,p,seen⟩ := red
  have hit := ih d sd t (p.comp u)
  have last : Gone H (t+longTime w d) (longTime w f) (C.land hit) := by
    intro x hx
    by_contra ne
    obtain ⟨m,le,q,no⟩ := seen _ ne
    exact no (C.extend (ih m (le.trans_lt sf) _ (q.comp (C.land hit))) (long_mono le) x hx)
  exact C.extend (C.land_join hit last) (long_both pd pf cap)

theorem strong_actions (mrt : Maroti) (out : Assembly.OuterBound) (C : StrongCalendar r H)
    (big : 64≤r) (up : n≤2^r) : LongClears H 15 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases tiny : n≤1
    · exact fun t f => C.extend (small_degree tiny t f) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have lo : 2≤n := by omega
    have prior (m) (le : m<n) := ih m le (le.le.trans up)
    intro t f
    let U := f.range
    have split : Reduces U n → Gone H t (longTime 15 n) f :=
      fun h => from_range f (reduce_multiple C.toCalendar prior h _ f.rangeRestrict)
    by_cases prim : Primitive U.subtype
    · rcases primitive_cases mrt lo U prim with small|large|red
      · apply from_range f
        have chain : Below ⊤ f.rangeRestrict.range := by
          rw [MonoidHom.range_eq_top_of_surjective _ f.rangeRestrict_surjective]
          exact .same
        exact small_strong out C big lo up prior small f.rangeRestrict chain
      · exact C.extend (natural_steps C.toCalendar (by have := large.1; omega) up f large.2)
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact split red
    apply split
    by_cases tr : Transitive U.subtype
    · exact imprimitive U.subtype_injective tr (by by_contra no; exact prim ⟨tr,no⟩)
    exact intransitive lo U.subtype_injective tr

theorem strong_vanish (mrt : Maroti) (out : Assembly.OuterBound) (big : 64≤r)
    {B : ℕ → Subgroup (Sym (2^r))} (C : StrongCalendar r B) (t : ℕ) :
    B (t+256*r)=⊥ := by
  have done := strong_actions mrt out C big le_rfl t (B t).subtype
  rw [longTime,timeFor,Nat.log_pow (by decide : 1<2)] at done
  rw [show (15+1)*(16*r)=256*r by ring] at done
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr (done ⟨x,C.dec (Nat.le_add_right _ _) hx⟩ hx)

end
end DFA.Descent
