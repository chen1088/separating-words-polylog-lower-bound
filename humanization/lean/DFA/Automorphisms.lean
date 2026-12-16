import DFA.Stages
import DFA.Summation
import DFA.GroupInputs

/-!
# Descent through finite factors and inner automorphisms
-/

/-! An elementary bound on composition length by the binary
logarithm of order, independent of any permutation representation. -/
namespace DFA.Descent
noncomputable section
open Classical Function

lemma simple_quotient {n : ℕ} (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (le : Fintype.card G≤n) :
    ∃ S : Type, ∃ _ : Group S, ∃ _ : Fintype S, ∃ _ : IsSimpleGroup S,
      ∃ π : G →* S, Surjective π := by
  induction n generalizing G with
  | zero =>
    have h : 0<Fintype.card G := Fintype.card_pos
    omega
  | succ n ih =>
    by_cases s : IsSimpleGroup G
    · exact ⟨G,inferInstance,inferInstance,s,MonoidHom.id _,surjective_id⟩
    have k : ∃ N : Subgroup G, N.Normal ∧ N≠⊥ ∧ N≠⊤ := by
      by_contra! bad
      apply s
      refine ⟨fun N normal => ?_⟩
      exact or_iff_not_imp_left.mpr (bad N normal)
    obtain ⟨N,norm,proper,small⟩ := k
    have inj : ¬Injective (QuotientGroup.mk' N) := by
      intro j
      have z := (MonoidHom.ker_eq_bot_iff _).mpr j
      rw [QuotientGroup.ker_mk'] at z
      exact proper z
    haveI : Nontrivial (G ⧸ N) := by
      obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (show N < (⊤ : Subgroup G) from lt_top_iff_ne_top.mpr small)
      exact ⟨⟨↑x,1,fun z => hx ((QuotientGroup.eq_one_iff x).mp z)⟩⟩
    have fit := Fintype.card_lt_of_surjective_not_injective _ (QuotientGroup.mk'_surjective N) inj
    obtain ⟨S,a,b,c,π,onto⟩ := ih (G ⧸ N) (by omega)
    exact ⟨S,a,b,c,π.comp (QuotientGroup.mk' N),onto.comp (QuotientGroup.mk'_surjective N)⟩

theorem finite_factors {n : ℕ} (G : Type) [Group G] [Fintype G] (bound : Fintype.card G≤2^n) :
    ∃ m≤n, Factors G m := by
  induction n generalizing G with
  | zero =>
    haveI : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp bound
    exact ⟨0,le_rfl,.trivial _⟩
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with tiny|non
    · exact ⟨0,Nat.zero_le _,.trivial _⟩
    obtain ⟨S,a,b,c,π,onto⟩ := simple_quotient G le_rfl
    have size : 2≤Fintype.card S := Fintype.one_lt_card
    rw [factor_size π onto,pow_succ'] at bound
    have low : Fintype.card π.ker ≤ 2^n :=
      Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ size).trans bound) (by decide)
    obtain ⟨m,l,comp⟩ := ih _ low
    exact ⟨m+1,Nat.succ_le_succ l,.next π onto comp⟩

end
end DFA.Descent

/-! A larger time allowance needs no external bound on the
length of a composition series of a primitive group. -/
namespace DFA.Descent
noncomputable section
open Classical
variable {P G : Type} [Group P] [Group G] {r n t d f k : ℕ} {H : ℕ → Subgroup P}

def longTime (r n : ℕ) := (r+1)*timeFor n

lemma long_both (pd : 0<d) (pf : 0<f) (cap : d*f≤n) :
    longTime r d + longTime r f ≤ longTime r n := by
  unfold longTime
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (time_both pd pf cap)

lemma long_mono (le : k≤n) : longTime r k≤longTime r n :=
  Nat.mul_le_mul_left _ (time_mono le)

def LongClears (H : ℕ → Subgroup P) (r n : ℕ) :=
  ∀ t (u : H t →* Sym n), Gone H t (longTime r n) u

end
end DFA.Descent

/-! The elementary bound on the time needed to kill an image
whose order has few binary digits. -/
namespace DFA.Descent
noncomputable section
open Classical Function
variable {G P : Type} [Group G] [Group P] {H : ℕ → Subgroup P} {r t s b : ℕ}

lemma log_cap {m : ℕ} (h : m≤2^b) : Nat.log 2 m≤b := by
  have x := Nat.log_mono_right (b:=2) h
  rwa [Nat.log_pow (by decide : 1<2)] at x

theorem order_steps [Fintype G] (C : Calendar r H) (pos : 1≤r)
    (small : b≤(r+1)^2) (cap : Fintype.card G≤2^b)
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (2*b) f := by
  obtain ⟨j,h,series⟩ := finite_factors G cap
  obtain ⟨w,hit,cost⟩ := factor_steps C series
    (cap.trans (Nat.pow_le_pow_right (by decide) small)) f chain
  apply C.extend hit
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  apply cost.trans
  nlinarith only [Nat.mul_le_mul_left (r+1) h,log_cap cap,Nat.mul_le_mul_right b pos]

lemma small_square (up : s≤r) : (s+1)^2≤(r+1)^2 :=
  Nat.pow_le_pow_left (Nat.succ_le_succ up) _

theorem simple_steps [Fintype G] [IsSimpleGroup G] (C : Calendar r H)
    (up : s≤r) (cap : Fintype.card G≤2^((s+1)^2))
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (2*s+3) f := by
  obtain ⟨w,hit,cost⟩ := wait_simple C f chain
    (cap.trans (Nat.pow_le_pow_right (by decide) (small_square up)))
  apply C.extend hit
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  apply cost.trans
  nlinarith only [log_cap cap,Nat.mul_le_mul_right (s+1) up]

lemma poly_double (h : 32≤t) : 2*(2*t+2)^2≤2^t := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith only [hn,ih,Nat.mul_le_mul_left n hn]

lemma poly_cap (h : 64≤s) : 2*(s+1)^2≤2^(s/2) :=
  (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : s+1≤2*(s/2)+2) _)).trans
    (poly_double (by omega))

end
end DFA.Descent

/-! A subnormal image inside an embedded subgroup can be pulled
back along the embedding. Only the original image must contain
the embedded subgroup. -/
namespace DFA.Descent
noncomputable section
open Classical Function
variable {P G T S : Type} [Group P] [Group G] [Group T] [Group S]

lemma pull_inside {a : P →* G} (chain : Below ⊤ a.range)
    (g : G →* T) (i : S →* T) (inj : Injective i) (incl : i.range≤g.range)
    (hit : ∀ x, g (a x)∈i.range) :
    ∃ v : P →* S, Below ⊤ v.range ∧ ∀ x, i (v x)=g (a x) := by
  let e := MonoidHom.ofInjective inj
  let f := (g.comp a).codRestrict i.range hit
  let v := e.symm.toMonoidHom.comp f
  have ok (x : P) : i (v x)=g (a x) :=
    congrArg Subtype.val (e.apply_symm_apply (f x))
  refine ⟨v,?_,ok⟩
  have h := (chain.map g).pull i
  have top : (Subgroup.map g ⊤).comap i = ⊤ := by
    rw [← MonoidHom.range_eq_map]
    apply top_unique
    intro x _
    exact Subgroup.mem_comap.mpr (incl (show i x∈i.range from ⟨x,rfl⟩))
  have bottom : (a.range.map g).comap i = v.range := by
    rw [← MonoidHom.range_comp]
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,inj ((ok x).trans hx)⟩
    rintro ⟨x,rfl⟩
    exact ⟨x,(ok x).symm⟩
  rwa [top,bottom] at h

end
end DFA.Descent

/-! Controlling an action by automorphisms. The group projecting
to automorphisms contains all inner automorphisms in its image.
The map from the later subgroup may only have subnormal image. -/
namespace DFA.Descent
noncomputable section
open Classical Function Assembly Sampling Phases
variable {G P S : Type} [Group G] [Group P] [Group S]
  {H : ℕ → Subgroup P} {r t s : ℕ}

theorem auto_steps [Fintype S] [IsSimpleGroup S] (out : OuterBound) (C : Calendar r H)
    (big : 64≤s) (up : s≤r) (nonab : Nonabelian S) (cap : Fintype.card S≤2^((s+1)^2))
    (g : G →* MulAut S) (incl : MulAut.conj.range≤g.range)
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (2*s+(2*s+3)) (g.comp f) := by
  obtain ⟨O,gr,fin,bound,p,ker⟩ := out _ nonab _ cap
  let q := p.comp g
  have size : Fintype.card q.range ≤ 2^s :=
    (Fintype.card_le_of_injective _ q.range.subtype_injective).trans
      (bound.trans ((poly_cap big).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have ok : s≤(r+1)^2 := by nlinarith
  have hit := order_steps C (by omega) ok size (q.rangeRestrict.comp f)
    (chain.project _ q.rangeRestrict_surjective)
  let a := C.after f (2*s)
  have inner (x : H (t+2*s)) : g (a x)∈MulAut.conj.range := by
    have h := hit (Subgroup.inclusion (C.dec (Nat.le_add_right t (2*s))) x) x.property
    exact ker (MonoidHom.mem_ker.mpr (congrArg Subtype.val h))
  obtain ⟨v,sub,eq⟩ := pull_inside (C.image chain (2*s)) g MulAut.conj
    (faithful_conjugation nonab) incl inner
  have done := simple_steps C up cap v sub
  apply C.join
  intro x hx
  change g (a x)=1
  rw [← eq x,done x hx,map_one]

end
end DFA.Descent
