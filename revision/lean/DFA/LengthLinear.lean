import DFA.MaximalCenter
import DFA.ChiefAction
import DFA.PeelComponent

/-!
# A linear bound for irreducible finite matrix groups
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Sampling Subgroup
variable [Finite G] [Finite F] [Finite V] [Nontrivial V]
    {n d : ℕ} {Q : Type} [Group Q] [Finite Q] {q : G →* Q} {B : Subgroup Q}

omit [Finite G] [Nontrivial V] in
lemma matrix_size (inj : Injective ρ) :
    Nat.card G ≤ 2^((Nat.log 2 (Nat.card V)+1)^2) := by
  haveI : Finite (End F V) := Finite.of_injective (fun f => (f : V → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  apply (Nat.card_le_card_of_injective _ inj).trans
  have e : Nat.card (End F V) = (Nat.card V)^finrank F V := by
    rw [Module.natCard_eq_pow_finrank (K:=F) (V:=End F V),
      Module.natCard_eq_pow_finrank (K:=F) (V:=V),←pow_mul]
    exact congrArg (Nat.card F ^ ·) (finrank_linearMap F F V V)
  rw [e,pow_two,pow_mul]
  have lo := Nat.le_log_of_pow_le (by decide : 1<2) (vector_bound F V)
  exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) (Nat.card V)).le
    _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))

omit [Finite F] [Finite G] [Finite Q] in
lemma Layer.components (l : Layer q B N) [N.Normal] (h : Sound ρ)
    {s : Finset (Pieces Q)} (gen : generated s=B) (r : rich s) :
    2^s.card≤finrank F V := by
  obtain ⟨W,t⟩ := any_piece (ρ.comp N.subtype)
  haveI := Submodule.nontrivial_iff_ne_bot.mpr t.live
  let f := q.comp N.subtype
  have ran : f.range=generated s := by
    rw [show f=q.comp N.subtype from rfl,MonoidHom.range_comp,range_subtype,l.above,
      map_comap_eq_self_of_surjective l.onto,gen]
  have ce : f.ker≤center N := fun x hx => l.central.le ((l.in_ker x).mpr hx)
  exact (component_rank (h.faithful t) t.irred ran ce r).trans (Submodule.finrank_le W)

theorem Layer.nonabelian_case (l : Layer q B N) [N.Normal] [B.Normal]
    (k : Reference.Kohl) (smaller : Smaller n) (cap : Nat.card V≤n)
    (inj : Injective ρ) (h : Sound ρ) (na : Nonabelian B) :
    price (action N)≤price (action q.ker)+42*Nat.log 2 (Nat.card V) := by
  obtain ⟨s,gen,r,fixed⟩ := chief_parts l.simple na
  let m := Nat.log 2 (Nat.card V)
  have pos : 1≤m := DiameterProof.log_pos (big_card V)
  have dim : finrank F V≤m := Nat.le_log_of_pow_le (by decide) (vector_bound F V)
  have many := l.components h gen r
  have cnt : s.card ≤ Nat.log 2 (m+1) := Nat.le_log_of_pow_le (by decide)
    (many.trans (dim.trans (Nat.le_succ _)))
  have small : s.card<n := Nat.lt_two_pow_self.trans_le
    (many.trans (Nat.lt_two_pow_self.le.trans ((vector_bound F V).trans cap)))
  have sz : Nat.card Q≤2^((m+1)^2) :=
    (Nat.card_le_card_of_surjective q l.onto).trans (matrix_size inj)
  have cost := fixed.cost gen r k smaller small (Nat.succ_pos _) sz
  have more := l.bound (c:=0) (fun _ _ _ f hf => (zero_price f
    (fun x => quiet_one (hf x) l.sur l.central.le (chief_perfect l.simple na))).le)
  have bound : price (action B) ≤ 42*m := by
    apply cost.trans
    have sq := log_sq (m+1)
    have p := Nat.log_le_self 2 (m+1)
    have z := Nat.mul_le_mul_right (2*Nat.log 2 (m+1)+3) cnt
    nlinarith
  change price (action N)≤price (action q.ker)+42*m
  omega

theorem sound_bound (k : Reference.Kohl) (smaller : Smaller n) (cap : Nat.card V≤n)
    (inj : Injective ρ) (irr : Irred ρ) (ih : ∀ j<finrank F V, LinearGoal F n j)
    (h : Sound ρ) : len G+12≤127*Nat.log 2 (Nat.card V) := by
  obtain ⟨A,b⟩ := maximal_base G
  letI := b.norm
  obtain ⟨cy,size⟩ := h.abelian b.ab
  have base := (by_cyclic A).trans (Nat.log_mono_right size)
  by_cases trivial : centralizer (A : Set G)≤A
  · have eq : (action A).ker=A := (central_ker A).trans (le_antisymm trivial b.ab)
    have s := split (action A)
    have cost := (by_order A).trans (Nat.log_mono_right size)
    rw [eq] at s
    have pos := DiameterProof.log_pos (big_card V)
    omega
  obtain ⟨Q,_,_,q,B,N,a,norm,l⟩ := b.layer trivial
  subst A
  haveI := l.simple.normal
  have tail := central_cost inj irr h cap ih N l.nonab
  have upper : price (action N)≤price (action q.ker)+42*Nat.log 2 (Nat.card V) := by
    by_cases na : Nonabelian B
    · exact l.nonabelian_case k smaller cap inj h na
    exact (l.abelian_case h (Descent.commutative na)).trans (by omega)
  have whole := split (action N)
  omega

theorem linear_length (F : Type) [Field F] [Finite F] (k : Reference.Kohl) (smaller : Smaller n)
    (d : ℕ) : LinearGoal F n d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H _ _ X _ _ _ _ dim cap r inj irr
    subst d
    by_cases h : Sound r
    · exact sound_bound k smaller cap inj irr ih h
    obtain ⟨A,norm,C,t⟩ := max_exists h
    exact with_labels smaller cap inj irr ih ⟨C,t⟩

end
end DFA.Revision.Composition
