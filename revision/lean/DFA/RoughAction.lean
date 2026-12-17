import DFA.SimplePower

/-!
# Rigidity of labels with rough period

The outer quotient estimate is used only on the simple factors.
A return of a map to such a factor has period at most the binary
logarithm of the order of the source. This also controls any
permutation of isomorphic factors.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Sampling Subgroup Phases

lemma rough_one {B m n : ℕ} (h : Rough B n) (le : m≤B) (d : m∣n) (pos : 0<m) : m=1 := by
  by_contra ne
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
  exact h p ((Nat.le_of_dvd pos dv).trans le) hp (dvd_trans dv d)

variable {G T : Type} [Group G] [Group T] [Fintype G] [Fintype T]
    {E B D n : ℕ}

lemma divides (π : G →* T) (s : Surjective π) : Fintype.card T ∣ Fintype.card G := by
  rw [Descent.factor_size π s]
  exact dvd_mul_right _ _

lemma subgroup_dvd (K : Subgroup G) : Fintype.card K ∣ Fintype.card G := by
  simpa only [Nat.card_eq_fintype_card] using K.card_subgroup_dvd_card

lemma no_shift [IsSimpleGroup T] (out : Assembly.OuterBound)
    (card : Fintype.card G ≤ 2^E) (div : Fintype.card G ∣ D.factorial)
    (ec : 2*E≤B) (dc : D≤B) (rough : Rough B n) (pos : 0<n)
    (α : MulAut G) (e : α^n=1) (π : G →* T) (onto : Surjective π)
    (na : Nonabelian T) : ∀ x, π (α x)=π x := by
  obtain ⟨O,_,_,size,f,k⟩ := out T na E ((Fintype.card_le_of_surjective _ onto).trans card)
  obtain ⟨lo,hi,_,g,⟨eq,ord⟩,_⟩ := inner_return α π onto na card pos e rough
    (small_outer f (size.trans ec) k)
  have h : period α π=1 := rough_one rough (by omega) (period_of_pow π e) lo
  rw [h,pow_one] at eq
  have z : g=1 := by
    rw [← orderOf_eq_one_iff]
    by_contra ne
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
    have a := hp.dvd_factorial.mp (dvd_trans d (dvd_trans (orderOf_dvd_card (x:=g))
      (dvd_trans (divides π onto) div)))
    exact rough _ (a.trans dc) hp (dvd_trans d (dvd_trans (dvd_mul_left _ _) ord))
  rw [z,map_one] at eq
  exact fun x => (eq x).symm

omit [Fintype G] in
lemma transport_pow (α : MulAut G) (n : ℕ) (x : monolith G) :
    (((transport α)^n) x).val=(α^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' α,MulAut.mul_apply,MulAut.mul_apply,← ih]
    rfl

def Rigid (B : ℕ) (G : Type) [Group G] :=
  ∀ {n : ℕ}, 0<n → Rough B n → ∀ α : MulAut G, α^n=1 → α=1

theorem rigid (out : Assembly.OuterBound) (a : Active G)
    (card : Fintype.card G ≤ 2^E) (div : Fintype.card G ∣ D.factorial)
    (ec : 2*E≤B) (dc : D≤B) : Rigid B G := by
  intro n pos rough α e
  obtain ⟨s⟩ := simple_power a
  have pow : (transport α)^n=1 := by
    apply MulEquiv.ext
    intro x
    exact Subtype.ext (by rw [transport_pow,e]; rfl)
  have le := (Fintype.card_le_of_injective _ (monolith G).subtype_injective).trans card
  have dv := dvd_trans (subgroup_dvd (monolith G)) div
  apply determined a
  intro x
  have z : transport α x=x := by
    apply s.read.injective
    funext i
    rw [s.eq,s.eq]
    exact no_shift out le dv ec dc rough pos _ pow _ (s.onto i) s.nonab x
  exact congrArg Subtype.val z

theorem literal_period {R : ℕ} (a : Active T) (rig : Rigid B T)
    (α : MulAut G) (π : G →* T) (onto : Surjective π)
    (card : Fintype.card G ≤ 2^R) (pos : 0<n) (e : α^n=1) (rough : Rough B n) :
    ∃ h, 0<h ∧ h≤R ∧ Rough B h ∧ ∀ x, π ((α^h) x)=π x := by
  obtain ⟨lo,hi,β,hβ,dv⟩ := kernel_period a α π onto card pos e
  have z := rig (orderOf_pos β) (rough.of_dvd (dvd_trans (dvd_mul_left _ _) dv))
    β (pow_orderOf_eq_one _)
  rw [z] at hβ
  exact ⟨_,lo,hi,rough.of_dvd (period_of_pow π e),fun x => (hβ x).symm⟩

end
end DFA.Deep
