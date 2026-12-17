import DFA.Products
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# Kernel separation and return up to an inner automorphism
-/

/-! Distinct kernels with the same nonabelian simple quotient
use one copy of that quotient each. -/
namespace DFA.Sampling
noncomputable section
open Classical
variable {G H I : Type} [Group G] [Group H] [IsSimpleGroup H] [Fintype H]

theorem independent_quotients [Fintype I] (ha : Nonabelian H)
    (π : I → G →* H) (p : ∀ i, Function.Surjective (π i))
    (dif : Function.Injective (fun i => (π i).ker)) :
    Function.Surjective (fun x i => π i x) := by
  have all : Marking Set.univ π (Fintype.card H) := by
    apply bounded_marking _ (fun _ => le_rfl) (fun _ => ha)
    · rintro i j h ⟨e,he⟩
      apply h
      apply dif
      ext x
      change x ∈ (π i).ker ↔ x ∈ (π j).ker
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← he x (Set.mem_univ x),e.map_eq_one_iff]
    · intro i
      rw [Set.image_univ,Set.range_eq_univ.mpr (p i),Subgroup.closure_univ]
  intro t
  obtain ⟨x,_,hx⟩ := simultaneous all t
  exact ⟨x,funext hx⟩

theorem kernel_bound [Fintype I] [Fintype G] {R : ℕ} (card : Fintype.card G ≤ 2^R)
    (ha : Nonabelian H) (π : I → G →* H) (p : ∀ i, Function.Surjective (π i))
    (dif : Function.Injective (fun i => (π i).ker)) : Fintype.card I ≤ R := by
  have h := Fintype.card_le_of_surjective _ (independent_quotients ha π p dif)
  rw [Fintype.card_fun] at h
  apply (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
  exact (Nat.pow_le_pow_left (show 2 ≤ Fintype.card H from Fintype.one_lt_card) _).trans
    (h.trans card)

end
end DFA.Sampling

/-! Least return of a simple quotient under an automorphism of the source. -/
namespace DFA.Phases
noncomputable section
open Classical Function Sampling
variable {G H : Type} [Group G] [Group H]

def act (α : MulAut G) (K : Subgroup G) := K.comap α.toMonoidHom
def atTime (α : MulAut G) (π : G →* H) (t : ℕ) :=
  π.comp (α^t).toMonoidHom
def period (α : MulAut G) (π : G →* H) := minimalPeriod (act α) π.ker

lemma act_iter (α : MulAut G) (π : G →* H) (n : ℕ) :
    (act α)^[n] π.ker = (atTime α π n).ker := by
  induction n with
  | zero =>
    rw [atTime,pow_zero,iterate_zero_apply]
    rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,act,atTime,atTime,pow_succ]
    rfl

lemma return_iff (α : MulAut G) (π : G →* H) (n : ℕ) :
    (atTime α π n).ker = π.ker ↔ period α π ∣ n := by
  rw [← act_iter]
  exact isPeriodicPt_iff_minimalPeriod_dvd

lemma period_of_pow {α : MulAut G} (π : G →* H) {n : ℕ} (h : α^n=1) :
    period α π ∣ n := by
  apply (return_iff _ _ _).mp
  rw [atTime,h]
  rfl

lemma translate {α : MulAut G} {β : MulAut H} {π : G →* H} {h : ℕ}
    (eq : ∀ x, β (π x) = π ((α^h) x)) (t : ℕ) (x : G) :
    (β^t) (π x) = π ((α^(h*t)) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',MulAut.mul_apply,ih,eq,Nat.mul_succ,Nat.add_comm,pow_add,MulAut.mul_apply]

lemma return_order {α : MulAut G} {β : MulAut H} {π : G →* H} {h n : ℕ}
    (p : Surjective π) (eq : ∀ x, β (π x) = π ((α^h) x))
    (hn : h ∣ n) (e : α^n=1) : h * orderOf β ∣ n := by
  obtain ⟨t,rfl⟩ := hn
  refine Nat.mul_dvd_mul_left h (orderOf_dvd_of_pow_eq_one ?_)
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := p y
  rw [translate eq,e,MulAut.one_apply,MulAut.one_apply]

variable [Fintype G] [Fintype H] [IsSimpleGroup H]

theorem phase_bound (α : MulAut G) (π : G →* H) (p : Surjective π)
    (ha : Nonabelian H) {R : ℕ} (card : Fintype.card G ≤ 2^R) : period α π ≤ R := by
  let f (i : Fin (period α π)) := atTime α π i.val
  have dif : Injective (fun i => (f i).ker) := by
    intro i j hij
    apply Fin.ext
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=act α) (x:=π.ker) i.isLt j.isLt).mp
    rwa [act_iter,act_iter]
  have surj (i) : Surjective (f i) := p.comp (α^i.val).surjective
  simpa only [Fintype.card_fin] using kernel_bound card ha f surj dif

theorem phase_return (α : MulAut G) (π : G →* H) (p : Surjective π)
    (ha : Nonabelian H) {R n : ℕ} (card : Fintype.card G ≤ 2^R) (pos : 0<n) (e : α^n=1) :
    let h := period α π
    0 < h ∧ h ≤ R ∧ ∃ β : MulAut H, (∀ x, β (π x) = π ((α^h) x)) ∧ h * orderOf β ∣ n := by
  have div := period_of_pow π e
  have fix := (return_iff α π _).mpr (dvd_refl (period α π))
  obtain ⟨β,hβ⟩ := factor_equiv π (atTime α π (period α π)) p
    (p.comp (α^period α π).surjective) fix.ge
  exact ⟨Nat.pos_of_dvd_of_pos div pos,phase_bound _ _ p ha card,β,hβ,
    return_order p (α:=α) hβ div e⟩

end
end DFA.Phases

/-! The outside input for the innerness reduction is a bound on
an outer quotient. The order restriction is inherited by the
implementing element itself. -/
namespace DFA.Phases
noncomputable section
open Classical Function Sampling
variable {G H O : Type} [Group G] [Group H] [Group O]

def Rough (B n : ℕ) := ∀ p ≤ B, Nat.Prime p → ¬p ∣ n

lemma Rough.of_dvd {B m n : ℕ} (h : Rough B n) (d : m ∣ n) : Rough B m :=
  fun p le hp hd => h p le hp (dvd_trans hd d)

lemma small_order [Fintype O] {B : ℕ} (hc : Fintype.card O ≤ B) {x : O}
    (h : Rough B (orderOf x)) : x=1 := by
  rw [← orderOf_eq_one_iff]
  by_contra ne
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
  have le := Nat.le_of_dvd Fintype.card_pos (dvd_trans d (orderOf_dvd_card (x:=x)))
  exact h p (le.trans hc) hp d

variable [Fintype H] [IsSimpleGroup H]

lemma faithful_conjugation (ha : Nonabelian H) : Injective (MulAut.conj (G:=H)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  by_contra ne
  obtain ⟨y,h⟩ := conjugate_noncommuting simple_diameter ha ne ne
  have eq : MulAut.conj x = 1 := MonoidHom.mem_ker.mp hx
  apply h
  rw [bracket_eq]
  set z := y*x*y⁻¹
  have test : x*z*x⁻¹ = z := by
    rw [← MulAut.conj_apply,eq,MulAut.one_apply]
  exact (mul_inv_eq_iff_eq_mul.mp test)

structure SmallOuter (H : Type) [Group H] (B : ℕ) : Prop where
  inner : ∀ β : MulAut H, Rough B (orderOf β) → β ∈ MulAut.conj.range

omit [Fintype H] [IsSimpleGroup H] in
lemma small_outer [Fintype O] (f : MulAut H →* O) {B : ℕ} (hc : Fintype.card O ≤ B)
    (kernel : f.ker ≤ MulAut.conj.range) : SmallOuter H B := by
  constructor
  intro β h
  exact kernel (MonoidHom.mem_ker.mpr (small_order hc (h.of_dvd (orderOf_map_dvd f β))))

theorem inner_return [Fintype G] (α : MulAut G) (π : G →* H) (p : Surjective π)
    (ha : Nonabelian H) {R n B : ℕ} (card : Fintype.card G ≤ 2^R) (pos : 0<n) (e : α^n=1)
    (rough : Rough B n) (outer : SmallOuter H B) :
    let h := period α π
    0 < h ∧ h ≤ R ∧ Rough B h ∧
      ∃! a : H, (∀ x, (MulAut.conj a) (π x) = π ((α^h) x)) ∧ h * orderOf a ∣ n := by
  obtain ⟨lo,hi,β,matchβ,ord⟩ := phase_return α π p ha card pos e
  obtain ⟨a,rfl⟩ := outer.inner β (rough.of_dvd (dvd_trans (dvd_mul_left _ _) ord))
  rw [orderOf_injective _ (faithful_conjugation ha)] at ord
  refine ⟨lo,hi,rough.of_dvd (period_of_pow π e),a,⟨matchβ,ord⟩,?_⟩
  rintro b ⟨hb,_⟩
  apply faithful_conjugation ha
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := p y
  rw [hb,matchβ]

end
end DFA.Phases

/-! Two successive time slices separate all coordinates in the direct power.
No classification of automorphisms is needed here. -/
namespace DFA.Mixed
noncomputable section
open Classical Sampling
variable {G : Type} [Group G]

def diag (G : Type) [Group G] (t : ℕ) : G →* (G → G) where
  toFun c g := MulAut.conj (g^t) c
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def layers (G : Type) [Group G] (t : ℕ) := (diag G t).range
def coord (g : G) := Pi.evalMonoidHom (fun _ : G => G) g

lemma diag_mem (s i : ℕ) (h : i<2) (c : G) : diag G (s+i) c ∈ chunk (layers G) s 2 :=
  ⟨i,h,MonoidHom.mem_range.mpr ⟨c,rfl⟩⟩

lemma full_coord (s : ℕ) (g : G) :
    coord g '' chunk (layers G) s 2 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨c,rfl⟩ := (MulAut.conj (g^s)).surjective y
  exact ⟨diag G (s+0) c,diag_mem s 0 (by decide) c,rfl⟩

lemma diag_succ (s : ℕ) (g c : G) :
    coord g (diag G (s+1) c) = coord g (diag G s (MulAut.conj g c)) := by
  change MulAut.conj (g^(s+1)) c = MulAut.conj (g^s) (MulAut.conj g c)
  rw [pow_succ,map_mul,MulAut.mul_apply]

variable [Fintype G] [IsSimpleGroup G]

lemma distinct (ha : Nonabelian G) (s : ℕ) (i j : G) (ne : i ≠ j) :
    ¬ ∃ e : G ≃* G, ∀ u ∈ chunk (layers G) s 2, e (coord j u) = coord i u := by
  rintro ⟨e,he⟩
  apply ne
  apply Phases.faithful_conjugation ha
  apply MulEquiv.ext
  intro c
  have h := he _ (diag_mem s 1 (by decide) c)
  have hf := he _ (diag_mem s 0 (by decide) (MulAut.conj j c))
  rw [Nat.add_zero] at hf
  rw [diag_succ,diag_succ,hf] at h
  exact (MulAut.conj (i^s)).injective h.symm

theorem layer_diameter (ha : Nonabelian G) (s : ℕ) :
    Diameter (chunk (layers G) s 2) (productCost (Fintype.card G) (Fintype.card G)) := by
  have mark : Marking (chunk (layers G) s 2) coord (Fintype.card G) := by
    apply bounded_marking _ (fun _ => le_rfl) (fun _ => ha) (distinct ha s)
    intro i
    rw [full_coord,Subgroup.closure_univ]
  exact product_diameter mark fun _ _ h => funext h

end
end DFA.Mixed
