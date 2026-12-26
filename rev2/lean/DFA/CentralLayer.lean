import DFA.CentralChanges
import DFA.CentralWeights
import DFA.SchurField

/-!
# A central extension over a minimal normal subgroup
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle Subgroup
variable {G Q : Type} [Group G] [Group Q] {q : G →* Q} {B : Subgroup Q} {N : Subgroup G}

structure Layer (q : G →* Q) (B : Subgroup Q) (N : Subgroup G) : Prop where
  onto : Surjective q
  above : N=B.comap q
  center_eq : q.ker=N⊓centralizer (N : Set G)
  nonab : ¬N≤centralizer (N : Set G)
  simple : Atom ⊤ B

namespace Layer
variable (l : Layer q B N)

def proj (l : Layer q B N) : N →* B :=
  (q.comp N.subtype).codRestrict B (fun x => show x.val ∈ B.comap q from l.above.le x.property)

lemma sur : Surjective l.proj := by
  intro y
  obtain ⟨x,e⟩ := l.onto y.val
  have hx : x∈N := l.above.ge (mem_comap.mpr (e.symm ▸ y.property))
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

lemma in_ker (x : N) : x∈l.proj.ker ↔ x.val∈q.ker :=
  ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),fun h =>
    MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp h))⟩

lemma central : l.proj.ker=center N := by
  apply Subgroup.ext
  intro x
  rw [l.in_ker,l.center_eq,mem_inf,mem_centralizer_iff,mem_center_iff]
  exact ⟨fun h y => Subtype.ext (h.2 _ y.property),
    fun h => ⟨x.property,fun y hy => congrArg Subtype.val (h ⟨y,hy⟩)⟩⟩

lemma cyclic [IsCyclic q.ker] : IsCyclic l.proj.ker := by
  let f := (N.subtype.comp l.proj.ker.subtype).codRestrict q.ker
    (fun x => (l.in_ker x.val).mp x.property)
  apply isCyclic_of_injective f
  exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : q.ker => x.val) e))

variable [B.Normal] [N.Normal]
lemma quiet {g : G} (top : action B (q g)=1) (base : action q.ker g=1) :
    Quiet l.proj (action N g) := by
  constructor
  · intro x
    have e := congrArg (fun f : MulAut B => (f (l.proj x)).val) top
    apply Subtype.ext
    change q (g*x.val*g⁻¹)=q x.val
    rw [map_mul,map_mul,map_inv]
    exact e
  intro x hx
  have y : x.val∈q.ker := (l.in_ker x).mp hx
  exact Subtype.ext (congrArg (fun f : MulAut q.ker => (f ⟨x.val,y⟩).val) base)

variable [Finite G] [Finite Q]

theorem bound {c : ℕ}
    (extra : ∀ H : Type, ∀ [Group H] [Finite H], ∀ f : H →* MulAut N,
      (∀ x, Quiet l.proj (f x)) → price f≤c) :
    price (action N) ≤ price (action B)+price (action q.ker)+c := by
  let f := (action B).comp q
  let g := (action q.ker).comp f.ker.subtype
  let t := (action N).comp f.ker.subtype
  have eq : price f=price (action B) := by
    have ef : f.range=(action B).range := by
      unfold f
      rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr l.onto,←MonoidHom.range_eq_map]
    exact same (MulEquiv.subgroupCongr ef)
  have a := after f (action N)
  rw [eq] at a
  have b := after g t
  have h : price g ≤ price (action q.ker) := restrict _ _
  have m := extra g.ker (t.comp g.ker.subtype) (fun x =>
    l.quiet (MonoidHom.mem_ker.mp x.val.property) (MonoidHom.mem_ker.mp x.property))
  rw [add_assoc]
  exact a.trans (Nat.add_le_add_left (b.trans (Nat.add_le_add h m)) _)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  [Finite V] [Nontrivial V] [Finite F] {ρ : G →* End F V}

include l in
theorem abelian_case (h : Sound ρ) (ab : ∀ x y : B, x*y=y*x)
    [IsCyclic q.ker] : price (action N)≤price (action q.ker)+24*Nat.log 2 (Nat.card V) := by
  obtain ⟨W,s⟩ := any_piece (ρ.comp N.subtype)
  haveI := Submodule.nontrivial_iff_ne_bot.mpr s.live
  haveI := l.cyclic
  have size := (coset_bound s.irred (h.faithful s) l.central ab l.sur).trans
    (Nat.pow_le_pow_left (Submodule.finrank_le W) _)
  let d := Nat.log 2 (Nat.card V)
  have dim : finrank F V ≤ d := Nat.le_log_of_pow_le (by decide) (vector_bound F V)
  have le : Nat.card B ≤ 2^(2*(Nat.log 2 d+1)) := by
    rw [mul_comm, pow_mul]
    exact size.trans (Nat.pow_le_pow_left (dim.trans (Nat.lt_pow_succ_log_self (by decide) d).le) _)
  have u : price (action B) ≤ (2*(Nat.log 2 d+1))*(2*(Nat.log 2 d+1)) :=
    by_size ((Nat.card_le_card_of_injective _ (action B).range.subtype_injective).trans (aut_size le))
  have other := l.bound (fun _ _ _ f fix => quiet_size l.sur l.central.le le f fix)
  have log2 : (Nat.log 2 d+1)^2≤3*d := by
    have pos : 0<d := DiameterProof.log_pos (big_card V)
    apply le_trans _ (Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 2 pos.ne'))
    generalize Nat.log 2 d=m
    induction m with
    | zero => decide
    | succ m ih =>
      by_cases l : m<3
      · interval_cases m <;> decide
      rw [pow_succ 2 m]
      nlinarith [Nat.mul_le_mul_right m (show 3≤m by omega)]
  change price (action N)≤price (action q.ker)+24*d
  nlinarith

end Layer

end
end DFA.Revision.Composition
