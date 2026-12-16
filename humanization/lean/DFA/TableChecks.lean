import DFA.SimpleGroupData
import DFA.SharpThree

/-!
# Arithmetic of the simple group tables and the second proof of the bound
-/

/-! The order comparisons needed for the outer automorphism estimate, including
the small linear ranks and the triality case. -/
namespace DFA.Verification
variable {o q d f b t : ℕ}

lemma fieldSize.outer (h : fieldSize q f) (le : b≤t*f) (lt : q^t<o) :
    2^b < o := by
  apply lt_of_le_of_lt _ lt
  apply (Nat.pow_le_pow_right (by decide : 0<2) le).trans
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h.2 _

lemma projective_lower (start : 8≤q) (le : q*(q^2-1)≤2*o) : q^2<o := by
  have e : 2*q<q^2-1 := by
    have : 8*q≤q^2 := by rw [pow_two]; exact Nat.mul_le_mul_right q start
    omega
  have k := Nat.mul_lt_mul_of_pos_left e (by omega : 0<q)
  rw [show q*(2*q)=2*q^2 by ring] at k
  omega

lemma rank_three (start : 3≤q) (le : q^3*(q^2-1)*(q^3-1)≤3*o) :
    q^6<o := by
  have a : 9≤q^2 := Nat.pow_le_pow_left start 2
  have c : 27≤q^3 := Nat.pow_le_pow_left start 3
  have p : 3*q^3 < (q^2-1)*(q^3-1) :=
    (show 3*q^3<8*(q^3-1) by omega).trans_le
      (Nat.mul_le_mul_right _ (show 8≤q^2-1 by omega))
  have k := Nat.mul_lt_mul_of_pos_left p (by omega : 0<q^3)
  rw [show q^3*(3*q^3)=3*q^6 by ring,←Nat.mul_assoc] at k
  omega

lemma rank_four (start : 2≤q)
    (le : q^6*(q^2-1)*(q^3-1)*(q^4-1)≤4*o) : q^8<o := by
  have a : 4≤q^2 := Nat.pow_le_pow_left start 2
  have c : 8≤q^3 := Nat.pow_le_pow_left start 3
  have d : 16≤q^4 := Nat.pow_le_pow_left start 4
  have l : (q^2-1)*7*15 ≤ (q^2-1)*(q^3-1)*(q^4-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have p : 4*q^2 < (q^2-1)*(q^3-1)*(q^4-1) := by omega
  have k := Nat.mul_lt_mul_of_pos_left p (show 0<q^6 by positivity)
  rw [show q^6*(4*q^2)=4*q^8 by ring,←Nat.mul_assoc,←Nat.mul_assoc] at k
  omega

lemma linear_lower (start : 2≤q) (rank : 3≤d) (data : linearLower q d o) :
    q^(2*d)<o := by
  by_cases e : d=3
  · obtain ⟨l,r⟩ := data.2.1 e
    rw [e]
    exact rank_three l r
  by_cases u : d=4
  · rw [u]
    exact rank_four start (data.2.2 u)
  apply lt_of_le_of_lt _ data.1
  apply Nat.pow_le_pow_right (by omega)
  have h : 4*d≤d*(d-1) := by
    rw [Nat.mul_comm 4]
    exact Nat.mul_le_mul_left d (by omega)
  omega

lemma triality_lower (start : 2≤q)
    (h : q^12*(q^2-1)*(q^4-1)^2*(q^6-1)≤4*o) :
    q^24<o := by
  have frac (j : ℕ) (hj : 2≤j) : 3*q^j≤4*(q^j-1) := by
    have e : 4≤q^j := (Nat.pow_le_pow_left start 2).trans (Nat.pow_le_pow_right (by omega) hj)
    omega
  have p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (q^12) (frac 2 le_rfl))
    (Nat.pow_le_pow_left (frac 4 (by decide)) 2)) (frac 6 (by decide))
  rw [show q^12*(3*q^2)*(3*q^4)^2*(3*q^6)=81*q^4*q^24 by ring,
    show q^12*(4*(q^2-1))*(4*(q^4-1))^2*(4*(q^6-1))=
      256*(q^12*(q^2-1)*(q^4-1)^2*(q^6-1)) by ring] at p
  have z : 16≤q^4 := Nat.pow_le_pow_left start 4
  have l := Nat.mul_lt_mul_of_pos_right (show 1024<81*q^4 by omega)
    (show 0<q^24 by positivity)
  omega

end DFA.Verification

/-! Integer verification of the order versus subgroup index inequalities.
If q^k ≤ i and 2^w ≤ q^(k²), then q^w ≤ 2^((1+floor(log₂ i))²). -/
namespace DFA.Verification
open Classical
variable {q f w k i o b : ℕ}

lemma fieldSize.two (p : fieldSize q f) : 2≤q :=
  (show 2≤2^f by simpa using Nat.pow_le_pow_right (by decide : 0<2) p.1).trans p.2

lemma index_estimate (size : o≤q^w) (idx : q^k ≤ i) (qpos : 2≤q)
    (power : 2^w ≤ q^(k^2)) : o ≤ maxSize i := by
  let L := Nat.log 2 i+1
  have le : q^k≤2^L := idx.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have numeric : w ≤ L*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    rw [pow_two, pow_mul] at power
    exact power.trans (Nat.pow_le_pow_left le _)
  calc
    _ ≤ q^(L*k) := size.trans (Nat.pow_le_pow_right (by omega) numeric)
    _ = (q^k)^L := by rw [Nat.mul_comm,pow_mul]
    _ ≤ (2^L)^L := Nat.pow_le_pow_left le _
    _ ≤ maxSize i := by
      rw [←pow_mul,←pow_two]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_left (Nat.succ_le_succ (show Nat.log 2 i ≤ degreeBits 1 i by unfold degreeBits; omega)) _)

lemma index_small (size : o≤2^256) (i : ℕ) : o≤maxSize i := by
  have a : 256≤(degreeBits 1 i+1)^2 := by
    have : 16≤degreeBits 1 i+1 := by unfold degreeBits; omega
    exact Nat.pow_le_pow_left this 2
  exact size.trans (Nat.pow_le_pow_right (by decide) a)

lemma square_level (two : 2≤q) (h : w≤k^2) : 2^w ≤ q^(k^2) :=
  (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_le_pow_left two _)

lemma triple_level (three : 3≤q) (h : 2*w ≤ 3*k^2) : 2^w ≤ q^(k^2) := by
  by_contra! lt
  apply not_le.mpr (Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0))
  rw [←pow_mul,Nat.mul_comm w,←pow_mul,Nat.mul_comm (k^2)]
  refine (Nat.pow_le_pow_right (by decide : 0<2) h).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((by decide : 2^3 ≤ 3^2).trans (Nat.pow_le_pow_left three _)) _

lemma linear_level {d : ℕ} (h : (3≤d ∧ 4≤q) ∨ (5≤d ∧ 3≤q)) :
    2^(d^2-1) ≤ q^((d-1)^2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have e : (j+1)^2-1 = j^2+2*j := by rw [show (j+1)^2=j^2+2*j+1 by ring]; omega
  rw [e]
  rcases h with ⟨p,r⟩|⟨p,r⟩
  · have le : j^2+2*j ≤ 2*j^2 := by nlinarith
    apply (Nat.pow_le_pow_right (by decide : 0<2) le).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left r _
  exact triple_level r (by nlinarith)

lemma exceptional_level (p : fieldSize q f) (h : exceptional q k w) :
    2^w ≤ q^(k^2) := by
  rcases h with ⟨rfl,rfl,hq⟩|h
  · exact triple_level (by omega) (by decide)
  apply square_level p.two
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end DFA.Verification

/-! A bound on the order of a nonalternating simple group in terms
of the degree of any of its nontrivial actions. -/
namespace DFA.Verification
open Classical
variable {o b i : ℕ}

theorem Row.degree (row : Row o b i) : o ≤ maxSize i := by
  cases row with
  | small size _ => exact index_small size _
  | binaryLinear d _ size _ idx =>
    have h : 2^d ≤ 2^(Nat.log 2 i+1) := idx.trans (Nat.lt_pow_succ_log_self (by decide) i)
    have l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    exact size.2.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left (l.trans (Nat.succ_le_succ (show Nat.log 2 i ≤ degreeBits 1 i by unfold degreeBits; omega))) _))
  | projectiveLine q f p start size _ idx =>
    exact index_estimate size.2 (k:=1) (by rwa [pow_one]) p.two (by
      rw [one_pow,pow_one]; exact start)
  | linear q f d p start size _ idx => exact index_estimate size.2 idx p.two (linear_level start)
  | unitary q f d p _ size _ idx => exact index_estimate size.2 idx p.two (square_level p.two le_rfl)
  | symplectic q f t p rank start size _ idx =>
    apply index_estimate size.2 idx p.two
    apply triple_level start
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2*(2+z)-1=3+2*z by omega]
    nlinarith
  | binarySymplectic t rank size _ idx =>
    apply index_estimate size.2 idx (by decide)
    apply square_level (by decide)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2*(4+z)-2=6+2*z by omega]
    nlinarith
  | orthogonal q f t p rank size _ idx =>
    apply index_estimate size.2 idx p.two
    apply square_level p.two
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2*(4+z)-2=6+2*z by omega]
    have e : 2*(4+z)^2+1 ≤ (6+2*z)^2 := by nlinarith
    omega
  | exceptionalType q f k w p info size _ idx =>
    exact index_estimate size idx p.two (exceptional_level p info)

theorem SimpleGroupData.degree (h : SimpleGroupData) : SimpleDegree := by
  intro T _ _ _ nonab B proper
  obtain ⟨u,v,ne⟩ := nonab
  rcases h T ⟨u,v,fun eq => ne eq⟩ with alt|rows
  · exact .inr alt
  exact .inl (rows B proper).degree

end DFA.Verification

/-! Deriving the outer order estimate in every row. The alternating
case uses the already proved reconstruction of the underlying point set. -/
namespace DFA.Verification
noncomputable section
open Classical Equiv Reference
variable {o b i : ℕ}

theorem OrderData.outer (data : OrderData o b) : 2^b < o := by
  cases data with
  | small bounds =>
    rcases bounds with ⟨l,h⟩|⟨l,h⟩ <;> exact (Nat.pow_le_pow_right (by decide) h).trans_lt l
  | projectiveLine q f p start size out =>
    exact p.outer out (projective_lower start size)
  | linearUnitary q f d p start size out =>
    exact p.outer out (linear_lower p.two start size)
  | symplectic q f t p rank size out =>
    have a : 2≤t^2 := (by decide : 2≤2^2).trans (Nat.pow_le_pow_left rank 2)
    exact p.outer out ((Nat.pow_le_pow_right (by have := p.two; omega) a).trans_lt size)
  | orthogonal q f t p rank size out =>
    rcases out with out|⟨_,out,h⟩
    · have a : 8≤t*(t-1) := (by decide : 8≤4*3).trans (Nat.mul_le_mul rank (by omega))
      exact p.outer out ((Nat.pow_le_pow_right (by have := p.two; omega) a).trans_lt size)
    exact p.outer out (triality_lower p.two h)
  | exceptionalType q f p out =>
    rcases out with ⟨le,lt⟩|⟨le,lt⟩
    · exact (Nat.pow_le_pow_right (by decide) le).trans_lt (p.2.trans_lt lt)
    exact p.outer le lt

theorem Row.outer (row : Row o b i) : 2^b < o := by
  apply OrderData.outer
  cases row with
  | small _ bounds => exact .small bounds
  | binaryLinear _ _ size out _ | binarySymplectic _ _ size out _ =>
    exact .small (.inl ⟨size.1,by omega⟩)
  | projectiveLine q f p start size out _ => exact .projectiveLine q f p start size.1 out
  | linear q f d p start size out _ => exact .linearUnitary q f d p (by omega) size.1 out
  | unitary q f d p start size out _ => exact .linearUnitary q f d p start size.1 out
  | symplectic q f t p rank _ size out _ => exact .symplectic q f t p rank size.1 out
  | orthogonal q f t p rank size out _ => exact .orthogonal q f t p rank size.1 out
  | exceptionalType q f _ _ p _ _ out _ => exact .exceptionalType q f p out

theorem alternating_outer {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (nonab : Sampling.Nonabelian T) {m : ℕ} (lo : 9≤m)
    (e : T ≃* alternatingGroup (Fin m)) :
    2^(inner T).index < Fintype.card T := by
  have order : 2 * Nat.card T = m.factorial := by
    rw [Nat.card_congr e.toEquiv]
    exact alternating_size lo
  obtain ⟨a,inj⟩ := automorphism_action lo e
  have le := Nat.card_le_card_of_injective a inj
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin m),Fintype.card_fin] at le
  have iso : T ≃* inner T := MonoidHom.ofInjective (Phases.faithful_conjugation nonab)
  have idx : (inner T).index ≤ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=T))
    rw [order, Nat.card_congr iso.toEquiv, (inner T).index_mul_card]
    exact le
  have big : (9:ℕ).factorial ≤ m.factorial := Nat.factorial_le lo
  have : 8 < m.factorial := lt_of_lt_of_le (by decide) big
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.pow_le_pow_right (by decide : 0<2) idx).trans_lt (by omega)

theorem SimpleGroupData.kohl (data : SimpleGroupData) : Reference.Kohl := by
  intro T _ _ _ nonab
  rcases data T nonab with ⟨m,lo,⟨e⟩⟩|rows
  · obtain ⟨x,y,h⟩ := nonab
    exact alternating_outer ⟨x,y,fun eq => h eq⟩ lo e
  exact (rows ⊥ bot_ne_top).outer

end
end DFA.Verification

/-! Second derivation of the same exponent. This proof uses data on simple
groups and the diameter estimate. It has no primitive group hypothesis
or outer automorphism bound among its arguments. -/
namespace DFA.Verification
noncomputable section
open Classical Descent Assembly NormalWords
variable {a r : ℕ}

theorem input_from_tables (data : SimpleGroupData) (diam : DiameterBound a) :
    SharpInput 4 := by
  have out := Reference.outer_of_kohl data.kohl
  refine ⟨512*directFee a,64,?_⟩
  intro r big
  obtain ⟨W,price,play⟩ := direct_calendar out diam r
  let D := W (256*r)
  have ok (z : Assembly.Tests r) : val z (D.block D.x)=val z (D.block D.y) := by
    have h := Verification.vanish data.degree out big (play z) 0
    rw [zero_add] at h
    exact (identical h D.y).symm
  have witness : AtLength (PermutationLaw (2^r)) (D.block D.x).length :=
    ⟨D.block D.x,D.block D.y,D.inj.ne D.ne,rfl,D.same D.y,from_fixed _ _ ok⟩
  exact (Nat.find_min' (permutation_exists _) witness).trans
    ((price _).trans (Nat.pow_le_pow_right (by decide) (direct_cost _ _)))

theorem separation_from_tables (data : SimpleGroupData) (diam : DiameterBound a) :
    SharpConclusion 4 :=
  sharp_inverse (by decide) (input_from_tables data diam)

end
end DFA.Verification
