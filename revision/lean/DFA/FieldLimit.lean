import DFA.ClassicalRanges

/-!
# The field and dimension of any remaining group

A large order forces many column parameters. Combining this with
the upper bound on the column subgroup restricts the size of the
field. These numerical estimates also give a finite index set
on which to choose one representative of each required type.
-/
namespace DFA.Revision
noncomputable section
open Classical Verification Sampling Assembly Bounds

variable {r g t w k q d : ℕ} {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    {P : Feature}

def groupBits (r g : ℕ) := 64*(r+1)+4096*g^2
def typeCap (r t : ℕ) := 10240*t+gain r+16
def weight (q d : ℕ) := (d+1)*gain q

lemma Range.space (a : Range r g t) : 2^32*t ≤ r+1 := by
  apply le_trans _ a.room
  apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=t)).le).trans
  rw [← pow_add]
  have := a.pos
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Range.gain (a : Range r g t) : t≤Revision.gain r := by
  have h := Nat.le_log_of_pow_le (by decide : 1<2) a.room
  unfold Revision.gain
  omega

lemma field_limit (a : Range r g t) (h : Hard r g t T) (s : Conditions P T w k) :
    128≤k ∧ k≤2*g ∧ w≤2^(1024*t) ∧ Fintype.card T≤2^groupBits r g ∧
    w^k≤2^(2*g) := by
  obtain ⟨B,prop,cap⟩ := h.index
  have p := a.positive
  have up : w^k ≤ 2^(2*g) := by
    apply ((s.rows.index prop).trans (Nat.mul_le_mul_left 2 cap)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rank := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left s.field k).trans up)
  have hi : Fintype.card T ≤ 2^(512*g*k) := by
    apply s.size.trans
    rw [show 256*k^2=k*(256*k) by ring,pow_mul w k,show 512*g*k=2*g*(256*k) by ring,pow_mul 2 (2*g)]
    exact Nat.pow_le_pow_left up _
  have lo : light r g t < 512*g*k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.big.trans_le hi)
  have l : g^2/t < 512*g*k := lt_of_le_of_lt (Nat.le_add_left _ _) lo
  have lg : g < 512*k*t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    rw [show g*(512*k*t)=512*g*k*t by ring,← sq]
    exact (Nat.div_lt_iff_lt_mul a.pos).mp l
  have wk : w ≤ 2^(1024*t) := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt s.rank)).mp (show w^k ≤ (2^(1024*t))^k from ?_)
    rw [← pow_mul]
    exact up.trans (Nat.pow_le_pow_right (by decide) (by linarith only [lg]))
  refine ⟨?_,rank,wk,hi.trans (Nat.pow_le_pow_right (by decide) ?_),up⟩
  · by_contra! small
    have sk : k≤127 := by omega
    have gm := lg.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sk))
    have squeeze := Nat.mul_le_mul (Nat.mul_le_mul_left 512 gm.le) sk
    have low : 64*(r+1) < 512*g*k := lt_of_le_of_lt (Nat.le_add_right _ _) lo
    have := a.space
    norm_num at this
    omega
  unfold groupBits
  nlinarith only [Nat.mul_le_mul_left (512*g) rank,Nat.zero_le (g^2),Nat.zero_le (r+1)]

lemma bit_weight (l : 2≤w) (first : w^k≤2^(2*g))
    (lo : 1≤k) (size : q≤w^2) (dim : d≤5*k) : weight q d ≤ 48*g := by
  have k_le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left l k).trans first)
  have s : (q+1)^k ≤ 2^(6*g) := by
    apply (Nat.pow_le_pow_left (show q+1≤2*w^2 by nlinarith) k).trans
    rw [mul_pow,pow_right_comm]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) k_le)
      (Nat.pow_le_pow_left first 2)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e : Nat.log 2 (q+1)*k ≤ 6*g := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : q+1≠0)) _).trans s
  unfold weight gain
  have := Nat.mul_le_mul_right (Nat.log 2 (q+1)+1) (show d+1≤6*k by omega)
  linarith only [e,this,k_le]

theorem qualifying (E : Registry P) (a : Range r g t) (na : Nonabelian T)
    (h : Hard r g t T) : Fintype.card T≤2^groupBits r g ∧
      ∃ q d j, q≤2^(2048*t) ∧ d≤10*g ∧ weight q d≤48*g ∧ P T q d ∧ E.tag T q d j := by
  obtain ⟨x,y,ne⟩ := na
  obtain ⟨F,ord,rep,extra⟩ := (E.supply T ⟨x,y,fun eq => ne eq⟩).resolve_left h.other
  rcases bounds _ (Family.to_parameters ord) rep extra with low|⟨w,k,s⟩
  · have room := a.space
    have impossible := h.big.trans_le low
    have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp impossible
    exfalso
    apply (not_lt.mpr _ l)
    have u : 4≤r+1 :=
      (show 4≤2^32 by decide).trans ((Nat.le_mul_of_pos_right _ a.pos).trans room)
    exact ((show 256≤64*4 by decide).trans (Nat.mul_le_mul_left 64 u)).trans (Nat.le_add_right _ _)
  obtain ⟨kl,kh,small,cap,up⟩ := field_limit a h s
  obtain ⟨q,d,_,size,_,dim,ok,j,tag⟩ := s.large kl
  refine ⟨cap,q,d,j,size.trans ((Nat.pow_le_pow_left small 2).trans ?_),by omega,
    bit_weight s.field up s.rank size dim,ok,tag⟩
  rw [← pow_mul,show 1024*t*2=2048*t by omega]

end
end DFA.Revision
