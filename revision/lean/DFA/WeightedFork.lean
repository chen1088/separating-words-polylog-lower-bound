import DFA.WeightedCut

/-!
# Period offsets for a weighted cut

The arithmetic uses the common divisor of the indexed sample,
but the tables index the underlying set H of distinct periods.
-/
namespace DFA.Splitting.Weighted
noncomputable section
open Classical Finset
variable {I : Type} {r p h z : ℕ} {H S B : Finset ℕ} {C : Finset I} {f : I → ℕ}

def jumps (r D i : ℕ) := D*fresh r i

theorem offsets_short (s : Sample r H C f) (hz : z < (2^r)^4) (S : Finset ℕ) :
    Short r (offsets r (base C f) S z) := by
  have pos := s.pos
  refine ⟨fun i => Nat.mul_pos pos (Nat.sub_pos_of_lt (room hz _ _ _)),?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.mul_lt_mul_of_pos_left _ pos
    have a := amount_le hz (base C f) S (i+1)
    have k : (beginAt r+i)^2+amount r (base C f) S z (i+1)<(beginAt r+(i+1))^2 := by
      nlinarith only [a,Nat.zero_le i,Nat.zero_le (beginAt r)]
    omega
  intro u i hi
  have b : beginAt r ≤ 2^(6*r+1) := by
    rw [pow_succ,beginAt]
    have := Nat.one_le_two_pow (n:=6*r)
    omega
  apply (Nat.mul_le_mul (s.bound) ((Nat.sub_le _ _).trans
    (Nat.pow_le_pow_left (add_power b hi) 2))).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

theorem offsets_return (s : Sample r H C f) (hz : z < (2^r)^4)
    (sub : S ⊆ H) (hh : h∈S) :
    Returns (offsets r (base C f) S z) h (2^r*h) := by
  constructor
  · intro i
    apply Nat.ModEq.mul_left
    have t : amount r (base C f) S z (2^r*h+i) = amount r (base C f) S z i := by
      simp only [amount,tag,Nat.mul_add_mod]
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (amount r (base C f) S z i))
    rw [← t,Nat.sub_add_cancel (room hz _ _ _).le,t,Nat.sub_add_cancel (room hz _ _ _).le]
    exact ((add_period r h i).add_left _).pow 2
  have mem := sub hh
  have live := s.env.pos h mem
  have cop : (2^r).Coprime h :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (s.env.rough h mem 2 (by omega) Nat.prime_two)).pow_left _
  let a := beginAt r
  let y := h*a-a
  let j := Nat.chineseRemainder cop (h-1) y
  refine ⟨j.val,Nat.chineseRemainder_lt_mul cop _ _ (Nat.two_pow_pos _).ne' live.ne',?_⟩
  have rem : j.val % (2^r) = h-1 :=
    Eq.trans j.property.1 (Nat.mod_eq_of_lt (by have := s.env.le _ mem; omega))
  have tg : tag r (base C f) S j.val = residual (base C f) h := by
    simp only [tag,rem,Nat.sub_add_cancel live,if_pos hh]
  have add : a+y=h*a := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ live)
  have zero : h ∣ beginAt r+j.val := by
    have e := j.property.2.add_left a
    rw [add] at e
    exact (e.dvd_iff dvd_rfl).mpr (dvd_mul_right _ _)
  apply (residual_iff live _ _).mpr
  apply Nat.dvd_sub (dvd_trans (residual_dvd _ _) (dvd_pow zero (by decide : 2≠0)))
  rw [amount,tg]
  exact dvd_mul_of_dvd_right (dvd_pow dvd_rfl (by decide : 2≠0)) _

theorem offsets_miss (s : Sample r H C f) (hz : z < (2^r)^4)
    (sub : B ⊆ blocksAt r z) (hh : h∈H.filter (meets (base C f) B)) (i : ℕ) :
    ¬h ∣ offsets r (base C f) (H \ H.filter (meets (base C f) B)) z i := by
  obtain ⟨mem,p,hp,d⟩ := mem_filter.mp hh
  obtain ⟨prime,bad⟩ := (mem_filter.mp (sub hp)).2
  have unit : ¬p ∣ tag r (base C f) (H \ H.filter (meets (base C f) B)) i := by
    unfold tag
    dsimp
    split
    · rename_i yes
      intro e
      obtain ⟨inH,out⟩ := mem_sdiff.mp yes
      exact out (mem_filter.mpr ⟨inH,p,hp,e⟩)
    exact prime.not_dvd_one
  intro divides
  have hit := dvd_trans d ((residual_iff (s.env.pos h mem) _ _).mp divides)
  exact no_square prime unit bad ((Nat.modEq_iff_dvd' (room hz _ _ _).le).mpr hit)

lemma progression_short (s : Sample r H C f) (live : 0<p) (small : p≤2^r) :
    Short r (progression (base C f) p) := by
  have pos := s.pos
  refine ⟨fun i => Nat.mul_pos pos (by omega),?_,?_⟩
  · intro i j ij
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ij live) _) pos
  intro u i hi
  have k := Nat.mul_le_mul small hi
  rw [← pow_add] at k
  have b := add_power (by decide : 1≤2^0) k
  apply (Nat.mul_le_mul (s.bound) b).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma auxiliary (s : Sample r H C f) (sub : S⊆H) (mem : h∈H) (hp : p.Prime)
    (div : p ∣ residual (base C f) h) (ok : ∀ k∈S, ¬p ∣ residual (base C f) k) :
    Auxiliary r S h := by
  let D := base C f
  have le := (s.env.large_prime mem hp div).2
  refine ⟨progression D p,progression_short s hp.pos le,
    fun k hk => progression_returns (s.env.pos k (sub hk))
      (hp.coprime_iff_not_dvd.mpr (ok k hk)).symm _,?_⟩
  let w := p^(D.factorization p+1)
  have d : w ∣ h := survives hp (s.env.pos h mem) (s.pos) div
  have a : progression D p 0 = D := by simp [progression]
  refine ⟨w,d,by rw [a]; exact missing hp (s.pos),?_⟩
  intro i
  have m : w ∣ D*(p*i) := by
    rw [← Nat.mul_assoc]
    unfold w
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (Nat.ordProj_dvd _ _) dvd_rfl) _
  rw [a,progression,Nat.mul_add,Nat.mul_one]
  simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr m).add_left D

theorem heavy_returns (s : Sample r H C f) (hh : h∈H.filter (· ∣ base C f)) :
    Returns (jumps r (base C f)) h (2^r*h) := by
  obtain ⟨mem,dv⟩ := mem_filter.mp hh
  have d (i) : h ∣ jumps r (base C f) i := dvd_mul_of_dvd_left dv _
  exact ⟨fun i => (Nat.modEq_zero_iff_dvd.mpr (d _)).trans (Nat.modEq_zero_iff_dvd.mpr (d i)).symm,
    0,Nat.mul_pos (Nat.two_pow_pos _) (s.env.pos _ mem),d 0⟩

theorem other_avoids (s : Sample r H C f) (hh : h∈H \ H.filter (· ∣ base C f)) (i : ℕ) :
    ¬ h ∣ jumps r (base C f) i := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hh
  obtain ⟨p,hp,dp⟩ := remaining (D:=base C f) (s.env.pos _ mem)
    (fun h => out (mem_filter.mpr ⟨mem,h⟩))
  intro d
  have div := (residual_iff (s.env.pos h mem) (base C f) (fresh r i)).mp d
  have e := (Nat.prime_dvd_prime_iff_eq hp (fresh_prime r i)).mp (dvd_trans dp div)
  exact (not_le_of_gt (fresh_large r i)) (e ▸ (s.env.large_prime mem hp dp).2)

theorem multiples_short (s : Sample r H C f) : Short r (jumps r (base C f)) := by
  refine ⟨fun _ => Nat.mul_pos (s.pos) (fresh_prime _ _).pos,fun _ _ l =>
    Nat.mul_lt_mul_of_pos_left (fresh_inc _ l) (s.pos),?_⟩
  intro u i hi
  have cap : fresh r i ≤ 2^(2*(r+u+1)+5) := nth_upper (add_power le_rfl hi)
  apply (Nat.mul_le_mul (s.bound) cap).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)


def side (C : Finset I) (f : I → ℕ) (S : Finset ℕ) := C.filter fun i => f i ∈ S

lemma side_filter (s : Sample r H C f) (P : ℕ → Prop) [DecidablePred P] :
    side C f (H.filter P) = C.filter (fun i => P (f i)) := by
  ext i
  simp only [side,mem_filter]
  exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,s.mem i a,b⟩⟩

lemma side_other (s : Sample r H C f) (S : Finset ℕ) :
    (side C f (H\S)).card + (side C f S).card = C.card := by
  have e : side C f (H\S) = C \ side C f S := by
    ext i
    simp only [side,mem_filter,mem_sdiff]
    exact ⟨fun ⟨a,_,b⟩ => ⟨a,fun h => b h.2⟩,
      fun ⟨a,b⟩ => ⟨a,s.mem i a,fun h => b ⟨a,h⟩⟩⟩
  rw [e]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

lemma side_live (a : 0 < (side C f S).card) : S.Nonempty := by
  obtain ⟨i,b⟩ := card_pos.mp a
  exact ⟨f i,(mem_filter.mp b).2⟩

theorem branch (s : Sample r H C f) :
    Leaf r H ∨ ∃ S T F, Fork r H S T F ∧
      (Leaf r S ∨ 8*(side C f S).card ≤ 7*C.card) ∧
      8*(side C f T).card ≤ 7*C.card := by
  have hn := s.live.card_pos
  by_cases few : 2*(head C f).card < C.card
  · obtain ⟨z,hz,big⟩ := enough s few
    obtain ⟨B,sub,lo,hi⟩ := thin s (fun _ h => (mem_filter.mp h).2.1) big
    let T := H.filter (meets (base C f) B)
    have inc : T ⊆ H := filter_subset _ _
    have eq : side C f T = tags C f B := side_filter s _
    have a := side_other s T
    rw [← eq] at lo hi
    refine .inr ⟨H\T,T,offsets r (base C f) (H\T) z,?_,.inr (by omega),by omega⟩
    refine ⟨side_live (C:=C) (f:=f) (by omega),side_live (C:=C) (f:=f) (by omega),
      by rw [union_comm,union_sdiff_of_subset inc],offsets_short s hz _,
      fun _ h => offsets_return s hz sdiff_subset h,fun _ h => offsets_miss s hz sub h,
      ?_,(card_le_card inc).trans s.env.card⟩
    intro u hu
    obtain ⟨mem,p,hp,d⟩ := mem_filter.mp hu
    refine auxiliary s sdiff_subset mem (mem_filter.mp (sub hp)).2.1 d ?_
    rintro k hk g
    obtain ⟨c,b⟩ := mem_sdiff.mp hk
    exact b (mem_filter.mpr ⟨c,p,hp,g⟩)
  let S := H.filter (· ∣ base C f)
  have inc : S ⊆ H := filter_subset _ _
  have leaf : Leaf r S := ⟨_,s.pos,s.bound,fun _ h => (mem_filter.mp h).2⟩
  by_cases full : S=H
  · exact .inl (full ▸ leaf)
  have eq : side C f S = head C f := side_filter s _
  have a := side_other s S
  rw [← eq] at few
  refine .inr ⟨S,H\S,jumps r (base C f),?_,.inl leaf,by omega⟩
  refine ⟨side_live (C:=C) (f:=f) (by omega),sdiff_nonempty.mpr (fun h => full (Subset.antisymm inc h)),
    union_sdiff_of_subset inc,multiples_short s,fun _ h => heavy_returns s h,
    fun _ h => other_avoids s h,?_,(card_le_card sdiff_subset).trans s.env.card⟩
  intro u hu
  obtain ⟨mem,out⟩ := mem_sdiff.mp hu
  obtain ⟨p,hp,d⟩ := remaining (D:=base C f) (s.env.pos _ mem)
    (fun h => out (mem_filter.mpr ⟨mem,h⟩))
  refine auxiliary s inc mem hp d ?_
  intro k hk
  obtain ⟨c,dv⟩ := mem_filter.mp hk
  have e := (residual_iff (s.env.pos _ c) (base C f) 1).mp (by simpa using dv)
  exact fun g => hp.not_dvd_one (dvd_trans g e)

end
end DFA.Splitting.Weighted
