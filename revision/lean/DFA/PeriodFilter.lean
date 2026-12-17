import DFA.PeriodicCases

/-!
# Eliminating larger models by folding the offsets

For each k missed by the required period h, replace each offset by its
residue modulo k. The resulting word has value one on every model of
rank at most that of the target, since its input now has period k.
The quotient of the original and folded words vanishes on every
k-periodic input in every group, regardless of rank.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Inverting Selector

variable {G : Type} {R h k D r E b : ℕ} {i j : Index D}

def fold (R k : ℕ) (x : Window R) := clip R (x.val%k)
def replay (v : Window R → G) (k t : ℕ) := report v (t%k)

lemma fold_sample (v : Window R → G) (k : ℕ) :
    v ∘ fold R k = sample R (replay v k) := rfl

lemma replay_period (v : Window R → G) (k : ℕ) : Repeats (replay v k) k := by
  funext t
  simp [turn,replay,Nat.add_mod_left]

lemma unchanged {a : ℕ → G} (p : Repeats a k) (pos : 0<k) (small : k≤R) :
    (sample R a) ∘ fold R k=sample R a := by
  funext x
  change report (sample R a) (x.val%k) = a x.val
  rw [report_at (by have := Nat.mod_lt x.val pos; omega)]
  exact p.mod _

lemma folded_misses (v : Window R → G) (pos : 0<k) (small : k≤R)
    (le : h≤R) (no : ¬ h∣k) : ¬periodTest h (v ∘ fold R k) := by
  rw [fold_sample]
  obtain ⟨d,dv,p⟩ := (replay_period v k).min pos
  rw [period_iff p ((Nat.le_of_dvd pos dv).trans small) le]
  rintro rfl
  exact no dv

lemma mapped_period {v : Window R → G} {H : Type} {f : G → H} (inj : Injective f) :
    periodTest h (f ∘ v) ↔ periodTest h v := by simp [periodTest,report,inj.eq_iff]

def forbidden (D R h : ℕ) : Ban D (Window R) :=
  fun j v => ∃ k, 0<k ∧ k≤R ∧ ¬h∣k ∧
    ∃ a : ℕ → Model j, Repeats a k ∧ v=sample R a

variable {c : Candidate i (Window R) E} {P : (Window R → Model i) → Prop}

lemma miss_value (test : ∀ a, P a → periodTest h a)
    {n : monolith (Model i)} {w : Signed (Window R)}
    (here : ∀ a, c.attached a → eval a w=if P a then n.val else 1)
    (off : ∀ j v, c.ban j v → eval v w=1)
    (le : rank (Model j) ≤ rank (Model i)) (v : Window R → Model j)
    (miss : ¬periodTest h v) : eval v w=1 := by
  by_cases b : c.ban j v
  · exact off _ _ b
  obtain ⟨e,hv⟩ : ∃ e : Model i ≃* Model j, e ∘ c.2.val=v ∘ c.1 :=
    of_not_not fun k => b ⟨le,k⟩
  have eq := unique ⟨e⟩
  subst j
  have a : c.attached (e.symm ∘ v) := by
    funext x
    change e.symm ((v ∘ c.1) x)=_
    rw [←hv,comp_apply,MulEquiv.symm_apply_apply]
  have no : ¬P (e.symm ∘ v) :=
    fun ok => miss ((mapped_period e.symm.injective).mp (test _ ok))
  have z := here _ a
  rw [if_neg no] at z
  apply e.symm.injective
  rw [map_one]
  exact (Stream.map_signed e.symm v w).symm.trans z

def blocksPeriod (D R h k : ℕ) : Ban D (Window R) :=
  fun j v => 0<k ∧ ¬h∣k ∧ ∃ a : ℕ → Model j, Repeats a k ∧ v=sample R a

lemma fold_once (base : Gate i c.attached P c.ban b)
    (test : ∀ a, P a → periodTest h a) (le : h≤R) (x : Fin (R+1)) :
    Gate i c.attached P (fun j v => c.ban j v ∨ blocksPeriod D R h x.val j v) (b+1) := by
  by_cases valid : 0 < x.val ∧ ¬ h∣x.val
  · have small : x.val≤R := Nat.lt_succ_iff.mp x.isLt
    intro n
    obtain ⟨w,l,g,q⟩ := base n
    let u := w++inverse (relabel (fold R x.val) w)
    have good (j : Index D) (b : rank (Model j)≤rank (Model i)) (v : Window R → Model j) :
        eval v u=eval v w := by
      have e := miss_value (c:=c) (n:=n) test g q b _
        (folded_misses v valid.1 small le valid.2)
      unfold u
      rw [eval_append,eval_inverse,eval_name,e,inv_one,mul_one]
    refine ⟨u,?_,fun a ha => (good i le_rfl a).trans (g a ha),?_⟩
    · rw [pow_succ]
      simp only [u,List.length_append,inv_len,name_len]
      omega
    intro j v hv
    rcases hv with out|⟨pos,_,a,p,rfl⟩
    · exact (good j out.1 v).trans (q j v out)
    unfold u
    rw [eval_append,eval_inverse,eval_name,unchanged p pos small,mul_inv_cancel]
  apply base.change (Nat.le_succ _)
  rintro j v (z|⟨p,q,_⟩)
  · exact z
  exact (valid ⟨p,q⟩).elim

theorem protect (active : Active (Model i)) (cap : D.factorial≤2^E)
    (base : Gate i c.attached P c.ban b) (test : ∀ a, P a → periodTest h a)
    (le : h≤R) (size : R≤2^r) :
    Gate i c.attached P (fun j v => c.ban j v ∨ forbidden D R h j v) (b+1+7*(r+1)+E) := by
  apply join_all active cap _ (base.change (Nat.le_succ _) (fun _ _ t => False.elim t))
    (fold_once base test le) (plus_card size)
  rintro j v (z|⟨k,p,l,no,rest⟩)
  · exact ⟨0,.inl z⟩
  exact ⟨⟨k,Nat.lt_succ_of_le l⟩,.inr ⟨p,no,rest⟩⟩

end
end DFA.Deep
