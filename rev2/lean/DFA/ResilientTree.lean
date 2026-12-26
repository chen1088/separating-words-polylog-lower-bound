import DFA.PeriodMass

/-!
# A period tree allowing divisors at a bounded number of steps

Each child keeps its own periods and all keys lying strictly below
some present key. After a return followed by a miss of the same test,
the surviving keys all lie below keys from before the return.
This observation lets us charge a whole string of repeated tests
without counting paths.
-/
namespace DFA.Splitting.Resilient
noncomputable section
open Classical Finset

inductive Tree (r : ℕ) : Finset Key → ℕ → Prop
  | leaf {P d} (h : Leaf r (P.image Prod.fst)) : Tree r P d
  | fork {P H S T F d} (sub : P.image Prod.fst ⊆ H) (f : Fork r H S T F)
      (left : Tree r (go P S) d) (right : Tree r (go P T) d) : Tree r P (d+1)

variable {P Q : Finset Key} {H S T : Finset ℕ} {r d E i j M : ℕ} {F : ℕ → ℕ}

lemma ordinary (v : Valid r E P) (cut : 8*mass E (keep P S)≤7*mass E P) :
    mass E (go P S)*16 ≤ mass E P * 15 := by
  have a : mass E (go P S) ≤ mass E (keep P S) + mass E (lower P) := by
    exact (Nat.le_add_right _ _).trans_eq sum_union_inter
  have x : 16*mass E (lower P) ≤ mass E P :=
    (Nat.mul_le_mul_right _ (show 2^4≤2^(E+6) from Nat.pow_le_pow_right (by decide)
      (by omega))).trans v.discount
  omega

def follow (P : Finset Key) (S : Finset ℕ) : ℕ → Finset Key
  | 0 => P
  | i+1 => go (follow P S i) S

lemma follow_sub (i : ℕ) : follow P S i ⊆ P := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => exact inside.trans ih

lemma return_miss (dis : Disjoint S T) (i : ℕ) :
    go (follow P S (i+1)) T ⊆ lower P := by
  intro a ha
  obtain ⟨mem,h⟩ := goes.mp ha
  refine mem_filter.mpr ⟨follow_sub _ mem,?_⟩
  rcases h with m|⟨b,hb,l⟩
  · rcases (goes.mp mem).2 with g|⟨b,hb,l⟩
    · exact (disjoint_left.mp dis g m).elim
    exact ⟨b,follow_sub i hb,l⟩
  exact ⟨b,follow_sub _ hb,l⟩

lemma drop_rank (v : Valid r E P) (dv : ∀ h∈S, h∣M)
    {a : Key} (mem : a∈follow P S i) (out : ¬a.1 ∣ M) : a.2+i ≤ E := by
  induction i generalizing a with
  | zero => exact v.bound _ mem
  | succ i ih =>
    rcases (goes.mp mem).2 with hit|⟨b,hb,w,l⟩
    · exact (out (dv _ hit)).elim
    have := ih hb (fun g => out (dvd_trans w g))
    omega

lemma follows_leaf (v : Valid r E P) (h : Leaf r S) :
    Leaf r ((follow P S (E+1)).image Prod.fst) := by
  obtain ⟨u,pos,cap,dv⟩ := h
  refine ⟨u,pos,cap,?_⟩
  intro _ mem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
  by_contra out
  have := drop_rank v dv ha out
  omega

def fits (E : ℕ) (P : Finset Key) (d : ℕ) : Prop :=
  mass E P * 16^(E+1) * 15^d < 16^d

lemma slack (v : Valid r E P) (ne : P.Nonempty) (h : fits E P d) : E+1≤d := by
  have pos := v.positive ne
  have l := Nat.le_mul_of_pos_left (16^(E+1)) pos
  have a : 16^(E+1) < 16^d :=
    (l.trans (Nat.le_mul_of_pos_right _ (show 0<15^d by positivity))).trans_lt h
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp a |>.le

lemma debit (h : fits E P (i+j)) (pay : mass E Q*16^i ≤ mass E P*15^i) : fits E Q j := by
  unfold fits at *
  rw [pow_add 15 i j,pow_add 16 i j] at h
  apply lt_of_mul_lt_mul_left (a:=16^i) _ (Nat.zero_le _)
  apply lt_of_le_of_lt _ h
  calc
    _ = mass E Q*16^i*(16^(E+1)*15^j) := by ring
    _ ≤ mass E P*15^i*(16^(E+1)*15^j) := Nat.mul_le_mul_right _ pay
    _ = _ := by ring

lemma pay_right (v : Valid r E P) (dis : Disjoint S T)
    (cut : 8*mass E (keep P T)≤7*mass E P) (le : i ≤ E) :
    mass E (go (follow P S i) T)*16^(i+1) ≤ mass E P*15^(i+1) := by
  cases i with
  | zero => exact ordinary v cut
  | succ i =>
    have bound : 16^(i+1+1) ≤ 2^(E+6)*15^(i+1+1) := by
      apply (Nat.pow_le_pow_left (show 16≤2*15 by decide) _).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    apply (Nat.mul_le_mul (mono (return_miss dis i)) bound).trans
    rw [← mul_assoc,mul_comm _ (2^_)]
    exact Nat.mul_le_mul_right _ v.discount

lemma frequent (v : Valid r E P) (h : fits E P d) (le : E+1≤d)
    (fork : Fork r (P.image Prod.fst) S T F) (leaf : Leaf r S)
    (cut : 8*mass E (keep P T)≤7*mass E P)
    (recall : ∀ j<d, ∀ Q⊆P, fits E Q j → Tree r Q j) :
    Tree r P d := by
  suffices u : ∀ n i, i+n=E+1 → Tree r (follow P S i) (d-i) from
    u (E+1) 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro i e
    rw [show i=E+1 by omega]
    exact .leaf (follows_leaf v leaf)
  | succ n ih =>
    intro i e
    rw [show d-i=d-(i+1)+1 by omega]
    refine .fork (image_mono _ (follow_sub i)) fork (ih (i+1) (by omega)) ?_
    apply recall _ (by omega) _ (inside.trans (follow_sub i))
    apply debit (i:=i+1) _ (pay_right v fork.disjoint cut (by omega))
    rwa [Nat.add_sub_of_le (by omega)]

theorem build (v : Valid r E P) (h : fits E P d) : Tree r P d := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases ne : P.Nonempty
    · have le := slack v ne h
      rcases cut v ne with all|⟨S,T,F,f,left,right⟩
      · exact .leaf all
      rcases left with leaf|small
      · exact frequent v h le f leaf right fun j lt _ sub => ih j lt (v.sub sub)
      cases d with
      | zero => omega
      | succ d =>
        rw [Nat.add_comm d 1] at h
        exact .fork Subset.rfl f
          (ih _ (Nat.lt_succ_self _) (v.sub inside) (debit h (ordinary v small)))
          (ih _ (Nat.lt_succ_self _) (v.sub inside) (debit h (ordinary v right)))
    exact .leaf ⟨1,by decide,Nat.one_le_two_pow,by simp [not_nonempty_iff_eq_empty.mp ne]⟩


def allowance (r E : ℕ) := 3*r+1+E+(2*E+8)*E

lemma initial (v : Valid r E P) : mass E P ≤ 2^allowance r E := by
  have sub : P ⊆ range (2^r+1) ×ˢ range (E+1) := fun a ha =>
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (v.le _ ha)),
      mem_range.mpr (Nat.lt_succ_of_le (v.bound _ ha))⟩
  have cap : P.card ≤ 2^(r+1)*2^E := by
    apply (card_le_card sub).trans
    rw [card_product,card_range,card_range,pow_succ]
    exact Nat.mul_le_mul (by have := Nat.one_le_two_pow (n:=r); omega) Nat.lt_two_pow_self
  have each (a) (ha : a∈P) : wt E a ≤ (2^r)^2*2^((2*E+8)*E) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (v.le _ ha) _)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (v.bound _ ha)))
  apply (sum_le_card_nsmul _ _ _ each).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ cap).trans
  rw [← pow_add,← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by unfold allowance; congr 1; ring)

def depth (r E : ℕ) := 16*(allowance r E+4*(E+1)+1)

theorem tree (v : Valid r E P) : Tree r P (depth r E) := by
  apply build v
  let n := allowance r E+4*(E+1)+1
  have lo : mass E P * 16^(E+1) < 2^n := by
    apply (Nat.mul_le_mul_right _ (initial v)).trans_lt
    rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  unfold fits depth
  rw [pow_mul,pow_mul 16 16]
  apply (Nat.mul_lt_mul_of_pos_right lo (by positivity)).trans_le
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

end
end DFA.Splitting.Resilient
