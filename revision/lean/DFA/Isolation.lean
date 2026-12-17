import DFA.Sampling
import DFA.RowLayout
import DFA.NaturalRead
import DFA.Frames
import DFA.Circuits
import DFA.Products
import DFA.Averages

/-!
# Sampling, circuits, and isolation of a candidate
-/

/-! The two families of samplers with explicit polynomial parameters. -/
namespace DFA.Selector
noncomputable section
open Classical Equiv Perm Sampling NormalWords Rows Alt Ranking
variable {I : Type} {n : I → ℕ} {k q : ℕ}

def draws (k : ℕ) (i : Fin (k+1)) := exponent i.val

theorem natural_sampler (k : ℕ) (base : 10≤k)
    (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k) :
    Sampler (G:=fun i => A (n i)) (fun i => cycles (Fin (n i))) (draws k)
      (k*k) (k*4) (120*k^4) (6*k+1) := by
  have lb (i) : 10≤Fintype.card (Fin (n i)) := by simpa using lo i
  have ub (i) : Fintype.card (Fin (n i))≤k := by simpa using hi i
  constructor
  · intro i
    have sub : Fintype.card (A (n i)) ≤ Fintype.card (Perm (Fin (n i))) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact (sub.trans Frame.one_cost).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (ub i) (ub i)))
  · have : 0 < k := by omega
    positivity
  · intro j
    unfold draws exponent
    omega
  · exact fun i => identity_hit (lb i) (ub i)
  · exact fun i => triple_hit (lb i) (ub i)
  · exact fun i => cycle_diameter.weaken ((ub i).trans (by omega))
  · intro i g ne
    exact (small_conjugators g ne ((by decide : 8≤10).trans (lb i))).weaken
      (Nat.mul_le_mul_right _ (ub i))

lemma triple_fixed (k : ℕ) {E : Type} [Fintype E] [DecidableEq E]
    (z : alternatingGroup E) (hz : z∈cycles E) (j : Fin (k+1)) :
    z^(draws k j)=z := by
  have h : z.val.IsThreeCycle := hz
  apply fixed
  apply Subtype.ext
  rw [Subgroup.coe_pow,← h.orderOf,pow_orderOf_eq_one]
  rfl

def once (_ : Unit) : ℕ := 1

variable {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)]

theorem bounded_sampler (k : ℕ) (pos : 0 < k) (size : ∀ i, Fintype.card (G i)≤k) :
    Sampler (G:=G) (fun _ => Set.univ) once k k k 1 := by
  have wide (i) (z : G i) : powers once k z :=
    ⟨(),by simpa [once] using Frequent.single z (size i)⟩
  refine ⟨fun i => (size i).trans Nat.lt_two_pow_self.le,pos,fun _ => ⟨Nat.zero_lt_one,le_rfl⟩,
    fun i => wide i _,fun i z _ => wide i z,?_,?_⟩
  · intro i z
    exact (Cost.letter (Set.mem_univ z)).weaken pos
  · intro i g ne z
    apply Cost.mono (Cost.weaken (simple_diameter g ne z) (size i))
    rintro _ ⟨x,rfl⟩
    exact ⟨x,(Cost.letter (Set.mem_univ _)).weaken (by decide),rfl⟩

end
end DFA.Selector

/-! Equality at every bottom gate of a common word tree.
The name z can be any word in the original generators. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector Finset
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {a : X → ∀ i, G i} {z : ∀ i, G i} {q k t : ℕ} {P : I → Prop}

def testLength (x k t : ℕ) := leafPrice ((x*2+1)^5) (2*(5*1)+t) t 1 k k k

def testDepth (k q : ℕ) := Nat.clog 2 (2*k*(q+1))

lemma equality_leaves (count : Fintype.card I≤2^q) (pos : 0<k)
    (size : ∀ i, Fintype.card (G i)≤k) (all : Enough (fun _ => Set.univ) a)
    (base : Cost (Set.range a) t z) (test : Atom (Set.range a) t P) :
    ∃ w : List (∀ i, G i), w.length≤2^testDepth k q ∧
      (∀ y∈w, Cost (Set.range a) (testLength (Fintype.card X) k t) y ∧
        ∀ i, P i → y i=z i) ∧ ∀ i, ¬P i → zeros w i := by
  obtain ⟨u,cu,rfl⟩ := test
  let err := fun _ : Unit => u
  let T := fun _ : Unit => z
  have free (x : X) : Cost (Set.range a) 1 (a x) := Cost.letter ⟨x,rfl⟩
  have env := bounded_sampler k pos size
  have fixed : ∀ j ∈ (Set.univ : Set Unit), ∀ i, clean err i →
      ∀ l, (T j i)^once l=T j i := by simp [once]
  have leaf := power_leaf (errLetter a err) once env.size (err_cost free (show ∀ b, Cost (Set.range a) t (err b) from fun _ => cu)) (T:=T) (fun _ _ => base) (fun _ ok => quiet ok)
    (fun _ bad => err_diameter (env.effective all) bad) env.pos
    (fun j => (env.bound j).2) env.hit fixed
  obtain ⟨L,cheap,hit⟩ := leaf () (Set.mem_univ _)
  let s := univ.filter (fun i => ¬clean err i)
  have small : s.card≤2^q := (card_le_univ _).trans count
  obtain ⟨w,n,ok,cov⟩ := covers_static L s (fun i y => y i=1)
    (denominator_pos Unit pos) small (fun i hi => hit i (mem_filter.mp hi).2)
  refine ⟨w,?_,?_,?_⟩
  · rw [n,denominator,Fintype.card_unit,mul_one]
    exact Nat.le_pow_clog (by decide) _
  · intro y hy
    obtain ⟨price,gives⟩ := cheap y (ok _ hy)
    rw [Fintype.card_prod,script_card,Fintype.card_unit,one_mul] at price
    exact ⟨price,fun i hi => gives i (fun _ => hi)⟩
  exact fun i bad => cov i (mem_filter.mpr ⟨mem_univ _,fun c => bad (c ())⟩)

end
end DFA.Uniform

/-! A prescribed word-tree value is available conditionally on
any bounded-depth circuit. The tree is fixed first. Equalities
can refer to any signed word, including its own baseline value. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {z : ∀ i, G i} {q k t e m j d b s : ℕ} {P Q : I → Prop}

def limit (m n b : ℕ) := (2*overhead m)^n*b

lemma limit_ge (m n b : ℕ) : b≤limit m n b :=
  Nat.le_mul_of_pos_left _ (by unfold overhead; positivity)

lemma limit_orig (m n b : ℕ) : overhead m^n*b ≤ limit m n b :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : overhead m≤2*overhead m) _)

def Ready (A : Set (∀ i, G i)) (e m : ℕ) (z : ∀ i, G i) (j b : ℕ) (P : I → Prop) :=
  ∀ v∈tower A e m z j, Partial A P (fun i => ¬P i) (limit m j b) v

theorem Ready.join (h : Ready A e m z j b P) (g : Ready A e m z j b Q) (le : e≤b)
    {v : ∀ i, G i} (hv : v∈tower A e m z (j+1)) :
    Partial A (fun i => P i ∧ Q i) (fun i => ¬(P i ∧ Q i)) (overhead m*limit m j b) v := by
  exact (layer_and h g hv (le.trans (limit_ge _ _ _))).reduce (fun _ x => x)
    (fun _ x => not_and_or.mp x)

lemma Ready.stretch (h : Ready A e m z j b P) (le : e≤b) {v : ∀ i, G i}
    (hv : v∈tower A e m z (j+1)) :
    Partial A P (fun i => ¬P i) (overhead m*limit m j b) v :=
  (h.join h le hv).reduce (fun _ x => ⟨x,x⟩) (fun _ n p => n p.1)

lemma limit_next (m j b : ℕ) : limit m (j+1) b=2*(overhead m*limit m j b) := by
  rw [limit,limit,pow_succ']
  ring

theorem ready_circuit (le : e≤b) (truth : Ready A e m z s b (fun _ => True))
    (eq : ∀ P, Atom A t P → Ready A e m z s b P) (h : Depth (Atom A t) d P) :
    Ready A e m z (s+d) b P := by
  have full (n : ℕ) : Ready A e m z (s+n) b (fun _ => True) := by
    induction n with
    | zero => exact truth
    | succ n ih =>
      intro v hv
      apply (ih.stretch le hv).weaken
      rw [Nat.add_succ,limit_next]; omega
  induction h with
  | atom a => exact eq _ a
  | truth => exact truth
  | @neg P j _ ih =>
    intro v hv
    obtain ⟨w,price,yes,no⟩ := ih.stretch le hv
    obtain ⟨u,c,a,_⟩ := (full j).stretch le hv
    rw [Nat.add_succ,limit_next,two_mul]
    refine ⟨u*w⁻¹,c.mul price.inv,?_,?_⟩
    · intro i hi
      rw [Pi.mul_apply,Pi.inv_apply,no i hi,inv_one,mul_one,a i True.intro]
    intro i hi
    rw [Pi.mul_apply,Pi.inv_apply,yes i (not_not.mp hi),a i True.intro,mul_inv_cancel]
  | both _ _ ih ik =>
    intro v hv
    apply (ih.join ik le hv).weaken
    rw [Nat.add_succ,limit_next]; omega
  | later _ ih =>
    intro v hv
    apply (ih.stretch le hv).weaken
    rw [Nat.add_succ,limit_next]; omega

end
end DFA.Uniform

/-! Keep each independent factor with probability one half.
A single nontrivial factor suffices for at least an even chance
of a nontrivial product. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling
variable {V G : Type} [Group V] [Group G] {A : Set V}

def coin (u v : V) : Law V := Law.mix (1/2) (by norm_num) (by norm_num)
  (Law.point (u*v)) (Law.point v)

def toss (L : Law V) : ℕ → Law V
  | 0 => Law.point 1
  | n+1 => L.bind fun u => (toss L n).bind (coin u)

lemma toss_word (L : Law V) (inList : ∀ u, L.ok u → u∈A)
    (n : ℕ) {w : V} (h : (toss L n).ok w) : Cost A n w := by
  induction n generalizing w with
  | zero =>
    have eq : w=1 := h
    rw [eq]; exact Cost.one _ _
  | succ n ih =>
    obtain ⟨u,p,v,q,f⟩ := h
    rcases f with g|g
    · have e : w=u*v := g
      rw [e,Nat.add_comm]
      exact (Cost.letter (inList _ p)).mul (ih q)
    have e : w=v := g
    rw [e]
    exact (ih q).weaken (Nat.le_succ _)

def chance (π : V →* G) (L : Law V) := L.avg (fun w => bit (π w≠1))

lemma chance_bounds (π : V →* G) (L : Law V) : 0 ≤ chance π L ∧ chance π L ≤ 1 :=
  ⟨L.lower (fun _ _ => bit_nonneg _),L.upper (fun _ _ => bit_le _)⟩

lemma coin_gain (π : V →* G) (u v : V) :
    bit (π v≠1) + (1/2-bit (π v≠1))*bit (π u≠1) ≤ chance π (coin u v) := by
  change _ ≤ (1:ℚ)/2*bit (π (u*v)≠1)+(1-1/2)*bit (π v≠1)
  rw [map_mul]
  by_cases a : π u=1
  · rw [bit_false (not_not.mpr a),a,one_mul]
    linarith
  rw [bit_true a]
  by_cases b : π v=1
  · simp [b,bit,a]
  rw [bit_true b]
  linarith [bit_nonneg (π u * π v≠1)]

lemma toss_gain (π : V →* G) (L : Law V) (n : ℕ) :
    chance π (toss L n)+(1/2-chance π (toss L n))*chance π L ≤ chance π (toss L (n+1)) := by
  let M := toss L n
  change chance π M+(1/2-chance π M)*chance π L ≤
    L.avg (fun u => M.avg (fun v => chance π (coin u v)))
  have e (u : V) : chance π M+(1/2-chance π M)*bit (π u≠1) ≤
      M.avg (fun v => chance π (coin u v)) := by
    have h := M.mono (fun v _ => coin_gain π u v)
    simp only [M.add,mul_comm _ (bit (π u≠1)),M.scale,M.sub,M.fixed] at h
    unfold chance
    rwa [mul_comm (1/2-_)]
  have b := L.mono (fun u _ => e u)
  rw [L.add,L.fixed,L.scale] at b
  exact b

lemma toss_decay (π : V →* G) (L : Law V) (n : ℕ) :
    1-2*chance π (toss L n) ≤ (1-chance π L)^n := by
  induction n with
  | zero => rw [pow_zero]; linarith [(chance_bounds π (toss L 0)).1]
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (chance_bounds π L).2)
    rw [pow_succ']
    linarith only [a,toss_gain π L n]

theorem toss_quarter (π : V →* G) (L : Law V) {n : ℕ} (hi : 1≤n*chance π L) :
    1/4≤chance π (toss L n) := by
  obtain ⟨lo,up⟩ := chance_bounds π L
  have positive := pow_nonneg (sub_nonneg.mpr up) n
  have p := mul_le_mul_of_nonneg_left hi positive
  linarith only [p,geometric_decay lo up n,toss_decay π L n]

end
end DFA.Uniform

/-! Testing the normal core with a small number of short words.
Each refinement adds one generator to the end of one of the tests. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical
variable {X G : Type} [Group G]

def tested (a : X → G) (U : Subgroup G) (s : Finset (List X)) : Subgroup G where
  carrier := {g | ∀ b ∈ s, MulAut.conj (val a b) g ∈ U}
  mul_mem' := by
    intro x y hx hy b hb
    rw [map_mul]
    exact U.mul_mem (hx b hb) (hy b hb)
  one_mem' := by
    intro b _
    rw [map_one]
    exact U.one_mem
  inv_mem' := by
    intro x hx b hb
    rw [map_inv]
    exact U.inv_mem (hx b hb)

lemma tested_le (a : X → G) (U : Subgroup G) (s : Finset (List X)) (e : [] ∈ s) :
    tested a U s ≤ U := by
  intro g hg
  simpa using hg [] e

variable [Fintype G]

lemma refine_test (a : X → G) (U : Subgroup G) (s : Finset (List X))
    (bad : ¬ group a ≤ (tested a U s).normalizer) :
    ∃ b ∈ s, ∃ x : X,
      2*size (tested a U (insert (b++[x]) s)) ≤ size (tested a U s) := by
  have no : ¬ ∀ (x : X) (z : G), z ∈ tested a U s →
      MulAut.conj (a x) z ∈ tested a U s := by
    intro h
    apply bad
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact forwards (h x)
  push_neg at no
  obtain ⟨x,z,hz,miss⟩ := no
  change ¬ ∀ b ∈ s, MulAut.conj (val a b) (MulAut.conj (a x) z) ∈ U at miss
  push_neg at miss
  obtain ⟨b,hb,nb⟩ := miss
  refine ⟨b,hb,x,double ?_ hz ?_⟩
  · exact fun _ hy w hw => hy w (mem_insert_of_mem hw)
  · intro h
    have v := h _ (mem_insert_self (b++[x]) s)
    rw [val_append,val_cons,val_nil,mul_one,map_mul,MulAut.mul_apply] at v
    exact nb v

lemma build_core (a : X → G) (U : Subgroup G) (n : ℕ) (s : Finset (List X)) (l : ℕ)
    (small : size (tested a U s) ≤ 2^n) (short : ∀ b ∈ s, b.length ≤ l) :
    ∃ t : Finset (List X), s ⊆ t ∧ t.card ≤ s.card+n ∧
      (∀ b ∈ t, b.length ≤ l+n) ∧ group a ≤ (tested a U t).normalizer := by
  induction n generalizing l s with
  | zero =>
    refine ⟨s,Finset.Subset.refl s,le_rfl,short,?_⟩
    by_contra no
    obtain ⟨b,_,x,h⟩ := refine_test a U s no
    have p := size_pos (tested a U (insert (b++[x]) s))
    rw [pow_zero] at small
    omega
  | succ n ih =>
    by_cases done : group a ≤ (tested a U s).normalizer
    · exact ⟨s,Finset.Subset.refl s,by omega,fun b hb => (short b hb).trans (by omega),done⟩
    obtain ⟨b,hb,x,h⟩ := refine_test a U s done
    let r := insert (b++[x]) s
    have hsmall : size (tested a U r) ≤ 2^n := by
      rw [pow_succ] at small
      unfold r
      omega
    have hshort (c : List X) (hc : c ∈ r) : c.length ≤ l+1 := by
      rcases mem_insert.mp hc with h'|h'
      · rw [h',List.length_append,List.length_singleton]
        exact Nat.add_le_add_right (short _ hb) 1
      · exact (short _ h').trans (by omega)
    obtain ⟨t,rt,tc,tl,st⟩ := ih r (l+1) hsmall hshort
    have rc : r.card ≤ s.card+1 := card_insert_le _ _
    refine ⟨t,fun _ hb' => rt (mem_insert_of_mem hb'),by omega,?_,st⟩
    exact fun c hc => (tl _ hc).trans (by omega)

theorem short_core (a : X → G) (R : ℕ) (hc : Fintype.card G ≤ 2^R)
    (U : Subgroup G) (w : G) (bad : ¬ normal a w ≤ U) (Z : G) (hz : Z ∈ group a) :
    ∃ t : Finset (List X), t.card ≤ R+1 ∧ (∀ b ∈ t, b.length ≤ R) ∧
      ∀ v : List X, ∃ b ∈ t, MulAut.conj (Z * (val a b * val a v)) w ∉ U := by
  let V := U.comap (MulAut.conj Z).toMonoidHom
  have bad' : ¬ normal a w ≤ V := by
    intro ok
    apply bad
    apply normal_le.mpr
    intro z hz'
    have h := ok (member (w:=w) ((group a).mul_mem ((group a).inv_mem hz) hz'))
    change MulAut.conj Z (MulAut.conj (Z⁻¹*z) w) ∈ U at h
    rw [← MulAut.mul_apply, ← map_mul,mul_inv_cancel_left] at h
    exact h
  obtain ⟨t,ht,ct,sh,hs⟩ := build_core a V R {[]} 0
    ((size_le _).trans hc) (by simp)
  refine ⟨t,by simpa [Nat.add_comm] using ct, by simpa using sh, ?_⟩
  intro v
  by_contra! miss
  have hit : MulAut.conj (val a v) w ∈ tested a V t := by
    intro b hb
    change MulAut.conj Z (MulAut.conj (val a b) (MulAut.conj (val a v) w)) ∈ U
    simpa only [map_mul,MulAut.mul_apply] using miss b hb
  have hw : w ∈ tested a V t :=
    ((Subgroup.mem_normalizer_iff.mp (hs (word_mem a v))) w).mpr hit
  exact bad' ((contained hs hw).trans (tested_le _ _ _ (ht (mem_singleton_self _))))

end
end DFA.NormalWords

/-! A simultaneous distribution of polynomial-length positive words
that moves a prescribed conjugacy class outside any subgroup that misses it. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical

lemma escape_number {p : ℚ} (R : ℕ)
    (le : (rate R:ℚ) ≤ ((R:ℚ)+1)*((rate R:ℚ)*p+7*R)) :
    1/((2*(R+1):ℕ):ℚ) ≤ p := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < ((2*(R+1):ℕ):ℚ))).mpr
  have pos : 0 < (rate R:ℚ) := by unfold rate; positivity
  apply le_of_mul_le_mul_left _ pos
  simp only [rate,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at le ⊢
  linarith only [le,sq_nonneg (R:ℚ),Nat.cast_nonneg (α:=ℚ) R]

variable {X G : Type} [Fintype X] [Group G] [Fintype G]

theorem escape (a : X → G) (R : ℕ) (hc : Fintype.card G ≤ 2^R)
    (U : Subgroup G) (w : G) (bad : ¬ normal a w ≤ U) (Z : G) (hz : Z ∈ group a) :
    1/((2*(R+1):ℕ):ℚ) ≤ (sample X R).avg
      (fun v => bit (MulAut.conj (Z*val a v) w ∉ U)) := by
  let L := sample X R
  let f := fun z : G => bit (MulAut.conj (Z*z) w ∉ U)
  let p := L.avg fun v => f (val a v)
  let g := fun b v : List X => f (val a b * val a v)
  have hp : 0 ≤ p := L.lower fun _ _ => bit_nonneg _
  obtain ⟨t,ct,sh,hits⟩ := short_core a R hc U w bad Z hz
  have cover : 1 ≤ ∑ b ∈ t, L.avg (g b) := by
    rw [← L.sum t g]
    apply L.lower
    intro v _
    obtain ⟨b,hb,h⟩ := hits v
    have eq : g b v = 1 := bit_true h
    exact eq.ge.trans (single_le_sum (f:=fun i => g i v) (fun i _ => bit_nonneg _) hb)
  have charged (b : List X) (hb : b ∈ t) :
      (rate R:ℚ)*L.avg (g b) ≤ (rate R:ℚ)*p + 7*R := by
    have h := short_shift a R hc b f (fun _ => bit_nonneg _) (fun _ => bit_le _)
    change (rate R:ℚ)*(L.avg (g b) - p) ≤ 7*b.length at h
    have length : (b.length:ℚ) ≤ R := by exact_mod_cast sh b hb
    linarith only [h,length]
  apply escape_number R
  change (rate R:ℚ) ≤ ((R:ℚ)+1)*((rate R:ℚ)*p+7*R)
  calc
    _ ≤ (rate R:ℚ) * ∑ b ∈ t, L.avg (g b) := le_mul_of_one_le_right (by positivity) cover
    _ = ∑ b ∈ t, (rate R:ℚ)*L.avg (g b) := mul_sum _ _ _
    _ ≤ ∑ _b ∈ t, ((rate R:ℚ)*p+7*R) := sum_le_sum charged
    _ = (t.card:ℚ)*((rate R:ℚ)*p+7*R) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ct)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg (rate R)) hp) (mul_nonneg (by norm_num) (Nat.cast_nonneg R)))

end
end DFA.NormalWords

/-! The short escape walk supplies a random conjugation making
a commutator nontrivial with inverse-logarithmic probability. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {X G V : Type} [Fintype X] [Group G] [Fintype G] [IsSimpleGroup G]
  [Group V] {r : ℕ}

def unitRate (r : ℕ) : ℚ := 1/((2*(r+1):ℕ):ℚ)

lemma noncommute (a : X → G) (gen : group a=⊤) (nonab : Nonabelian G)
    (size : Fintype.card G≤2^r) (x y : G) (hx : x≠1) (hy : y≠1) :
    unitRate r ≤ (sample X r).avg (fun w =>
      bit (bracket x (val a w*y*(val a w)⁻¹)≠1)) := by
  let U := Subgroup.centralizer ({x} : Set G)
  have eq (g : G) : g∈U ↔ bracket x g=1 := by
    rw [bracket_eq]
    change g∈Subgroup.centralizer ({x} : Set G) ↔ x*g=g*x
    simp [Subgroup.mem_centralizer_iff]
  have no : ¬normal a y≤U := by
    intro le
    obtain ⟨t,ne⟩ := conjugate_noncommuting simple_diameter nonab hx hy
    exact ne ((eq _).mp (le (member (a:=a) (w:=y) (z:=t) (gen.ge (Subgroup.mem_top _)))))
  have hit := escape a r size U y no 1 (group a).one_mem
  simpa only [unitRate,one_mul,MulAut.conj_apply,eq,Ne] using hit

def pairLaw (a : X → V) (r : ℕ) (L : Law V) :=
  L.bind (fun x => L.bind fun y => (sample X r).map
    (fun w => bracket x (val a w*y*(val a w)⁻¹)))

lemma pair_support {a : X → V} {L : Law V} {T : Set V} (inList : ∀ x, L.ok x → x∈T) :
    ∀ x, (pairLaw a r L).ok x → x∈cross (Set.range a) (budget (Fintype.card X) r) T := by
  rintro _ ⟨x,hx,y,hy,w,hw,rfl⟩
  refine ⟨x,inList _ hx,y,inList _ hy,val a w,?_,rfl⟩
  have e := written a (fun i => Cost.letter (Set.mem_range_self i)) w
  rw [mul_one] at e
  exact e.weaken (sample_length hw)

lemma pair_chance (a : X → V) (π : V →* G) (L : Law V)
    (gen : group (π ∘ a)=⊤) (nonab : Nonabelian G) (size : Fintype.card G≤2^r) :
    unitRate r*chance π L*chance π L ≤ chance π (pairLaw a r L) := by
  let k := fun x => bit (π x≠1)
  let f := fun x y => (sample X r).avg (fun w =>
    bit (π (bracket x (val a w*y*(val a w)⁻¹))≠1))
  have h (x y : V) : (unitRate r*k y)*k x ≤ f x y := by
    have lo : 0≤f x y := (sample X r).lower (fun _ _ => bit_nonneg _)
    by_cases hx : π x=1
    · simpa [k,hx,bit] using lo
    by_cases hy : π y=1
    · simpa [k,hy,bit] using lo
    have ok := noncommute _ gen nonab size (π x) (π y) hx hy
    have e (w : List X) : π (val a w) = val (π ∘ a) w := by
      simp [val,MonoidHom.map_list_prod,List.map_map]
    simp only [k,f,bit_true hx,bit_true hy,mul_one,bracket_map,map_mul,map_inv,e]
    exact ok
  have g (x : V) : (unitRate r*chance π L)*k x ≤ L.avg (f x) := by
    have b := L.mono (fun y _ => h x y)
    simp only [mul_comm _ (k x),L.scale] at b
    rw [mul_comm]
    exact b
  have z := L.mono (fun x _ => g x)
  rw [L.scale] at z
  exact z

end
end DFA.Uniform

/-! A law on depth-d word trees. The probability of a nontrivial
root stays at least one quarter, independently of the depth. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords
variable {X G V : Type} [Fintype X] [Group G] [Fintype G] [IsSimpleGroup G]
  [Group V] {r d : ℕ}

def width (r : ℕ) := 32*(r+1)

def trees (a : X → V) (r : ℕ) (z : V) : ℕ → Law V
  | 0 => Law.point z
  | d+1 => toss (pairLaw a r (trees a r z d)) (width r)

lemma trees_support (a : X → V) (z : V) {x : V} (h : (trees a r z d).ok x) :
    x∈tower (Set.range a) (budget (Fintype.card X) r) (width r) z d := by
  induction d generalizing x with
  | zero => exact (show x=z from h)
  | succ d ih =>
    exact toss_word _ (pair_support (fun _ t => ih t)) _ h

lemma width_chance (r : ℕ) {x y : ℚ} (hx : 1/4 ≤ x) (hy : unitRate r*x*x≤y) :
    1≤width r*y := by
  have pos : 0≤unitRate r := by unfold unitRate; positivity
  have b : unitRate r * (1/4)*(1/4) ≤ y :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hx pos) hx (by norm_num)
      (mul_nonneg pos (by linarith))).trans hy
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0≤(width r:ℚ)))
  unfold width unitRate
  push_cast
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem trees_chance (a : X → V) (π : V →* G) {z : V}
    (gen : group (π ∘ a)=⊤) (nonab : Nonabelian G) (size : Fintype.card G≤2^r)
    (nz : π z≠1) (d : ℕ) :
    1/4≤chance π (trees a r z d) := by
  induction d with
  | zero =>
    change (1:ℚ)/4 ≤ bit (π z≠1)
    rw [bit_true nz]
    norm_num
  | succ d ih =>
    exact toss_quarter _ _ (width_chance _ ih (pair_chance a π _ gen nonab size))

end
end DFA.Uniform

/-! Conditional evaluation on a prescribed level of the tower. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {a : X → ∀ i, G i} {z : ∀ i, G i} {q k t e m D : ℕ} {P : I → Prop}

def baseLength (x k t e : ℕ) := t+e+testLength x k t

theorem conditional_tower (count : Fintype.card I≤2^q) (pos : 0<k)
    (size : ∀ i, Fintype.card (G i)≤k) (all : Enough (fun _ => Set.univ) a)
    (base : Cost (Set.range a) t z) (h : Depth (Atom (Set.range a) t) D P) :
    Ready (Set.range a) e m z (testDepth k q+D)
      (baseLength (Fintype.card X) k t e) P := by
  let b := baseLength (Fintype.card X) k t e
  have le : e≤b := by unfold b baseLength; omega
  have fit : t≤b := by unfold b baseLength; omega
  apply ready_circuit le _ _ h
  · intro v hv
    exact ⟨v,(tower_cost (base.weaken fit) le _ _ v hv).weaken (limit_orig _ _ _),
      fun _ _ => rfl,fun _ h => (h True.intro).elim⟩
  intro Q cond v hv
  obtain ⟨w,len,ok,split⟩ := equality_leaves count pos size all base cond
  have exposed := shared_tests (P:=Q) (base.weaken fit) le m _ w len
    (fun x hx => ⟨(ok x hx).1.weaken (by unfold b baseLength; omega),(ok x hx).2⟩) v hv
  exact (exposed.reduce (fun _ x => x) split).weaken (limit_orig _ _ _)

end
end DFA.Uniform

/-! A finite selection of word trees. Their conjugates by a
dictionary generate on every coordinate where the seed survives. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector Finset
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {a : X → ∀ i, G i} {z : ∀ i, G i} {q r d : ℕ}

abbrev Reserve (q : ℕ) := Fin (4*(q+1))
abbrev Forest (a : X → ∀ i, G i) (z : ∀ i, G i) (r d : ℕ) :=
  tower (Set.range a) (budget (Fintype.card X) r) (width r) z d

theorem choose_trees (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (z : ∀ i, G i) (d : ℕ) :
    ∃ B : Reserve q → ∀ i, G i, (∀ j, B j∈Forest a z r d) ∧
      ∀ i, z i≠1 → ∃ j, B j i≠1 := by
  let s : Finset I := univ.filter fun i => z i≠1
  have cap : s.card≤2^q := (card_le_univ _).trans count
  have hit (i : I) (hi : i∈s) :
      (1:ℚ)/(4:ℕ) ≤ (trees a r z d).avg (fun v => bit (v i≠1)) := by
    let π := Pi.evalMonoidHom G i
    have gen : group (π ∘ a)=⊤ := by
      apply top_unique
      intro x _
      change x∈Subgroup.closure (Set.range (atInput a i))
      exact Subgroup.subset_closure (all i (Set.mem_univ x))
    rw [Nat.cast_ofNat]
    exact trees_chance a π gen (nonab i) (size i) (z:=z) (mem_filter.mp hi).2 d
  obtain ⟨w,n,ok,cov⟩ := covers_static (trees a r z d) s (fun i v => v i≠1) (by decide : 0<4) cap hit
  refine ⟨fun j => w.get (Fin.cast n.symm j),fun j =>
    trees_support a z (r:=r) (d:=d) (ok _ (w.get_mem (Fin.cast n.symm j))),?_⟩
  intro i hi
  obtain ⟨v,hv,ne⟩ := cov i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  obtain ⟨j,rfl⟩ := List.get_of_mem hv
  exact ⟨Fin.cast n j,ne⟩

def branches (a : X → ∀ i, G i) (B : Reserve q → ∀ i, G i) (j : X × Reserve q) :=
  a j.1 * B j.2 * (a j.1)⁻¹

omit [Fintype X] [Fintype I] in
lemma branches_diameter (all : Enough (fun _ => Set.univ) a)
    {B : Reserve q → ∀ i, G i} {i : I} (active : ∃ j, B j i≠1) :
    Diameter (Set.range (atInput (branches a B) i)) (Fintype.card (G i)) := by
  obtain ⟨j,nz⟩ := active
  intro y
  apply Cost.mono (simple_diameter _ nz y)
  rintro _ ⟨t,rfl⟩
  obtain ⟨x,rfl⟩ := all i (Set.mem_univ t)
  exact ⟨(x,j),rfl⟩

end
end DFA.Uniform

/-! A dictionary of short words in the tower values and their
conjugates. At each coordinate some word hits the desired target. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {a : X → ∀ i, G i} {q r d : ℕ}

abbrev Trials (r q : ℕ) := Fin (listSize Unit (2^r) q)
abbrev Orchard (X : Type) (q : ℕ) := X × X × Reserve q

def seeds (a : X → ∀ i, G i) (B : X → Reserve q → ∀ i, G i)
    (j : Orchard X q) := branches a (B j.1) j.2

def trialSpan (x r q : ℕ) :=
  walkPrice (x*(x*(4*(q+1)))) (2^r) (2^r) (2^r)

omit [Fintype X] [Fintype I] in
lemma seed_diameter (all : Enough (fun _ => Set.univ) a)
    {B : X → Reserve q → ∀ i, G i} (live : ∀ x i, a x i≠1 → ∃ j, B x j i≠1)
    (i : I) : Diameter (Set.range (atInput (seeds a B) i)) (Fintype.card (G i)) := by
  obtain ⟨z,nz⟩ := exists_ne (1 : G i)
  obtain ⟨x,hx⟩ := all i (Set.mem_univ z)
  have hit := live x i (fun e => nz (hx.symm.trans e))
  intro y
  apply Cost.mono (branches_diameter all hit y)
  rintro _ ⟨j,rfl⟩
  exact ⟨(x,j),rfl⟩

theorem chosen_seeds (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (target : ∀ i, G i) (d : ℕ) :
    ∃ B : X → Reserve q → ∀ i, G i,
      (∀ x j, B x j∈Forest a (a x) r d) ∧
      ∃ W : Trials r q → List (Orchard X q),
        (∀ j, (W j).length ≤ trialSpan (Fintype.card X) r q) ∧
        ∀ i, ∃ j, val (seeds a B) (W j) i=target i := by
  choose B trees live using fun x => choose_trees count size nonab all (a x) d
  have pos := Nat.two_pow_pos r
  have env := bounded_sampler _ pos size
  have diam (i : I) := (seed_diameter all live i).weaken (size i)
  obtain ⟨W,short,_,hit⟩ := power_list (fun i => atInput (seeds a B) i) target once
    count env.size diam pos env.bound (fun i => env.marked i _ (Set.mem_univ _)) []
  refine ⟨B,trees,W,?_,?_⟩
  · intro j
    simpa only [trialSpan,Orchard,Fintype.card_prod,Reserve,Fintype.card_fin,
      List.length_nil,zero_add,one_mul] using short j
  intro i
  obtain ⟨j,ok⟩ := hit i
  exact ⟨j,(evaluate _ _ _).trans ok⟩

end
end DFA.Uniform

/-! Balanced quantifiers for the candidate selection tests. -/
namespace DFA.Selector.Depth
noncomputable section
open Classical Sampling Finset
variable {I X : Type} {input : (I → Prop) → Prop} {P Q : I → Prop} {d n l : ℕ}

lemma iff_at (h : Depth input d P) (e : ∀ i, Q i ↔ P i) : Depth input d Q :=
  (show Q=P from funext (fun i => propext (e i))).symm ▸ h

lemma weaken (h : Depth input d P) (le : d≤n) : Depth input n P := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.later

lemma either (h : Depth input d P) (k : Depth input d Q) :
    Depth input (d+3) (fun i => P i ∨ Q i) :=
  (h.neg.both k.neg).neg.iff_at (by intro i; tauto)

lemma all_on (s : Finset X) (small : s.card≤2^n) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) :
    Depth input (d+n) (fun i => ∀ x∈s, f x i) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at small
    by_cases u : s.Nonempty
    · obtain ⟨x,hx⟩ := u
      apply (h x hx).iff_at
      intro i
      exact ⟨fun ok => ok x hx,fun ok y hy => (card_le_one_iff.mp small hx hy) ▸ ok⟩
    · rw [not_nonempty_iff_eq_empty.mp u]
      exact (truth.weaken (Nat.zero_le _)).iff_at (by simp)
  | succ n ih =>
    obtain ⟨r,le,a,b⟩ := halve s small
    have left := ih r a (fun x hx => h x (le hx))
    have right := ih _ b (fun x hx => h x (sdiff_subset hx))
    apply (left.both right).iff_at
    intro i
    constructor
    · exact fun ok => ⟨fun x hx => ok x (le hx),fun x hx => ok x (sdiff_subset hx)⟩
    · rintro ⟨u,v⟩ x hx
      by_cases m : x∈r
      · exact u x m
      exact v x (mem_sdiff.mpr ⟨hx,m⟩)

lemma any_on (s : Finset X) (small : s.card≤2^n) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) :
    Depth input (d+n+2) (fun i => ∃ x∈s, f x i) := by
  have a := (all_on s small (f:=fun x i => ¬ f x i) (fun x hx => (h x hx).neg)).neg
  rw [show d+n+2=d+1+n+1 by omega]
  apply a.iff_at
  intro i
  simp

lemma every [Fintype X] (small : Fintype.card X≤2^n) {f : X → I → Prop}
    (h : ∀ x, Depth input d (f x)) : Depth input (d+n) (fun i => ∀ x, f x i) :=
  (all_on univ (card_univ.trans_le small) (fun x _ => h x)).iff_at (by simp)

lemma some_of [Fintype X] (small : Fintype.card X≤2^n) {f : X → I → Prop}
    (h : ∀ x, Depth input d (f x)) : Depth input (d+n+2) (fun i => ∃ x, f x i) :=
  (any_on univ (card_univ.trans_le small) (fun x _ => h x)).iff_at (by simp)

end
end DFA.Selector.Depth
