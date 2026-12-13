import DFA.Costs
import DFA.Windows
import DFA.Coordinates
import DFA.NaturalInverse
import DFA.OpenDictionary

/-!
# Mixed identities and positive inverses for the bounded family
-/

/-! Place a constant at the beginning or end of an m-step block.
At any projection with g^m=1, the output is a conjugated or an
unconjugated constant, respectively. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling
variable {V H K : Type} [Group V] [Group H] [Group K]
  {u z y : H} {S : Set V} {φ : V →* H} {n m l : ℕ}

def between (g : K) (f : V →* K) (w : List V) :=
  (w.map (fun a => g*f a)).prod

lemma between_append (g : K) (f : V →* K) (w v : List V) :
    between g f (w++v) = between g f w * between g f v := by
  simp [between]

lemma between_fill (g : K) (f : V →* K) (n : ℕ) :
    between g f (List.replicate n 1)=g^n := by
  simp [between]

def Timed (S : Set V) (φ : V →* H) (u : H) (m n : ℕ) (z : H) :=
  ∃ w : List V, w.length=n*m ∧ (∀ t∈w, Cost S 1 t) ∧
    ∀ (K : Type) [Group K] (π : H →* K), (π u)^m=1 →
      between (π u) (π.comp φ) w=π z

lemma Timed.mul (a : Timed S φ u m n z) (b : Timed S φ u m l y) :
    Timed S φ u m (n+l) (z*y) := by
  obtain ⟨w,len,h,e⟩ := a
  obtain ⟨v,le,k,d⟩ := b
  refine ⟨w++v,by rw [List.length_append,len,le,Nat.add_mul],?_,?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (h t) (k t)
  intro K _ π hπ
  rw [between_append,e K π hπ,d K π hπ,map_mul]

lemma Timed.one : Timed S φ u m n 1 := by
  refine ⟨List.replicate (n*m) 1,List.length_replicate,?_,?_⟩
  · intro t ht
    rw [(List.mem_replicate.mp ht).2]
    exact Cost.one _ _
  intro K _ π hπ
  rw [between_fill,Nat.mul_comm,pow_mul,hπ,one_pow,map_one]

lemma Timed.more (a : Timed S φ u m n z) (le : n≤l) : Timed S φ u m l z := by
  have b := a.mul (Timed.one (n:=l-n))
  rwa [Nat.add_sub_of_le le,mul_one] at b

lemma Timed.place {v : V} (cost : Cost S 1 v) (pos : 0<m)
    (h : z=φ v ∨ z=u*φ v*u⁻¹) : Timed S φ u m 1 z := by
  let w := List.replicate (m-1) (1 : V)
  have len : w.length=m-1 := List.length_replicate
  have ok (t) (ht : t∈w) : Cost S 1 t := by
    rw [(List.mem_replicate.mp ht).2]
    exact Cost.one _ _
  rcases h with rfl|rfl
  · refine ⟨w++[v],by simp [len,Nat.sub_add_cancel pos],?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact ok t h
      rwa [List.mem_singleton.mp h]
    intro K _ π hπ
    rw [between_append,between_fill]
    simp only [between,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one, MonoidHom.comp_apply]
    rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel pos,hπ,one_mul]
  refine ⟨v::w,by simp [len,Nat.sub_add_cancel pos],?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with h|h
    · rwa [h]
    exact ok t h
  intro K _ π hπ
  have e : (π u)^(m-1)=(π u)⁻¹ := by
    apply mul_right_cancel (b:=π u)
    rw [←pow_succ,Nat.sub_add_cancel pos,hπ,inv_mul_cancel]
  change (π u * π (φ v)) * between (π u) (π.comp φ) w = _
  rw [between_fill,e,map_mul,map_mul,map_inv]

end
end DFA.Uniform

/-! Schedule a signed word in plain and conjugated letters.
Trailing identity constants accommodate any common longer length. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling Inverting NormalWords Selector
variable {V H X : Type} [Group V] [Group H]
  {u z : H} {A : X → V} {S : Set V} {φ : V →* H} {n m l : ℕ}

def dual (A : X → V) (φ : V →* H) (u : H) (j : X × Bool) :=
  if j.2 then u*φ (A j.1)*u⁻¹ else φ (A j.1)

lemma Timed.of_cost (a : Cost (Set.range (dual A φ u)) n z) (pos : 0<m) :
    Timed (Set.range A) φ u m n z := by
  obtain ⟨w,len,rfl⟩ := spell a
  apply Timed.more _ len
  clear len a
  induction w with
  | nil => exact Timed.one
  | cons j w ih =>
    rw [List.length_cons,Nat.add_comm,val_cons]
    apply Timed.mul _ ih
    rcases j with ⟨⟨x,b⟩,c⟩
    have letter : Cost (Set.range A) 1 (A x) := Cost.letter ⟨x,rfl⟩
    cases c
    · apply Timed.place letter pos
      cases b <;> simp [dual,signs]
    apply Timed.place letter.inv pos
    cases b <;> simp [dual,signs,mul_assoc]

def atSlot (w : List V) (i : ℕ) := (w[i]?).getD 1

lemma atSlot_all (w : List V) : (List.range w.length).map (atSlot w)=w := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [atSlot,List.getElem?_eq_getElem h]

lemma Timed.layout (a : Timed S φ u m n z) (le : n*m≤l) :
    ∃ c : ℕ → V, (∀ i, Cost S 1 (c i)) ∧
      ∀ (K : Type) [Group K] (π : H →* K), (π u)^m=1 →
        Mixed.evaluate (π u) (fun i => π (φ (c i))) l=π z*(π u)^l := by
  obtain ⟨w,e,hw,p⟩ := a
  let v := w ++ List.replicate (l-w.length) 1
  have len : v.length=l := by simp [v,e,Nat.add_sub_of_le le]
  refine ⟨atSlot v,?_,?_⟩
  · intro i
    by_cases h : i<v.length
    · simp only [atSlot,List.getElem?_eq_getElem h,Option.getD_some]
      have mem := List.getElem_mem h
      rcases List.mem_append.mp mem with g|g
      · exact hw _ g
      rw [(List.mem_replicate.mp g).2]
      exact Cost.one _ _
    simp only [atSlot,List.getElem?_eq_none (Nat.le_of_not_lt h),Option.getD_none]
    exact Cost.one _ _
  intro K _ π hπ
  have fix : (π u)^w.length=1 := by rw [e,Nat.mul_comm,pow_mul,hπ,one_pow]
  have eq : (π u)^(l-w.length)=(π u)^l := by
    have g := pow_add (π u) w.length (l-w.length)
    rw [Nat.add_sub_of_le (e.trans_le le),fix,one_mul] at g
    exact g.symm
  have h : Mixed.evaluate (π u) (fun i => π (φ (atSlot v i))) l =
      between (π u) (π.comp φ) v := by
    have g := congrArg (between (π u) (π.comp φ)) (atSlot_all v)
    rw [len] at g
    simpa only [between,List.map_map,Function.comp_def,MonoidHom.comp_apply,
      Mixed.evaluate] using g
  rw [h,between_append,between_fill,eq,p K π hπ]

end
end DFA.Uniform

/-! A single signed formula for the unknown g at all pairs (i,g).
The letters are the dictionary and its conjugate under g. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

abbrev Nearby (G : I → Type) (j : Σ i, G i) := G j.1

def copy (G : I → Type) [∀ i, Group (G i)] : (∀ i, G i) →* (∀ j, Nearby G j) where
  toFun w j := w j.1
  map_one' := rfl
  map_mul' _ _ := rfl

def argument (G : I → Type) (j : Σ i, G i) : Nearby G j := j.2

def readCost (c : ℕ) := readFee 0 c (c+2)

omit [∀ i, IsSimpleGroup (G i)] in
lemma Context.more {e : ℕ} (ctx : Context A r c) (le : c≤e) : Context A r e where
  width := ctx.width.mono le
  size := ctx.size
  nonab := ctx.nonab
  all := ctx.all

omit [∀ i, IsSimpleGroup (G i)] in
lemma Context.probe (ctx : Context A r c) :
    Context (dual A (copy G) (argument G)) r (c+2) where
  width := by
    rw [Fintype.card_prod,Fintype.card_bool]
    exact ctx.width.right 2
  size j := ctx.size j.1
  nonab j := ctx.nonab j.1
  all j g _ := by
    obtain ⟨x,h⟩ := ctx.all j.1 (Set.mem_univ g)
    exact ⟨(x,false),h⟩

theorem Context.recover (ctx : Context A r c) :
    Cheap (dual A (copy G) (argument G)) r (readCost c) (argument G) := by
  apply ctx.probe.read ctx.width (y:=fun x => copy G (A x))
  · intro j g _
    exact ctx.all j.1 (Set.mem_univ g)
  · exact fun x => Cheap.letter (x,false)
  · exact fun x => Cheap.letter (x,true)

end
end DFA.Uniform

/-! Mixed identities by exponent guess, independent of group
isomorphism types. The coefficients are single letters with signs
or identities before the final exponent selection. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

lemma Kills.reduce {H : Type} [Group H] {m : ℕ} (kill : Kills H m)
    (g : H) (l : ℕ) : g^(l%m)=g^l := by
  conv => rhs; rw [← Nat.mod_add_div l m,pow_add,pow_mul,kill,one_pow,mul_one]

def clockSpan (r c : ℕ) := allowance r (readCost c)*2^r*2^r

theorem Context.on_guess (ctx : Context A r c) (j : Guess r) :
    ∃ w : ℕ → ∀ i, G i, (∀ l, Cost (Set.range A) 1 (w l)) ∧
      ∀ i, Kills (G i) (multiple j) → ∀ g : G i,
        Mixed.evaluate g (fun l => w l i) (clockSpan r c+1)=1 := by
  let L := clockSpan r c+1
  let m := multiple j
  have pos : 0<m := Nat.succ_pos _
  have le : m≤2^r := j.isLt
  have short := (ctx.recover.cost.inv.pow (L%m))
  have length : allowance r (readCost c)*(L%m)*m≤L :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.mod_lt _ pos).le.trans le)) le).trans
      (Nat.le_succ _)
  obtain ⟨w,ok,h⟩ := (Timed.of_cost short pos).layout length
  refine ⟨w,ok,?_⟩
  intro i kil g
  let π := Pi.evalMonoidHom (Nearby G) ⟨i,g⟩
  have eq := h (G i) π (kil g)
  rw [map_pow,map_inv] at eq
  change Mixed.evaluate g (fun l => w l i) L=(g⁻¹)^(L%m)*g^L at eq
  rwa [kil.reduce,inv_pow,inv_mul_cancel] at eq

end
end DFA.Uniform

/-! One common recipe for a family of nonabelian simple groups.
The same signed words supply its constants on all inputs. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Inverting

def coeffFee (c : ℕ) := 1+(2+charge c (c+3))

theorem Context.recipe (ctx : Context A r c) :
    ∃ C : Recipe X, (∀ j, (C j).length≤allowance r (coeffFee c)) ∧
      ∀ i, Valid (atInput A i) C (clockSpan r c) := by
  obtain ⟨m,ok,sh⟩ := ctx.exponent
  choose w len hz using ctx.on_guess
  have cost (l : ℕ) : Cheap A r (coeffFee c) (fun i => w (m i) l i) := by
    apply ctx.branch (guess_count r) m (fun j => w j l) sh _ (fun _ => rfl)
    exact fun j => Cheap.of_cost (len j l) ((Upper.const 1).mono (by decide))
  choose C bound eq using fun l => spell (cost l).cost
  refine ⟨C,bound,?_⟩
  intro i g
  have e : (fun l => val (signs (atInput A i)) (C l))=(fun l => w (m i) l i) := by
    funext l
    rw [← evaluate_signs,eq]
  rw [e]
  exact hz _ i (ok i) g

end
end DFA.Uniform

/-! Signed names are cheaper than the equal-length positive inverse
tuple. Bounding the two separately keeps the degree dependence visible. -/
namespace DFA.Bounds
noncomputable section
open Sampling Selector Recognition
variable {x k y f q r s d : ℕ}

lemma natural_fee (sx : x≤2^r) (sk : k≤2^r) (sq : q≤2^r) (sd : d≤2^s)
    (eq : y=x+listSize (Fin (k+1)) (120*k^4) (q+k*k)) :
    naturalLabel y k q (Recognition.levels y k) * dictPrice x (6*k+1) d (120*k^4) (k*k) ≤
      2^(27000*(r+1)^2+330*s) := by
  have a := Upper.initial sx
  have b := Upper.initial sk
  have c := Upper.initial sq
  subst y
  have u := natural_alphabet a b c
  have label := upper_label u b c
  have tail := upper_tail u b a (Upper.initial sd)
  apply (Nat.mul_le_mul label.out ((Nat.le_add_left _ _).trans tail.out)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2)]

end
end DFA.Bounds

/-! A two-parameter bound for nested powers. -/
namespace DFA.Bounds
noncomputable section
open Sampling Selector NormalWords Inverting
variable {x k y f q r s d a b l z : ℕ}

lemma both_levels (h : Upper s a x) (len : Upper r b l) (tail : Upper s d z) :
    x^Nat.clog 2 l * z ≤ 2^((a*b+d)*(s+1)*(r+1)) := by
  rw [Nat.add_mul,Nat.add_mul,pow_add]
  apply Nat.mul_le_mul
  · apply (Nat.pow_le_pow_left h.out _).trans
    rw [← pow_mul,mul_right_comm a b,mul_assoc (a*(s+1)) b]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ len.clog)
  exact tail.out.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end
end DFA.Bounds

/-! Model-independent positive inverses. Both the alphabet and
log₂(number of inputs) can be as large as the order ceiling. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Inverting

lemma factor_price (r : ℕ) : Upper (scale r) 6200
    (mergeFactor (clockSpan r 8) (allowance r (coeffFee 8))) := by
  have v : Upper (scale r) 1 (2^r) := raise (Upper.initial le_rfl)
  have h : Upper (scale r) 2000 (clockSpan r 8) :=
    (((fee r (readCost 8)).mul v).mul v).mono (by decide)
  have k := (fee r (coeffFee 8)).mono (show coeffFee 8≤2000 by decide)
  have f := h.plus.mul k
  exact (((h.plus.mul (f.add f)).add ((h.pow 2).add (h.times 2))).plus).mono (by decide)

def inversePrice (r : ℕ) := 2^(40000*(scale r+1)*(r+1))

lemma inverse_bound {x : ℕ} (sx : x≤2^r) :
    expansionPrice (x+listSize Unit (2^r) (2^r+2^r)) (clockSpan r 8)
      (allowance r (coeffFee 8)) 1 (2^r) (2^r) (2^r) (listSize Unit (2^r) (2^r))
      (dictPrice x 1 (2^r) (2^r) (2^r)) ≤ inversePrice r := by
  have u := Upper.initial sx
  have v : Upper r 1 (2^r) := Upper.initial le_rfl
  have tail := raise (short_tail (short_alphabet u v v) v u)
  have l := both_levels (factor_price r) (short_list v v) tail
  exact l.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem positive_inverse [Nonempty X] (a : ∀ i, X → G i)
    (gen : ∀ i, Subgroup.closure (Set.range (a i))=⊤)
    (sx : Fintype.card X≤2^r) (count : Fintype.card I≤2^(2^r))
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i)) :
    ∃ l ≤ inversePrice r, ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (a i) P := by
  have env := bounded_sampler _ (Nat.two_pow_pos r) size
  obtain ⟨D,orig,bd,has⟩ := env.enlarge count a
    (fun i => (finite_diameter (gen i)).weaken (size i))
  have ctx : Context (mark a D) r 8 := by
    refine ⟨?_,size,nonab,has⟩
    rw [letters]
    exact short_alphabet (Upper.initial sx) (Upper.initial le_rfl) (Upper.initial le_rfl)
  obtain ⟨l,b,h⟩ := invert_named env count a D Sum.inl orig bd has ctx.recipe
  rw [letters] at b
  exact ⟨l,b.trans (inverse_bound sx),h⟩

end
end DFA.Uniform

/-! Positive inverses on unrestricted input families.
No bound on the set of possible labels or models occurs. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Inverting

lemma rescale {s : ℕ} (le : s+1≤c*(r+1)) :
    scale s + 1 ≤ (c*(c+1))*(scale r+1) := by
  have l : s+1<2^(c+(Nat.log 2 (r+1)+1)) := by
    rw [pow_add]
    exact le.trans_lt (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le (Nat.two_pow_pos _))
  have d := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) l
  change Nat.log 2 (s+1)<c+(Nat.log 2 (r+1)+1) at d
  have b : Nat.log 2 (s+1)+1≤(c+1)*(Nat.log 2 (r+1)+1) := by
    rw [Nat.add_mul,Nat.mul_add c,Nat.mul_one,Nat.one_mul]
    omega
  rw [scale_eq,scale_eq]
  exact (Nat.mul_le_mul le b).trans_eq (by ring)

def inversion (c : ℕ) := 40000*((c+3)*(c+3+1))*(c+3)

lemma inversion_fee (r c : ℕ) :
    inversePrice ((2+c)*(r+1)) ≤ allowance r (inversion c*(r+1)) := by
  have l : (2+c)*(r+1)+1≤(c+3)*(r+1) := by simp only [Nat.add_mul]; omega
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (rescale l)) l).trans_eq
    (by unfold inversion; ring)

theorem open_inverse [Nonempty X] (x : ∀ i, X → G i)
    (gen : ∀ i, Subgroup.closure (Set.range (x i))=⊤)
    (small : Upper r c (Fintype.card X)) (size : ∀ i, Fintype.card (G i)≤2^r)
    (nonab : ∀ i, Nonabelian (G i)) :
    ∃ l ≤ allowance r (inversion c*(r+1)),
      ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (x i) P := by
  obtain ⟨s,count⟩ := sample x size small
  have le : r≤(2+c)*(r+1) := by rw [Nat.add_mul]; omega
  have sx := (small.mono (show c≤2+c by omega)).out
  obtain ⟨l,h,P,f,ok⟩ := positive_inverse (G:=fun j => G (s.pick j))
    (fun j => x (s.pick j)) (fun j => gen _) sx count
    (fun j => (size _).trans (Nat.pow_le_pow_right (by decide) le)) (fun j => nonab _)
  exact ⟨l,h.trans (inversion_fee r c),P,f,s.correct ok⟩

end
end DFA.Uniform
