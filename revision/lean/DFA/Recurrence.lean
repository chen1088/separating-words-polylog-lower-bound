import DFA.Products
import DFA.BoundedInverse
import DFA.Residues
import DFA.Grid

/-!
# Consecutive pulses and the recurring case
-/

/-! A common residue in any complete window. -/
namespace DFA.Reach
noncomputable section
open Classical Sampling
variable {I J G X : Type} [Group G] {Q : I → Type} [∀ i, Group (Q i)]
    {K : J → Type} [∀ j, Group (K j)] {p P d R : ℕ}

/-- A window of p positions contains an occurrence of every residue.
The same index works in all the periodic sequences at once. -/
lemma appears (pos : 0<p) (s t : ℕ) :
    ∃ j<p, ∀ {Y : Type} (a : ℕ → Y), (∀ u, a (u+p)=a u) → a (s+j)=a t := by
  induction s with
  | zero =>
    refine ⟨t%p,Nat.mod_lt _ pos,?_⟩
    intro Y a per
    have rep (n : ℕ) : a (t%p + p*n)=a (t%p) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
    simpa only [Nat.zero_add,Nat.mod_add_div] using (rep (t/p)).symm
  | succ s ih =>
    obtain ⟨j,lt,eq⟩ := ih
    rcases j with _|j
    · refine ⟨p-1,by omega,?_⟩
      intro Y a per
      rw [show s+1+(p-1)=s+p by omega,per]
      exact eq _ per
    refine ⟨j,by omega,?_⟩
    intro Y a per
    rw [show s+1+j=s+(j+1) by omega]
    exact eq _ per

end
end DFA.Reach

/-! A pulse at time i inserts a conjugate by the (i+1)-element
prefix. We first work in the product of these conjugates. -/
namespace DFA.Uniform
noncomputable section
open Classical Control Schedule Sampling
variable {H : Type} [Group H] {S : Set H} {x y : H} {n j N : ℕ}

/-- Keep a prefix and insert just one extra factor. -/
lemma product_more {w v : ℕ → H} (ge : n≤j) (lt : j<N)
    (first : ∀ i<n, w i=v i) (single : w j=x) (blank : ∀ i, n ≤ i → i ≠ j → w i=1) :
    product w N=product v n*x := by
  have earlier (i : ℕ) (l : n ≤ i) (h : i≤j) : product w i=product v n := by
    induction i,l using Nat.le_induction with
    | base => exact prod_agree first
    | succ i hi ih => rw [product_next,blank i hi (by omega),mul_one,ih (by omega)]
  induction N,lt using Nat.le_induction with
  | base => rw [product_next,single,earlier j ge le_rfl]
  | succ N h ih => rw [product_next,blank N (by omega) (by omega),mul_one,ih]

def pulse (p w : ℕ → H) (i : ℕ) := p (i+1)*w i*(p (i+1))⁻¹

def Inserts (p : ℕ → H) (S : Set H) (n : ℕ) (x : H) :=
  ∃ w : ℕ → H, (∀ i, Cost S 1 (w i)) ∧ product (pulse p w) n=x

def probes (p : ℕ → H) (S : Set H) :=
  {x | ∃ i y, y∈S ∧ x=p i*y*(p i)⁻¹}

variable {p : ℕ → H} {m : ℕ}

lemma Inserts.append (u : Inserts p S n y) (pos : 0<m) (rep : ∀ i, p (i+m)=p i)
    (room : n+m≤N) (letter : x∈probes p S ∨ x⁻¹∈probes p S) :
    Inserts p S N (y*x) := by
  obtain ⟨v,k,e⟩ := u
  have word : ∃ i z, Cost S 1 z ∧ x=p i*z*(p i)⁻¹ := by
    rcases letter with ⟨i,z,h,eq⟩|⟨i,z,h,eq⟩
    · exact ⟨i,z,Cost.letter h,eq⟩
    exact ⟨i,z⁻¹,(Cost.letter h).inv,by simpa [mul_assoc] using congrArg Inv.inv eq⟩
  obtain ⟨i,z,price,hz⟩ := word
  obtain ⟨l,lt,good⟩ := Reach.appears pos (n+1) i
  let j := n+l
  let w (t : ℕ) := if t<n then v t else if t=j then z else 1
  refine ⟨w,?_,?_⟩
  · intro t
    unfold w
    split
    · exact k _
    split
    · exact price
    exact Cost.one _ _
  rw [←e]
  have ge : n≤j := Nat.le_add_right _ _
  refine product_more ge (by unfold j; omega) (fun t ht => by simp [pulse,w,ht]) ?_ ?_
  · have b : p (j+1)=p i := by rw [show j+1=n+1+l by unfold j; omega]; exact good p rep
    simp [pulse,w,not_lt_of_ge ge,b,hz]
  intro t ht ne
  simp [pulse,w,not_lt_of_ge ht,ne]

end
end DFA.Uniform

/-! Words in the prefix observations can be written with one
signed constant per gap, even if the last period is incomplete. -/
namespace DFA.Uniform
noncomputable section
open Classical Control Schedule Sampling
variable {H : Type} [Group H] {S : Set H} {x y : H} {m n h N : ℕ}
  {p V : ℕ → H}

theorem insert_word (a : Cost (probes p S) n x) (pos : 0<m) (rep : ∀ i, p (i+m)=p i)
    (room : n*m≤N) : Inserts p S N x := by
  obtain ⟨l,rfl,le,ok⟩ := a
  have len := (Nat.mul_le_mul_right _ le).trans room
  clear le room
  induction l using List.reverseRecOn generalizing N with
  | nil =>
    refine ⟨fun _ => 1,fun _ => Cost.one _ _,?_⟩
    have q : pulse p (fun _ => 1)=(fun _ => 1) := by funext i; simp [pulse]
    rw [q]
    simp [product]
  | append_singleton l x ih =>
    rw [List.length_append,List.length_singleton,Nat.succ_mul] at len
    rw [List.prod_append,List.prod_singleton]
    exact (ih (fun y hy => ok y (List.mem_append_left _ hy)) le_rfl).append pos rep len
      (ok _ (by simp))

theorem product_pulses (V w : ℕ → H) (n : ℕ) :
    product (fun j => V j*w j) n=product (pulse (product V) w) n*product V n := by
  induction n with
  | zero => rw [product_zero,product_zero,one_mul,product_zero]
  | succ n ih =>
    rw [product_next,ih,product_next (pulse _ _),pulse]
    simp only [mul_assoc,inv_mul_cancel,mul_one]
    rw [product_next V,mul_assoc]

lemma period_prefix (per : ∀ i, V (h+i)=V i) (e : Kills H m) (i : ℕ) :
    product V (i+h*m)=product V i := by
  have step (n : ℕ) : product V (h+n)=product V h*product V n := by
    rw [prod_join]
    exact congrArg _ (prod_agree (fun i _ => per i))
  have all (l : ℕ) : product V (i+h*l)=product V h^l*product V i := by
    induction l with
    | zero => rw [Nat.mul_zero,Nat.add_zero,pow_zero,one_mul]
    | succ l ih =>
      rw [Nat.mul_succ,show i+(h*l+h)=h+(i+h*l) by omega,step,ih,pow_succ',mul_assoc]
  rw [all,e,one_mul]

end
end DFA.Uniform

/-! For the recurring side, an entire unknown prefix has a
signed representation in the accessible conjugation probes. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Schedule

def substitute (z : ∀ i, G i) : (∀ j, Nearby G j) →* (∀ i, G i) where
  toFun w i := w ⟨i,z i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Context.prefix_word [Fact Linear.TwoClasses] (ctx : Context A r c) (V : ℕ → ∀ i, G i) (l : ℕ) :
    Cost (probes (product V) (Set.range A)) (allowance r (readCost c)) (product V l) := by
  apply (ctx.recover.cost.project (substitute (product V l))).mono
  rintro _ ⟨_,⟨⟨x,b⟩,rfl⟩,rfl⟩
  cases b
  · exact ⟨0,A x,⟨x,rfl⟩,by
      rw [product_zero,inv_one,mul_one,one_mul]
      rfl⟩
  exact ⟨l,A x,⟨x,rfl⟩,rfl⟩

def pulseCount (r c : ℕ) := 3*allowance r (readCost c)

lemma Context.correction [Fact Linear.TwoClasses] (ctx : Context A r c) (V : ℕ → ∀ i, G i) (j N : ℕ) :
    Cost (probes (product V) (Set.range A)) (pulseCount r c)
      ((V j)⁻¹*(product V N)⁻¹) := by
  have a := fun l => ctx.prefix_word V l
  have b := (((a j).inv.mul (a (j+1))).inv).mul (a N).inv
  rw [product_next V j,inv_mul_cancel_left] at b
  exact b.weaken (by unfold pulseCount; omega)

theorem Context.recurring [Fact Linear.TwoClasses] {h m N : ℕ} (ctx : Context A r c)
    (V : ℕ → ∀ i, G i) (per : ∀ i, V (h+i)=V i) (ex : ∀ i, Kills (G i) m)
    (pos : 0<h) (live : 0<m) (j : ℕ) (room : pulseCount r c*(h*m)≤N) :
    ∃ B : ℕ → ∀ i, G i, (∀ l, Cost (Set.range A) 1 (B l)) ∧
      V j * product (fun i => V i * B i) N=1 := by
  have whole : Kills (∀ i, G i) m := by
    intro z
    funext i
    rw [Pi.pow_apply,ex i,Pi.one_apply]
  obtain ⟨B,k,e⟩ := insert_word (ctx.correction V j N) (Nat.mul_pos pos live)
    (period_prefix per whole) room
  exact ⟨B,k,by rw [product_pulses,e,inv_mul_cancel_right,mul_inv_cancel]⟩

end
end DFA.Uniform

/-! The same sequence of one-letter corrections works for every
possible unknown repeated list. The sequence may be placed
simultaneously in every coordinate of a phase tuple. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}
open Schedule Rows Control

omit [∀ i, IsSimpleGroup (G i)] in
lemma Context.along {J : Type} (ctx : Context A r c) (p : J → I) :
    Context (restrict G p ∘ A) r c :=
  ⟨ctx.width,fun j => ctx.size (p j),fun j => ctx.nonab (p j),fun j => ctx.all (p j)⟩

omit [∀ i, IsSimpleGroup (G i)] [∀ i, Fintype (G i)] [Fintype X] in
lemma unrestrict {J : Type} {p : J → I} {f : ∀ j, G (p j)}
    (h : Cost (Set.range (restrict G p ∘ A)) t f) :
    ∃ w, Cost (Set.range A) t w ∧ restrict G p w=f := by
  have a (u : ∀ j, G (p j)) (m : u∈Set.range (restrict G p ∘ A)) :
      ∃ w∈(⊤ : Subgroup (∀ i, G i)), Cost (Set.range A) 1 w ∧ restrict G p w=u := by
    obtain ⟨x,rfl⟩ := m
    exact ⟨A x,Subgroup.mem_top _,Cost.letter ⟨x,rfl⟩,rfl⟩
  obtain ⟨w,_,l,e⟩ := lift_cost h (restrict G p) ⊤ a
  rw [mul_one] at l
  exact ⟨w,l,e⟩

omit [∀ i, IsSimpleGroup (G i)] [∀ i, Fintype (G i)] in
lemma product_apply (V : ℕ → ∀ i, G i) (n : ℕ) (i : I) :
    product V n i = product (fun j => V j i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [product_next,product_next,Pi.mul_apply,ih]

theorem Context.gaps [Fact Linear.TwoClasses] {h u m N : ℕ} {F : ℕ → ℕ} (ctx : Context A r c)
    (recurs : Splitting.Returns F h u) (live : 0<m) (ex : ∀ i, Kills (G i) m)
    (room : pulseCount r c*(u*m)≤N) :
    ∃ B : ℕ → ∀ i, G i, (∀ l, Cost (Set.range A) 1 (B l)) ∧
      ∀ i (U : ℕ → Space (G i) h), U 0 *
        product (fun n => U (F n%h)*(fun _ => B n i)) N=1 := by
  obtain ⟨step,j,lt,dvd⟩ := recurs
  let J := Σ i, ℕ → G i
  let p : J → I := Sigma.fst
  let V (n : ℕ) (k : J) := k.2 (F n%h)
  have rep (n : ℕ) : V (u+n)=V n := by unfold V; rw [step]
  obtain ⟨C,k,ok⟩ := (ctx.along p).recurring V rep (fun l => ex (p l))
    (Nat.zero_lt_of_lt lt) live j room
  choose B small eq using fun n => unrestrict (p:=p) (A:=A) (k n)
  refine ⟨B,small,?_⟩
  intro i U
  funext l
  rw [Pi.mul_apply,product_at]
  let u : J := ⟨i,fun n => U n l⟩
  have a := congrFun ok u
  rw [Pi.mul_apply,product_apply] at a
  simp only [V,Nat.dvd_iff_mod_eq_zero.mp dvd,← eq,Pi.mul_apply] at a
  exact a

end
end DFA.Uniform

/-! One group of stream inputs with a common phase count and
one exponent. Only the order bound and a list of public letters
appear in the costs. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control

structure Band (r c h m : ℕ) where
  I : Type
  G : I → Type
  [group : ∀ i, Group (G i)]
  [finite : ∀ i, Fintype (G i)]
  [simple : ∀ i, IsSimpleGroup (G i)]
  X : Type
  [alphabet : Fintype X]
  A : X → ∀ i, G i
  ctx : Context A r c
  pos : 0<h
  per : h≤2^r
  live : 0<m
  small : m≤2^r
  kills : ∀ i, Kills (G i) m
  v : ∀ i, G i
  known : Cheap A r 0 v

attribute [instance] Band.group Band.finite Band.simple Band.alphabet

namespace Band
variable {r c h m a b : ℕ} (D : Band r c h m)

abbrev Value := ∀ i, D.G i
abbrev Result := ∀ i, Space (D.G i) h

def See (a : ℕ) (W : D.Result) :=
  ∀ j, Cheap D.A r a (fun i => W i j)

def spin (i : D.I) := rotate D.pos (D.v i)
def turn (t : ℕ) (W : D.Result) : D.Result := fun i => (D.spin i ^ t) (W i)
def undo (t : ℕ) (W : D.Result) : D.Result := fun i => (D.spin i ^ t)⁻¹ (W i)
def constant (z : D.Value) : D.Result := fun i _ => z i

lemma power (z : D.Value) (ok : Cheap D.A r a z) (t : ℕ) :
    Cheap D.A r (1+a) (z^t) := by
  have eq : z^(t%m)=z^t := by
    funext i
    simp only [Pi.pow_apply,(D.kills i).reduce]
  rw [←eq]
  exact ok.pow (Upper.initial ((Nat.mod_lt _ D.live).le.trans D.small))

lemma space_exp (i : D.I) : Kills (Space (D.G i) h) m := by
  intro z
  funext j
  rw [Pi.pow_apply,D.kills i,Pi.one_apply]

lemma returns (i : D.I) : D.spin i ^ h = MulAut.conj (D.constant D.v i) :=
  rotate_period _ _

lemma spin_exponent (i : D.I) : D.spin i ^ (h*m)=1 :=
  conjugation_exponent (D.returns i) (D.space_exp i)

variable {D} {W Z : D.Result}

lemma See.mono (w : D.See a W) (l : a≤b) : D.See b W :=
  fun j => (w j).mono l

lemma See.one : D.See a 1 := fun _ => Cheap.one

lemma See.inv (w : D.See a W) : D.See a W⁻¹ := fun j => (w j).inv

lemma See.mul (w : D.See a W) (z : D.See b Z) : D.See (max a b+1) (W*Z) :=
  fun j => (w j).mul (z j)

lemma See.const {z : D.Value} (w : Cheap D.A r a z) : D.See a (D.constant z) :=
  fun _ => w

lemma See.pow (w : D.See a W) (t : ℕ) : D.See (1+a) (W^t) := by
  intro j
  simpa only [Pi.pow_apply] using D.power _ (w j) t

lemma See.turn (w : D.See a W) (t : ℕ) : D.See (a+3) (D.turn t W) := by
  intro j
  have e : (fun i => D.turn t W i j) =
      (D.v^((j.val+t)/h))*(fun i => W i (advance j t))*(D.v^((j.val+t)/h))⁻¹ := by
    funext i
    simp only [Band.turn,spin,rotate_pow,stepBy,MonoidHom.coe_mk,OneHom.coe_mk,
      MulAut.conj_apply,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply]
  rw [e]
  exact ((D.power _ D.known _).conj (w _)).mono (by omega)

end Band
end
end DFA.Uniform

/-! The reciprocal exponent is reduced modulo h m². The same
positive exponent and signed formulas work for the whole class. -/
namespace DFA.Uniform.Band
noncomputable section
open Classical Bounds Sampling NormalWords Selector Rows Schedule Stream Control
variable {r c h m a b P N p M l : ℕ} {F : ℕ → ℕ}
  {D : Band r c h m} {W Z : D.Result}

lemma minus_power {H : Type} [Group H] {z : H} {n : ℕ} (pos : 0<n)
    (e : z^n=1) : z^(n-1)=z⁻¹ := by
  apply mul_right_cancel (b:=z)
  rw [←pow_succ,Nat.sub_add_cancel pos,e,inv_mul_cancel]

lemma See.undo (w : D.See a W) (t : ℕ) : D.See (a+3) (D.undo t W) := by
  have eq : D.undo t W=D.turn (t*(h*m-1)) W := by
    funext i
    have ok : (D.spin i^t)^(h*m)=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,D.spin_exponent,one_pow]
    rw [Band.undo,Band.turn,pow_mul,minus_power (Nat.mul_pos D.pos D.live) ok]
  rw [eq]
  exact w.turn _

lemma undo_at (D : Band r c h m) (W : D.Result) (t : ℕ) (i : D.I) :
    (D.spin i ^ t) (D.undo t W i) = W i := by
  rw [undo,MulAut.apply_inv_self]

lemma See.initial (w : D.See a W) (t : ℕ) {u : ℕ} (small : Upper r b u) :
    D.See (b+(a+3)) (fun i => Schedule.initial (D.spin i ^ t) (W i) u) := by
  intro j
  apply Cheap.of_cost _ ((raise small).mul (fee r (a+3)))
  clear small
  induction u with
  | zero => exact Cost.one _ _
  | succ u ih =>
    have z := ih.mul ((w.turn (t*u) j).cost)
    rw [Nat.succ_mul]
    simpa only [Schedule.initial_next,Pi.mul_apply,Band.turn,pow_mul] using z

def Root (D : Band r c h m) (W Z : D.Result) (l P : ℕ) :=
  ∀ i, Schedule.initial (D.spin i^l) (Z i) P=W i

theorem See.root (w : D.See a W) (hp : h.Coprime P) (mp : m.Coprime P) (l : ℕ) :
    ∃ Z, D.See (a+6) Z ∧ D.Root W Z l P := by
  have pos := Nat.mul_pos (Nat.mul_pos D.pos D.live) D.live
  obtain ⟨d,iv⟩ := reciprocal pos ((hp.symm.mul_right mp.symm).mul_right mp.symm).symm
  let e := d%(h*m*m)
  have inv : P*e ≡ 1 [MOD h*m*m] :=
    ((Nat.mod_modEq d (h*m*m)).mul_left P).trans iv
  have v := Upper.initial D.small
  have k : Upper r 3 e := ⟨(Nat.mod_lt d pos).le.trans
    ((((Upper.initial D.per).mul v).mul v).out)⟩
  refine ⟨_,(w.initial (l*P) k).mono (by omega),?_⟩
  intro i
  dsimp only
  rw [pow_mul]
  exact row_power (stride (D.returns i) l) (D.space_exp i) (W i) inv

end
end DFA.Uniform.Band
