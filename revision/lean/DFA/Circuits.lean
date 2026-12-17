import DFA.Tests

/-!
# Gates for simultaneous group calculations
-/

/-! The alphabet of conjugated errors. It has at most
#errors (2 #dictionary + 1)^5 positions. -/
namespace DFA.Selector
noncomputable section
open Classical NormalWords Inverting Sampling
variable {I X B : Type} {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {u h d : ℕ} {i : I}

def clean (errors : B → ∀ i, G i) (i : I) := ∀ b, errors b i=1

def atInput (a : X → ∀ i, G i) (i : I) (x : X) := a x i

lemma evaluate_signs (a : X → ∀ i, G i) (w : Signed X) (i : I) :
    val (signs a) w i=val (signs (atInput a i)) w := by
  rw [evaluate]
  have e : (fun x => signs a x i) = signs (atInput a i) := by
    funext x
    rcases x with ⟨x,_|_⟩ <;> rfl
  rw [e]

def errLetter (a : X → ∀ i, G i) (errors : B → ∀ i, G i) (j : B × Script X 5) :=
  let g := val (signs a) (script j.2)
  g * errors j.1 * g⁻¹

variable {a : X → ∀ i, G i} {errors : B → ∀ i, G i}

lemma err_cost (symbols : ∀ x, Cost A u (a x)) (price : ∀ b, Cost A h (errors b))
    (j : B × Script X 5) : Cost A (2*(5*u)+h) (errLetter a errors j) := by
  have basic := (signed_cost (a:=a) (script j.2)).weaken (script_length _)
  have c : Cost A (5*u) (val (signs a) (script j.2)) :=
    basic.bind (by rintro _ ⟨x,rfl⟩; exact symbols x)
  exact c.conjugate (price j.1)

lemma quiet (good : clean errors i) (j : B × Script X 5) :
    errLetter a errors j i=1 := by
  simp only [errLetter,Pi.mul_apply,Pi.inv_apply,good _,mul_one,mul_inv_cancel]

lemma has_cone (a : X → ∀ i, G i) (errors : B → ∀ i, G i) (i : I) (b : B) :
    cone (Set.range (atInput a i)) 5 (errors b i) ⊆
      Set.range (fun j => errLetter a errors j i) := by
  rintro _ ⟨g,cg,rfl⟩
  obtain ⟨w,l,e⟩ := spell cg
  obtain ⟨v,rfl⟩ := script_all w l
  refine ⟨(b,v),?_⟩
  simp only [errLetter,Pi.mul_apply,Pi.inv_apply,evaluate_signs,e]

def Effective (a : X → ∀ i, G i) (d : ℕ) :=
  ∀ i, ∀ g : G i, g≠1 → Diameter (cone (Set.range (atInput a i)) 5 g) d

theorem err_diameter (eff : Effective a d) (bad : ¬clean errors i) :
    Diameter (Set.range fun j => errLetter a errors j i) d := by
  unfold clean at bad
  push_neg at bad
  obtain ⟨b,h⟩ := bad
  exact fun z => Cost.mono (eff i _ h z) (has_cone a errors i b)

end
end DFA.Selector

/-! Signed detection for any prescribed list of errors. The imported
random walk, conjugate list and tree all have explicit costs. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling NormalWords Rows
variable {I X J B F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [Fintype I] [Fintype X] [Fintype J] [Nonempty J] [Fintype B]
  {A : Set (∀ i, G i)} {S : Set F} {T : F → ∀ i, G i}
  {a : X → ∀ i, G i} {p : J → ℕ} {e u h c d m R q : ℕ}

/-- Global walk and target hypotheses, independent of the condition
to be tested. The type F is the candidate model. -/
structure Setting (a : X → ∀ i, G i) (p : J → ℕ) (S : Set F) (q R d m c : ℕ) : Prop where
  count : Fintype.card I≤2^q
  size : ∀ i, Fintype.card (G i)≤2^R
  eff : Effective a d
  pos : 0 < m
  bound : ∀ j, p j≤c
  hit : ∀ i, powers p m (1 : G i)
  fix : ∀ z ∈ S, ∀ j, z^(p j)=z
  closed : ClosedTargets S

def detectorPrice (x b j u e h q R d m c : ℕ) :=
  treeCost (leafPrice (b*(x*2+1)^5) (2*(5*u)+e) h c d m R) (2*m*j) q

theorem detector (env : Setting a p S q R d m c)
    (symbols : ∀ x, Cost A u (a x)) (names : ∀ z ∈ S, Cost A h (T z))
    (errors : B → ∀ i, G i) (price : ∀ b, Cost A e (errors b))
    (verified : ∀ i, clean errors i → ∃ π : F →* G i, ∀ z, T z i=π z)
    {z : F} (hz : z∈S) :
    Cost A (detectorPrice (Fintype.card X) (Fintype.card B) (Fintype.card J)
      u e h q R d m c) (granted (clean errors) (T z)) := by
  have fixed (f : F) (hf : f∈S) (i : I) (ok : clean errors i) (j : J) :
      (T f i)^(p j)=T f i := by
    obtain ⟨π,hπ⟩ := verified i ok
    rw [hπ,← map_pow,env.fix f hf]
  have compat : Compatible (clean errors) S T := by
    intro i ok s _ t _
    obtain ⟨π,hπ⟩ := verified i ok
    rw [hπ,hπ,hπ,bracket_map]
  have l := power_condition (errLetter a errors) p env.count env.size
    (err_cost symbols price) names (fun _ ok => quiet ok)
    (fun _ bad => err_diameter env.eff bad) env.pos env.bound env.hit fixed env.closed compat hz
  rw [Fintype.card_prod,script_card] at l
  exact l

end
end DFA.Selector

/-! Check the whole multiplication table and one extra equality.
A collapsed homomorphism automatically has identity output. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling
variable {I X J F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {S : Set F} {T : F → ∀ i, G i}
  {a : X → ∀ i, G i} {p : J → ℕ} {e u h c d m R q : ℕ}

def table (T : F → ∀ i, G i) (w : ∀ i, G i) : Option (F × F) → ∀ i, G i
  | none => w
  | some (x,y) => T x * T y * (T (x*y))⁻¹

def faithful (T : F → ∀ i, G i) (i : I) :=
  ∃ π : F →* G i, (∀ z, T z i=π z) ∧ Function.Injective π

lemma table_clean {i : I} {w : ∀ i, G i} :
    clean (table T w) i ↔ w i=1 ∧ ∃ π : F →* G i, ∀ z, T z i=π z := by
  constructor
  · intro ok
    refine ⟨ok none,MonoidHom.mk' (fun z => T z i) ?_,fun _ => rfl⟩
    intro x y
    exact (mul_inv_eq_one.mp (ok (some (x,y)))).symm
  · rintro ⟨hw,π,hπ⟩ (_|⟨x,y⟩)
    · exact hw
    simp only [table,Pi.mul_apply,Pi.inv_apply,hπ,map_mul,mul_inv_cancel]

lemma table_price (names : ∀ z, Cost A h (T z)) {w : ∀ i, G i} (price : Cost A e w)
    (b : Option (F × F)) : Cost A (3*h+e) (table T w b) := by
  rcases b with _|⟨x,y⟩
  · exact price.weaken (by omega)
  exact (((names x).mul (names y)).mul (names (x*y)).inv).weaken (by omega)

def wire (T : F → ∀ i, G i) (P : I → Prop) (z : F) :=
  granted (fun i => faithful T i ∧ P i) (T z)

lemma clean_wire [IsSimpleGroup F] (w : ∀ i, G i) (z : F) :
    granted (clean (table T w)) (T z) = wire T (fun i => w i=1) z := by
  funext i
  by_cases ok : clean (table T w) i
  · obtain ⟨hw,π,hπ⟩ := table_clean.mp ok
    rw [wire,granted,if_pos ok,granted]
    split
    · rfl
    rename_i no
    rcases (show π.ker.Normal from inferInstance).eq_bot_or_eq_top with k|k
    · exact (no ⟨⟨π,hπ,(MonoidHom.ker_eq_bot_iff π).mp k⟩,hw⟩).elim
    · rw [hπ]
      exact MonoidHom.mem_ker.mp (k.symm ▸ Subgroup.mem_top _)
  · have no : ¬(faithful T i ∧ w i=1) := by
      rintro ⟨⟨π,hπ,_⟩,hw⟩
      exact ok (table_clean.mpr ⟨hw,π,hπ⟩)
    rw [wire,granted,if_neg ok,granted,if_neg no]

def Gives (A : Set (∀ i, G i)) (S : Set F) (T : F → ∀ i, G i) (n : ℕ) (P : I → Prop) :=
  ∀ z ∈ S, Cost A n (wire T P z)

def bitPrice (x f j u e h q R d m c : ℕ) :=
  detectorPrice x (f*f+1) j u (3*h+e) h q R d m c

theorem equality [IsSimpleGroup F] [Fintype F] [∀ i, Fintype (G i)]
    [Fintype I] [Fintype X] [Fintype J] [Nonempty J] (env : Setting a p S q R d m c)
    (symbols : ∀ x, Cost A u (a x)) (names : ∀ z, Cost A h (T z))
    {w : ∀ i, G i} (price : Cost A e w) :
    Gives A S T (bitPrice (Fintype.card X) (Fintype.card F) (Fintype.card J)
      u e h q R d m c) (fun i => w i=1) := by
  intro z hz
  have l := detector env symbols (fun f _ => names f) (table T w) (table_price names price)
    (fun _ ok => (table_clean.mp ok).2) hz
  rw [Fintype.card_option,Fintype.card_prod,clean_wire] at l
  exact l

end
end DFA.Selector

/-! A bound for each output of a fan-in two Boolean computation.
Negation is relative to the same faithful candidate. In particular
a failed candidate never contributes, even under a NOT gate. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling Rows
variable {I F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {S : Set F} {T : F → ∀ i, G i}
  {P Q : I → Prop} {n d e : ℕ}

def Atom (A : Set (∀ i, G i)) (e : ℕ) (P : I → Prop) :=
  ∃ w, Cost A e w ∧ P=(fun i => w i=1)

inductive Depth (input : (I → Prop) → Prop) : ℕ → (I → Prop) → Prop
  | atom {P} (h : input P) : Depth input 0 P
  | truth : Depth input 0 (fun _ => True)
  | neg {P d} (h : Depth input d P) : Depth input (d+1) (fun i => ¬P i)
  | both {P Q d} (h : Depth input d P) (k : Depth input d Q) :
      Depth input (d+1) (fun i => P i ∧ Q i)
  | later {P d} (h : Depth input d P) : Depth input (d+1) P

lemma Gives.weaken {v : ℕ} (h : Gives A S T n P) (le : n≤v) : Gives A S T v P :=
  fun z hz => (h z hz).weaken le

lemma wire_not (T : F → ∀ i, G i) (z : F) (P : I → Prop) :
    wire T (fun i => ¬P i) z = wire T (fun _ => True) z * (wire T P z)⁻¹ := by
  funext i
  by_cases f : faithful T i <;> by_cases h : P i <;> simp [wire,granted,h,f]

lemma Gives.neg (h : Gives A S T n P) (one : Gives A S T n (fun _ => True)) :
    Gives A S T (4*n) (fun i => ¬P i) := by
  intro z hz
  rw [wire_not]
  exact ((one z hz).mul (h z hz).inv).weaken (by omega)

lemma wire_and (T : F → ∀ i, G i) (a b : F) (P Q : I → Prop) :
    wire T (fun i => P i ∧ Q i) (bracket a b)=bracket (wire T P a) (wire T Q b) := by
  funext i
  by_cases f : faithful T i
  · obtain ⟨π,hπ,_⟩ := f
    have live : faithful T i := by
      exact ⟨π,hπ,by assumption⟩
    by_cases h : P i <;> by_cases k : Q i <;>
      simp [wire,granted,h,k,live,bracket,hπ]
  · simp [wire,granted,bracket,f]

lemma Gives.both (h : Gives A S T n P) (k : Gives A S T n Q) (cl : ClosedTargets S) :
    Gives A S T (4*n) (fun i => P i ∧ Q i) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := cl z hz
  rw [wire_and]
  exact (cost_bracket (h a ha) (k b hb)).weaken (by omega)

theorem compile {input : (I → Prop) → Prop} (cl : ClosedTargets S)
    (one : Gives A S T n (fun _ => True)) (atom : ∀ P, input P → Gives A S T n P)
    (depth : Depth input d P) : Gives A S T (4^d*n) P := by
  induction depth with
  | atom h => rw [pow_zero,one_mul]; exact atom _ h
  | truth => rw [pow_zero,one_mul]; exact one
  | @neg P d _ ih =>
    rw [pow_succ',mul_assoc]
    exact ih.neg (one.weaken (Nat.le_mul_of_pos_left _ (by positivity)))
  | both _ _ ih ik =>
    rw [pow_succ',mul_assoc]
    exact ih.both ik cl
  | later _ ih =>
    rw [pow_succ',mul_assoc]
    exact ih.weaken (Nat.le_mul_of_pos_left _ (by decide))

end
end DFA.Selector

/-! A partial condition on a word in a direct product. It agrees
with the prescribed value on a first set and vanishes on a second.
Other entries can be arbitrary. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling Selector
variable {I : Type} {G : I → Type} [∀ i, Group (G i)]
  {A T : Set (∀ i, G i)} {P Q P' Q' : I → Prop} {z y : ∀ i, G i} {d e n : ℕ}

def Partial (A : Set (∀ i, G i)) (P Q : I → Prop) (d : ℕ) (z : ∀ i, G i) :=
  ∃ w, Cost A d w ∧ (∀ i, P i → w i=z i) ∧ (∀ i, Q i → w i=1)

lemma Partial.weaken (h : Partial A P Q d z) (le : d≤e) : Partial A P Q e z := by
  obtain ⟨w,b,v,u⟩ := h
  exact ⟨w,b.weaken le,v,u⟩

lemma Partial.one (A : Set (∀ i, G i)) (P Q : I → Prop) (d : ℕ) :
    Partial A P Q d 1 :=
  ⟨1,Cost.one _ _,fun _ _ => rfl,fun _ _ => rfl⟩

lemma Partial.inv (h : Partial A P Q d z) : Partial A P Q d z⁻¹ := by
  obtain ⟨w,b,v,u⟩ := h
  exact ⟨w⁻¹,b.inv,fun i hi => congrArg Inv.inv (v i hi),
    fun i hi => by rw [Pi.inv_apply,u i hi,inv_one]⟩

lemma Partial.mul (h : Partial A P Q d z) (g : Partial A P Q e y) :
    Partial A P Q (d+e) (z*y) := by
  obtain ⟨u,b,f,k⟩ := h
  obtain ⟨v,c,r,l⟩ := g
  exact ⟨u*v,b.mul c,fun i hi => congrArg₂ (· * ·) (f i hi) (r i hi),
    fun i hi => by rw [Pi.mul_apply,k i hi,l i hi,one_mul]⟩

lemma Partial.conj (h : Partial A P Q d y) (w : Cost A e z) :
    Partial A P Q (2*e+d) (z*y*z⁻¹) := by
  obtain ⟨v,c,r,l⟩ := h
  refine ⟨z*v*z⁻¹,w.conjugate c,?_,?_⟩
  · intro i hi
    simp only [Pi.mul_apply,r i hi]
  intro i hi
  simp only [Pi.mul_apply,Pi.inv_apply,l i hi,mul_one,mul_inv_cancel]

lemma Partial.both (h : Partial A P Q d z) (g : Partial A P' Q' e y) :
    Partial A (fun i => P i ∧ P' i) (fun i => Q i ∨ Q' i) (2*d+2*e) (bracket z y) := by
  obtain ⟨u,b,f,k⟩ := h
  obtain ⟨v,c,r,l⟩ := g
  refine ⟨bracket u v,cost_bracket b c,?_,?_⟩
  · intro i hi
    change bracket (u i) (v i)=bracket (z i) (y i)
    rw [f i hi.1,r i hi.2]
  intro i hi
  change bracket (u i) (v i)=1
  rcases hi with a|a
  · simp [bracket,k i a]
  simp [bracket,l i a]

lemma Partial.complete (h : Partial A P (fun i => ¬P i) d z) : Cost A d (granted P z) := by
  obtain ⟨w,b,v,u⟩ := h
  have e : w=granted P z := by
    funext i
    by_cases a : P i
    · exact (v i a).trans (if_pos a).symm
    exact (u i a).trans (if_neg a).symm
  exact e ▸ b

theorem Partial.bind (src : Cost T n z) (h : ∀ x∈T, Partial A P Q d x) :
    Partial A P Q (n*d) z := by
  obtain ⟨w,rfl,le,hw⟩ := src
  apply Partial.weaken _ (Nat.mul_le_mul_right d le)
  clear le
  induction w with
  | nil => exact Partial.one _ _ _ _
  | cons x w ih =>
    have lx : Partial A P Q d x := by
      rcases hw x (List.mem_cons_self) with z|z
      · exact h _ z
      simpa only [inv_inv] using (h _ z).inv
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.prod_cons]
    exact lx.mul (ih (fun a ha => hw _ (List.mem_cons_of_mem _ ha)))

end
end DFA.Uniform

/-! A layer takes short products of commutators. At an AND gate
every factor has a zero input whenever one child is false. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling Selector
variable {V : Type} [Group V] {I : Type} {G : I → Type} [∀ i, Group (G i)]
  {A T : Set (∀ i, G i)} {P Q P' Q' : I → Prop} {z : ∀ i, G i} {d e n m : ℕ}

def cross (A : Set V) (e : ℕ) (T : Set V) : Set V :=
  {v | ∃ x∈T, ∃ y∈T, ∃ w, Cost A e w ∧ bracket x (w*y*w⁻¹)=v}

def layer (A : Set V) (e m : ℕ) (T : Set V) : Set V :=
  {v | Cost (cross A e T) m v}

def tower (A : Set V) (e m : ℕ) (x : V) : ℕ → Set V
  | 0 => {x}
  | d+1 => layer A e m (tower A e m x d)

def overhead (m : ℕ) := 8*(m+1)

lemma layer_and (first : ∀ x∈T, Partial A P Q d x)
    (second : ∀ x∈T, Partial A P' Q' d x) (h : z∈layer A e m T) (le : e≤d) :
    Partial A (fun i => P i ∧ P' i) (fun i => Q i ∨ Q' i) (overhead m*d) z := by
  have step : ∀ v∈cross A e T,
      Partial A (fun i => P i ∧ P' i) (fun i => Q i ∨ Q' i) (8*d) v := by
    rintro _ ⟨x,hx,y,hy,w,cost,rfl⟩
    exact ((first x hx).both ((second y hy).conj cost)).weaken (by omega)
  exact (Partial.bind h step).weaken (by unfold overhead; nlinarith)

lemma tower_cost (cost : Cost A d z) (le : e≤d) (n m : ℕ) :
    ∀ x∈tower A e m z n, Cost A ((overhead m)^n*d) x := by
  induction n with
  | zero =>
    rintro x (rfl : x=z)
    simpa using cost
  | succ n ih =>
    intro x hx
    have fit : e≤overhead m^n*d :=
      le.trans (Nat.le_mul_of_pos_left _ (by unfold overhead; positivity))
    have step : ∀ v∈cross A e (tower A e m z n), Cost A (8*(overhead m^n*d)) v := by
      rintro _ ⟨a,ha,b,hb,w,c,rfl⟩
      exact (cost_bracket (ih a ha) (c.conjugate (ih b hb))).weaken (by omega)
    change Cost (cross A e (tower A e m z n)) m x at hx
    rw [pow_succ',mul_assoc]
    apply (hx.bind step).weaken
    exact (show ∀ p, m*(8*p)≤overhead m*p by intro p; unfold overhead; nlinarith) _

end
end DFA.Uniform

/-! Use a single test in every occurrence of a given leaf of
the Boolean conjunction, including inside repeated commutators. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling Selector
variable {I : Type} {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {P Q : I → Prop} {z : ∀ i, G i} {d e n m : ℕ}

lemma Partial.reduce (h : Partial A P Q d z) {S T : I → Prop}
    (yes : ∀ i, S i → P i) (no : ∀ i, T i → Q i) : Partial A S T d z := by
  obtain ⟨w,k,u,v⟩ := h
  exact ⟨w,k,fun i hi => u i (yes i hi),fun i hi => v i (no i hi)⟩

def zeros (w : List (∀ i, G i)) (i : I) := ∃ u∈w, u i=1

theorem shared_tests (b : Cost A d z) (le : e≤d) (m n : ℕ) (w : List (∀ i, G i))
    (len : w.length≤2^n) (ok : ∀ u∈w, Cost A d u ∧ ∀ i, P i → u i=z i) :
    ∀ v∈tower A e m z n, Partial A P (zeros w) (overhead m^n*d) v := by
  induction n generalizing w with
  | zero =>
    intro v hv
    have eq : v=z := hv
    subst v
    rw [pow_zero,one_mul]
    cases w with
    | nil => exact ⟨z,b,fun _ _ => rfl,fun i h => by simp [zeros] at h⟩
    | cons u t =>
      have e0 : t=[] := List.length_eq_zero_iff.mp (by simpa using len)
      subst t
      obtain ⟨p,a⟩ := ok u List.mem_cons_self
      exact ⟨u,p,a,fun i h => by simpa [zeros] using h⟩
  | succ n ih =>
    have cut := List.take_append_drop (2^n) w
    let x := w.take (2^n)
    let y := w.drop (2^n)
    have join : w=x++y := cut.symm
    have a : x.length≤2^n := by simp [x]
    have c : y.length≤2^n := by
      rw [pow_succ] at len
      simp only [y,List.length_drop]
      omega
    have f := ih x a (fun u hu => ok _ (by rw [join]; exact List.mem_append_left _ hu))
    have g := ih y c (fun u hu => ok _ (by rw [join]; exact List.mem_append_right _ hu))
    have room : e≤overhead m^n*d :=
      le.trans (Nat.le_mul_of_pos_left _ (by unfold overhead; positivity))
    intro v hv
    rw [pow_succ',mul_assoc]
    apply (layer_and f g hv room).reduce (fun _ hp => ⟨hp,hp⟩)
    rintro i ⟨u,hu,zero⟩
    rw [join,List.mem_append] at hu
    exact hu.imp (fun h => ⟨u,h,zero⟩) (fun h => ⟨u,h,zero⟩)

end
end DFA.Uniform

/-! Compile to one signed word in the common alphabet.
Its evaluation statement holds pointwise on all inputs. -/
namespace DFA.Selector
noncomputable section
open Classical NormalWords Sampling Inverting
variable {I X J Y F : Type} [Group F] [Fintype F] [IsSimpleGroup F]
  {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [Fintype I] [Fintype X]
  [Fintype J] [Nonempty J] {A : Set (∀ i, G i)} {S : Set F} {T : F → ∀ i, G i}
  {a : X → ∀ i, G i} {p : J → ℕ} {P : I → Prop} {e u h c d m R q D : ℕ}

theorem circuit (env : Setting a p S q R d m c)
    (symbols : ∀ x, Cost A u (a x)) (names : ∀ z, Cost A h (T z))
    (depth : Depth (Atom A e) D P) :
    Gives A S T (4^D*bitPrice (Fintype.card X) (Fintype.card F) (Fintype.card J)
      u e h q R d m c) P := by
  refine compile env.closed ?_ ?_ depth
  · simpa only [Pi.one_apply,eq_self_iff_true] using
      equality env symbols names (Cost.one A e)
  · rintro _ ⟨w,price,rfl⟩
    exact equality env symbols names price

theorem signed_bit (env : Setting a p S q R d m c) (y : Y → ∀ i, G i)
    (symbols : ∀ x, Cost (Set.range y) u (a x)) (names : ∀ z, Cost (Set.range y) h (T z))
    (depth : Depth (Atom (Set.range y) e) D P) {z : F} (hz : z∈S) :
    ∃ w : Signed Y, w.length≤4^D*bitPrice (Fintype.card X) (Fintype.card F)
        (Fintype.card J) u e h q R d m c ∧
      ∀ i, val (signs (atInput y i)) w=if faithful T i ∧ P i then T z i else 1 := by
  obtain ⟨w,l,v⟩ := spell (circuit env symbols names depth z hz)
  refine ⟨w,l,?_⟩
  intro i
  rw [← evaluate_signs,v]
  by_cases h : faithful T i ∧ P i <;> simp only [wire,granted,h,↓reduceIte]

end
end DFA.Selector
