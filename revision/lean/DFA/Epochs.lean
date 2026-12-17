import DFA.RadicalSweep

/-!
# What a sequence of epochs guarantees

Compare a simple group at a scale if it has a proper subgroup
of sufficiently small index. The additional order allowance is
uniform across all scales. This allowance will also control
outer automorphism groups.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Descent Assembly Sampling

variable {P G S : Type} [Group P] [Group G] [Group S] {A B V : Subgroup P}
    {H : ℕ → Subgroup P} {r g i j k u b t : ℕ}

def Listed (r g : ℕ) (S : Type) [Group S] [Fintype S] :=
  Fintype.card S≤2^(64*(r+1)) ∨ ∃ K : Subgroup S, K≠⊤ ∧ K.index≤2^g

def Pass (r g : ℕ) (A B : Subgroup P) :=
  ∀ S : Type, ∀ [Group S] [Fintype S] [IsSimpleGroup S],
    Nonabelian S → Listed r g S → Peels A B S

lemma Pass.later (h : Pass r g A B) (l : V≤B) : Pass r g A V :=
  fun S _ _ _ n ls => (h S n ls).later l

lemma Pass.earlier (h : Pass r g B V) (old : Below A B) (l : V≤B) :
    Pass r g A V := fun S _ _ _ n ls => (h S n ls).earlier old l

def level (t i : ℕ) := t*2^i

structure Schedule (r t : ℕ) (H : ℕ → Subgroup P) : Prop where
  large : 128≤t
  space : 2^(512*t)≤r+1
  step : ∀ j, Below (H j) (H (j+1))
  basic : ∀ j, Basics r t (H j) (H (j+1))
  visits : ∀ j i, level t i≤2*(r+1) → 2^i ∣ j+1 →
    Pass r (level t i) (H j) (H (j+1))

namespace Schedule
variable (C : Schedule r t H)
include C

lemma pos : 0<t := by have := C.large; omega
lemma room : t≤r+1 :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
    (show t≤512*t by omega)).trans C.space)

lemma chain (l : j≤k) : Below (H j) (H k) := by
  induction k,l using Nat.le_induction with
  | base => exact .same
  | succ m _ ih => exact ih.trans (C.step m)

lemma dec (l : j≤k) : H k ≤ H j := (C.chain l).le

lemma extend {f : H j →* G} (done : Gone H j u f) (le : u≤b) : Gone H j b f :=
  fun x hx => done x (C.dec (Nat.add_le_add_left le _) hx)

def after (f : H j →* G) (u : ℕ) : H (j+u) →* G :=
  f.comp (Subgroup.inclusion (C.dec (Nat.le_add_right _ _)))

lemma image {f : H j →* G} (sub : Below ⊤ f.range) (u : ℕ) :
    Below ⊤ (C.after f u).range := sub.trans ((C.chain (Nat.le_add_right j u)).image f)

lemma join {f : H j →* G} (last : Gone H (j+u) b (C.after f u)) :
    Gone H j (u+b) f := by
  intro x hx
  rw [← Nat.add_assoc] at hx
  exact last ⟨x.val,C.dec (Nat.le_add_right _ _) hx⟩ hx

def Lands (H : ℕ → Subgroup P) (j u : ℕ) (f : H j →* G) (K : Subgroup G) :=
  ∀ x : H j, x.val ∈ H (j+u) → f x∈K

variable {f : H j →* G} {K L : Subgroup G}

lemma prolong (p : Lands H j u f K) (le : u≤b) : Lands H j b f K :=
  fun x hx => p x (C.dec (Nat.add_le_add_left le _) hx)

def land (p : Lands H j u f K) : H (j+u) →* K :=
  (C.after f u).codRestrict K (fun x => p (Subgroup.inclusion
    (C.dec (Nat.le_add_right j u)) x) x.property)

lemma sub (h : Below ⊤ f.range) (p : Lands H j u f K) :
    Below ⊤ (C.land p).range := (C.image h _).inside _

lemma done (p : Lands H j u f K) (q : Gone H (j+u) b (C.land p)) :
    Gone H j (u+b) f := by
  apply C.join
  exact fun x hx => congrArg Subtype.val (q x hx)

lemma through (p : Lands H j u f K)
    (q : Lands H (j+u) b (C.land p) (L.subgroupOf K)) : Lands H j (u+b) f L := by
  intro x hx
  rw [← Nat.add_assoc] at hx
  exact q ⟨x.val,C.dec (Nat.le_add_right _ _) hx⟩ hx

lemma visit [Fintype S] [IsSimpleGroup S] (hi : level t i≤2*(r+1))
    (listed : Listed r (level t i) S) (j : ℕ) : Peels (H j) (H (j+2^i)) S := by
  let m := 2^i
  let s := j+m-(j%m+1)
  have rem : j%m < m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have lo : j≤s := by unfold s; omega
  have up : s<j+m := by unfold s; omega
  have time : m ∣ s+1 := by
    refine ⟨j/m+1,?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div j m
    unfold s
    omega
  have clear : Peels (H s) (H (s+1)) S := by
    by_cases na : Nonabelian S
    · exact C.visits s i hi time S na listed
    letI : CommGroup S := { (inferInstance : Group S) with mul_comm := commutative na }
    exact (C.basic s).ab S
  exact (clear.earlier (C.chain lo) (C.step s).le).later (C.dec up)

lemma immediate [Fintype S] [IsSimpleGroup S] (small : Fintype.card S ≤ 2^(64*(r+1)))
    (j : ℕ) : Peels (H j) (H (j+1)) S := by
  have hi : level t 0 ≤ 2*(r+1) := by simp [level]; have := C.room; omega
  exact C.visit hi (.inl small) j

end Schedule
end
end DFA.Revision
