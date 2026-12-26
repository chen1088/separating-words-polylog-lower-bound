import DFA.Isolation

/-!
# Logarithmic-depth counting by saving the carries
-/
namespace DFA.Selector.Depth
noncomputable section
open Classical Sampling Finset
variable {I X : Type} {input : (I → Prop) → Prop} {d n : ℕ}

lemma constant (P : Prop) : Depth input 1 (fun _ => P) := by
  by_cases h : P
  · exact truth.later.iff_at (by simp [h])
  exact truth.neg.iff_at (by simp [h])

def amount (s : Finset X) (f : X → I → Prop) (i : I) :=
  (s.filter (fun x => f x i)).card

lemma count_split {s r : Finset X} (le : r⊆s) (f : X → I → Prop) (i : I) :
    amount s f i=amount r f i + amount (s\r) f i := by
  have u : r.filter (fun x => f x i) ∪ (s\r).filter (fun x => f x i)=
      s.filter (fun x => f x i) := by rw [← filter_union,union_sdiff_of_subset le]
  have sep : Disjoint (r.filter (fun x => f x i)) ((s\r).filter (fun x => f x i)) := by
    exact disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (mem_filter.mp k).1).2
      (mem_filter.mp h).1)
  unfold amount
  rw [← u,card_union_of_disjoint sep]


def bit (p : Prop) : ℕ := if p then 1 else 0

def odd₂ (p q : Prop) := (p ∨ q) ∧ ¬(p ∧ q)
def high (p q r : Prop) := (p ∧ q) ∨ ((p ∨ q) ∧ r)

lemma full_adder (p q r : Prop) :
    bit p + bit q + bit r = bit (odd₂ (odd₂ p q) r) + 2*bit (high p q r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    simp [bit,odd₂,high,hp,hq,hr]

lemma two_bits {p q : I → Prop} (a : Depth input d p) (b : Depth input d q) :
    Depth input (d+4) (fun i => odd₂ (p i) (q i)) :=
  (a.either b).both (a.both b).neg.later

lemma three_bits {p q r : I → Prop} (a : Depth input d p) (b : Depth input d q)
    (c : Depth input d r) :
    Depth input (d+8) (fun i => odd₂ (odd₂ (p i) (q i)) (r i)) ∧
    Depth input (d+8) (fun i => high (p i) (q i) (r i)) :=
  ⟨two_bits (two_bits a b) (c.weaken (by omega)),
    (((a.both b).weaken (by omega : d+1≤d+3+1)).either
      ((a.either b).both (c.weaken (by omega)))).later⟩

/-- Each bit of the number is given by a formula of depth at most d. -/
def Binary (input : (I → Prop) → Prop) (d : ℕ) : ℕ → (I → ℕ) → Prop
  | 0, x => ∀ i, x i=0
  | w+1, x => ∃ p y, Depth input d p ∧ Binary input d w y ∧
      ∀ i, x i = bit (p i) + 2*y i

namespace Binary
variable {x y z v : I → ℕ} {w b : ℕ}

lemma zeros (pos : 1≤d) (w : ℕ) : Binary (I:=I) input d w (fun _ => 0) := by
  induction w with
  | zero => exact fun _ => rfl
  | succ w ih =>
    exact ⟨_,_,(constant False).weaken pos,ih,by simp [bit]⟩

lemma deeper (h : Binary input d w x) (le : d≤b) : Binary input b w x := by
  induction w generalizing x with
  | zero => exact h
  | succ w ih =>
    obtain ⟨p,y,a,u,eq⟩ := h
    exact ⟨_,_,a.weaken le,ih u,eq⟩

lemma pad (h : Binary input d w x) (pos : 1≤d) : Binary input d (w+1) x := by
  induction w generalizing x with
  | zero =>
    have e : x=fun _ => 0 := funext h
    exact e.symm ▸ zeros pos 1
  | succ w ih =>
    obtain ⟨p,y,a,u,eq⟩ := h
    exact ⟨_,_,a,ih u,eq⟩

lemma shift (h : Binary input d w x) (pos : 1≤d) : Binary input d (w+1) (fun i => 2*x i) :=
  ⟨_,_,(constant False).weaken pos,h,by simp [bit]⟩

lemma compress (a : Binary input d w x) (b : Binary input d w y) (c : Binary input d w z) :
    ∃ s t, Binary input (d+8) w s ∧ Binary input (d+8) w t ∧
      ∀ i, x i+y i+z i=s i+2*t i := by
  induction w generalizing x y z with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ => rfl,fun _ => rfl,?_⟩
    intro i
    rw [a i,b i,c i]
    rfl
  | succ w ih =>
    obtain ⟨p,x',hp,u,ex⟩ := a
    obtain ⟨q,y',hq,v,ey⟩ := b
    obtain ⟨r,z',hr,l,ez⟩ := c
    obtain ⟨s,t,hs,ht,e⟩ := ih u v l
    obtain ⟨lo,hi⟩ := three_bits hp hq hr
    refine ⟨fun i => bit (odd₂ (odd₂ (p i) (q i)) (r i)) + 2*s i,
      fun i => bit (high (p i) (q i) (r i)) + 2*t i,
      ⟨_,_,lo,hs,fun _ => rfl⟩,⟨_,_,hi,ht,fun _ => rfl⟩,?_⟩
    intro i
    simp only [ex,ey,ez]
    have := full_adder (p i) (q i) (r i)
    have := e i
    omega



lemma reduce_four (a : Binary input d w x) (b : Binary input d w y)
    (c : Binary input d w z) (h : Binary input d w v) :
    ∃ s t, Binary input (d+16) (w+2) s ∧ Binary input (d+16) (w+2) t ∧
      ∀ i, x i+y i+(z i+v i)=s i+t i := by
  obtain ⟨u,r,hu,hr,e⟩ := a.compress b c
  obtain ⟨s,t,hs,ht,f⟩ := (hu.pad (by omega)).compress (hr.shift (by omega))
    ((h.deeper (by omega)).pad (by omega))
  refine ⟨_,_,hs.pad (by omega),ht.shift (by omega),?_⟩
  intro i
  simp only [← add_assoc,e,f]

lemma at_number (h : Binary input d w x) (k : ℕ) :
    Depth input (d+1+2*w) (fun i => x i=k) := by
  induction w generalizing x k with
  | zero =>
    apply ((constant (0=k)).weaken (by omega)).iff_at
    intro i
    rw [h i]
  | succ w ih =>
    obtain ⟨p,y,a,u,eq⟩ := h
    have low : Depth input (d+1) (fun i => bit (p i)=k%2) := by
      by_cases even : k%2=0
      · exact a.neg.iff_at (by intro i; simp [bit,even])
      have odd : k%2=1 := by omega
      exact a.later.iff_at (by intro i; simp [bit,odd])
    apply (((low.weaken (by omega : d+1≤d+1+2*w)).both (ih u (k/2))).weaken
      (by omega)).iff_at
    intro i
    rw [eq]
    have lim : bit (p i)≤1 := by unfold bit; split <;> omega
    omega

end Binary

def layers (d n : ℕ) := d+1+16*n

lemma save (s : Finset X) (small : s.card≤2^n) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) :
    ∃ x y, Binary input (layers d n) (1+2*n) x ∧ Binary input (layers d n) (1+2*n) y ∧
      ∀ i, amount s f i=x i+y i := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at small
    have z := Binary.zeros (input:=input) (d:=d+1) (by omega) 1
    by_cases yes : s.Nonempty
    · obtain ⟨x,hx⟩ := yes
      have e : s={x} := eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => card_le_one_iff.mp small hy hx⟩
      have o : Binary input (d+1) 1 (fun i => bit (f x i)) :=
        ⟨_,fun _ => 0,(h x hx).later,fun _ => rfl,by simp⟩
      refine ⟨_,_,o,z,?_⟩
      intro i
      by_cases hi : f x i <;> simp [e,amount,filter_singleton,hi,bit]
    rw [not_nonempty_iff_eq_empty.mp yes]
    exact ⟨_,_,z,z,by simp [amount]⟩
  | succ n ih =>
    obtain ⟨r,le,left,right⟩ := halve s small
    obtain ⟨x,y,a,b,e⟩ := ih r left (fun x hx => h x (le hx))
    obtain ⟨u,v,c,g,f⟩ := ih _ right (fun x hx => h x (sdiff_subset hx))
    obtain ⟨s',t',p,q,m⟩ := a.reduce_four b c g
    rw [show layers d (n+1)=layers d n+16 by unfold layers; omega,
      show 1+2*(n+1)=1+2*n+2 by omega]
    exact ⟨_,_,p,q,fun i => by rw [count_split le,e,f,m]⟩

def countDepth (d n : ℕ) := d+21*n+8

theorem count (s : Finset X) (small : s.card≤2^n) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) (k : ℕ) :
    Depth input (countDepth d n) (fun i => amount s f i=k) := by
  obtain ⟨x,y,a,b,e⟩ := save s small h
  let choices := (range (2^n+1)).filter (·≤k)
  have c : choices.card ≤ 2^(n+1) := by
    apply (card_filter_le _ _).trans
    rw [card_range,pow_succ]
    have p := Nat.one_le_two_pow (n:=n)
    omega
  have gates (j : ℕ) (_ : j∈choices) := (a.at_number j).both (b.at_number (k-j))
  apply ((any_on choices c gates).weaken (by unfold countDepth layers; omega)).iff_at
  intro i
  rw [e]
  constructor
  · intro eq
    have bd : amount s f i ≤ 2^n := (card_filter_le _ _).trans small
    rw [e] at bd
    exact ⟨x i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,rfl,by omega⟩
  · rintro ⟨j,hj,l,r'⟩
    have t : j≤k := (mem_filter.mp hj).2
    omega

end
end DFA.Selector.Depth
