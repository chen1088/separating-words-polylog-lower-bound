import DFA.JoinCycles

/-!
# A shortest block containing all binary words of a fixed length

A legal permutation drops the first letter and appends a new
last letter. Rotation supplies an initial permutation. A maximal
cycle is closed under appending either letter, so it visits all
the words. Reading that cycle once gives the de Bruijn block.
-/
namespace DFA.Revision.Tour
noncomputable section
open Classical Equiv Equiv.Perm Finset Function

abbrev Node (d : ℕ) := ↥(Search.words d).toFinset
variable {d : ℕ} {g : Perm (Node d)}

lemma length (x : Node d) : x.val.length=d :=
  Search.mem_words.mp (List.mem_toFinset.mp x.property)

def node (w : Word) (h : w.length=d) : Node d :=
  ⟨w,List.mem_toFinset.mpr (Search.mem_words.mpr h)⟩

def Legal (g : Perm (Node d)) :=
  ∀ x, ∃ b, (g x).val=x.val.tail++[b]

lemma initial (pos : 1≤d) : ∃ g : Perm (Node d), Legal g := by
  let f (x : Node d) := node (x.val.rotate 1) (by rw [List.length_rotate,length])
  have inj : Injective f := fun _ _ e =>
    Subtype.ext (List.rotate_injective 1 (congrArg Subtype.val e))
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  refine ⟨p,?_⟩
  intro x
  have len := length x
  change ∃ b, x.val.rotate 1=x.val.tail++[b]
  cases e : x.val with
  | nil => simp [e] at len; omega
  | cons b w => exact ⟨b,by simp [List.rotate_cons_succ]⟩

lemma exchange (legal : Legal g) (x y : Node d) (same : y.val.tail=x.val.tail) :
    Legal (g*swap x y) := by
  intro t
  rw [Perm.mul_apply]
  by_cases a : t=x
  · subst t
    rw [swap_apply_left,← same]
    exact legal y
  by_cases b : t=y
  · subst t
    rw [swap_apply_right,same]
    exact legal x
  rw [swap_apply_of_ne_of_ne a b]
  exact legal t

def Closed (P : Node d → Prop) :=
  ∀ x y : Node d, P x → ∀ b, y.val=x.val.tail++[b] → P y

lemma write {P : Node d → Prop} (closed : Closed P) (u v w : Word)
    (same : u.length=v.length) (x y : Node d) (hx : P x)
    (left : x.val=u++w) (right : y.val=w++v) : P y := by
  induction u generalizing x w v with
  | nil =>
    have e : v=[] := List.length_eq_zero_iff.mp same.symm
    rwa [show y=x from Subtype.ext (by simp [left,right,e])]
  | cons a u ih =>
    cases v with
    | nil => simp at same
    | cons b v =>
      let t := node (u++(w++[b])) (d:=d) (by
        have h := length x
        simp only [left,List.length_append,List.length_cons] at h
        simp only [List.length_append,List.length_singleton]
        omega)
      apply ih v (w++[b]) (Nat.succ.inj same) t _ rfl
      · rw [right,List.append_assoc,List.singleton_append]
      exact closed x t hx b (by simp [t,node,left])

lemma tour (pos : 1≤d) :
    ∃ (g : Perm (Node d)) (o : Node d), Legal g ∧ ∀ y, g.SameCycle o y := by
  let o := node (List.replicate d false) (List.length_replicate ..)
  obtain ⟨g,hg,join⟩ := maximal Legal (initial pos) o
  have stable : Closed (g.SameCycle o) := by
    intro x y hx b e
    let z := g⁻¹ y
    obtain ⟨c,h⟩ := hg z
    rw [show g z=y by simp [z],e] at h
    have same := congrArg List.dropLast h
    simp only [List.dropLast_append_cons,show ∀ a : Bool, [a].dropLast=[] from fun _ => rfl,List.append_nil] at same
    exact (show g z=y by simp [z]) ▸ (join x z hx (exchange hg x z same.symm)).apply_right
  refine ⟨g,o,hg,fun y => ?_⟩
  exact write stable o.val y.val [] ((length o).trans (length y).symm) o y .rfl
    (List.append_nil _).symm rfl

lemma spell (pos : 1≤d) (hg : Legal g) (o : Node d) (n : ℕ) :
    ∃ W : Word, W.length=d+n ∧ ((g^n) o).val <:+ W ∧
      ∀ i≤n, ∃ p q : Word, W=p++((g^i) o).val++q := by
  induction n with
  | zero =>
    refine ⟨o.val,length o,by simp,?_⟩
    intro i hi
    exact ⟨[],[],by simp [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨W,hw,⟨P,eq⟩,mem⟩ := ih
    obtain ⟨b,e⟩ := hg ((g^n) o)
    have suf : ((g^(n+1)) o).val <:+ W++[b] := by
      rw [pow_succ',Perm.mul_apply,e,← eq]
      generalize hv : (g^n) o = v
      have len := length v
      cases a : v.val with
      | nil => simp [a] at len; omega
      | cons c u => exact ⟨P++[c],by simp [List.append_assoc]⟩
    refine ⟨W++[b],by simp [hw,Nat.add_assoc],suf,?_⟩
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|lt
    · obtain ⟨p,hp⟩ := suf
      exact ⟨p,[],by rw [List.append_nil,hp]⟩
    obtain ⟨l,r,he⟩ := mem i (Nat.le_of_lt_succ lt)
    exact ⟨l,r++[b],by rw [he,List.append_assoc (l++_)]⟩

def blockLength (d : ℕ) := 2^d+d-1

theorem block (pos : 1≤d) :
    ∃ W : Word, W.length=blockLength d ∧
      ∀ z : Word, z.length≤d → ∃ p q : Word, W=p++z++q := by
  obtain ⟨g,o,legal,all⟩ := tour pos
  obtain ⟨W,len,_,seen⟩ := spell pos legal o (2^d-1)
  refine ⟨W,by unfold blockLength; have := Nat.one_le_two_pow (n:=d); omega,?_⟩
  intro z hz
  let r := List.replicate (d-z.length) false
  let v := node (z++r) (d:=d) (by rw [List.length_append,List.length_replicate]; omega)
  obtain ⟨i,hi,e⟩ := time all v
  rw [Fintype.card_coe,PrefixImages.size] at hi
  obtain ⟨p,q,h⟩ := seen i (by omega)
  exact ⟨p,r++q,by simp only [h,e,v,node,List.append_assoc]⟩

end
end DFA.Revision.Tour
