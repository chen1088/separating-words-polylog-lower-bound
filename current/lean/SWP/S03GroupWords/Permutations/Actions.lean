import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Permutation actions, transpositions and parity -/

namespace SWP.Support

variable {d : Nat}

set_option genInjectivity false in
structure Flip (d : Nat) where
  a : Fin d
  b : Fin d
  ne : a ≠ b

def Flip.act (s : Flip d) (x : Fin d) :=
  if x = s.a then s.b else if x = s.b then s.a else x

theorem Flip.left (s : Flip d) : s.act s.a = s.b := by
  rw [act,ite_eq_left rfl]

theorem Flip.right (s : Flip d) : s.act s.b = s.a := by
  rw [act,ite_eq_right (Ne.symm s.ne),ite_eq_left rfl]

theorem Flip.fixed (s : Flip d) {x : Fin d} (l : x ≠ s.a) (r : x ≠ s.b) :
    s.act x = x := by rw [act,ite_eq_right l,ite_eq_right r]

theorem Flip.twice (s : Flip d) (x : Fin d) : s.act (s.act x) = x := by
  by_cases l : x = s.a
  · rw [l,s.left,s.right]
  by_cases r : x = s.b
  · rw [r,s.right,s.left]
  · rw [s.fixed l r,s.fixed l r]

def run : List (Flip d) → Fin d → Fin d
  | [], x => x
  | s::ss, x => s.act (run ss x)

theorem run_append (us vs : List (Flip d)) (x : Fin d) :
    run (us ++ vs) x = run us (run vs x) := by
  induction us with
  | nil => rfl
  | cons s ss ih => exact congrArg s.act ih

def backwards : List (Flip d) → List (Flip d)
  | [] => []
  | s::ss => backwards ss ++ [s]

theorem backwards_len (ss : List (Flip d)) : (backwards ss).length = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [backwards,List.length_append,ih]; rfl

theorem run_backwards (ss : List (Flip d)) (x : Fin d) :
    run (backwards ss) (run ss x) = x := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [backwards,run_append,run,run,run,s.twice]; exact ih

def Injective (f : Fin d → Fin d) := ∀ x y, f x = f y → x = y

theorem run_injective (ss : List (Flip d)) : Injective (run ss) := by
  intro x y h
  have e := congrArg (run (backwards ss)) h
  rwa [run_backwards,run_backwards] at e

/-- Fix the next point without disturbing any previously fixed point. -/
theorem decompose_prefix (k : Nat) (h : k ≤ d) (f : Fin d → Fin d) (inj : Injective f)
    (fixed : ∀ x : Fin d, k ≤ x.val → f x = x) :
    ∃ ss : List (Flip d), ss.length ≤ k ∧ ∀ x, run ss x = f x := by
  induction k generalizing f with
  | zero => exact ⟨[],Nat.le_refl _,fun x => (fixed x (Nat.zero_le _)).symm⟩
  | succ k ih =>
    let i : Fin d := ⟨k,h⟩
    have split (x : Fin d) (hx : k ≤ x.val) : x = i ∨ k+1 ≤ x.val := by
      rcases Nat.eq_or_lt_of_le hx with e | gt
      · exact .inl (Fin.ext e.symm)
      · exact .inr gt
    by_cases eq : i = f i
    · obtain ⟨ss,le,e⟩ := ih (Nat.le_of_succ_le h) f inj (by
        intro x hx
        rcases split x hx with rfl | gt
        · exact eq.symm
        · exact fixed _ gt)
      exact ⟨ss,Nat.le_succ_of_le le,e⟩
    let s : Flip d := ⟨i,f i,eq⟩
    let g := fun x => s.act (f x)
    have ig : Injective g := by
      intro x y he
      have e := congrArg s.act he
      change s.act (s.act (f x)) = s.act (s.act (f y)) at e
      rw [s.twice,s.twice] at e
      exact inj _ _ e
    have fg (x : Fin d) (hx : k ≤ x.val) : g x = x := by
      rcases split x hx with e | gt
      · rw [e]; exact s.right
      · have ne : x ≠ i := fun e => Nat.lt_irrefl k (e ▸ gt : k < i.val)
        have nf : x ≠ f i := fun e => ne (inj x i ((fixed x gt).trans e))
        unfold g
        rw [fixed x gt]; exact s.fixed ne nf
    obtain ⟨ss,le,e⟩ := ih (Nat.le_of_succ_le h) g ig fg
    refine ⟨s::ss,Nat.succ_le_succ le,?_⟩
    intro x; rw [run,e]; exact s.twice _

theorem decompose {f : Fin d → Fin d} (inj : Injective f) :
    ∃ ss : List (Flip d), ss.length ≤ d ∧ ∀ x, run ss x = f x :=
  decompose_prefix d (Nat.le_refl _) f inj
    (fun i hi => (Nat.not_le_of_lt i.isLt hi).elim)

def Even (f : Fin d → Fin d) : Prop :=
  ∃ ss : List (Flip d), ∃ j, ss.length = j+j ∧ ∀ x, run ss x = f x

def Odd (f : Fin d → Fin d) : Prop :=
  ∃ ss : List (Flip d), ∃ j, ss.length = j+j+1 ∧ ∀ x, run ss x = f x

theorem parity (n : Nat) : (∃ j, n=j+j) ∨ (∃ j, n=j+j+1) := by
  induction n with
  | zero => exact .inl ⟨0,rfl⟩
  | succ n ih =>
    rcases ih with ⟨j,e⟩ | ⟨j,e⟩
    · exact .inr ⟨j,congrArg Nat.succ e⟩
    · exact .inl ⟨j+1,by rw [e,Nat.succ_add j (j+1)]; rfl⟩

variable {f g : Fin d → Fin d}

theorem parity_of_injective (inj : Injective f) : Even f ∨ Odd f := by
  obtain ⟨ss,_,e⟩ := decompose inj
  rcases parity ss.length with ⟨j,h⟩ | ⟨j,h⟩
  · exact .inl ⟨ss,j,h,e⟩
  · exact .inr ⟨ss,j,h,e⟩

theorem even_id : Even (fun x : Fin d => x) := ⟨[],0,rfl,fun _ => rfl⟩

theorem Even.congr (h : Even f) (e : ∀ i, f i = g i) : Even g := by
  obtain ⟨ss,j,le,r⟩ := h
  exact ⟨ss,j,le,fun i => (r i).trans (e i)⟩

theorem Even.mul (hf : Even f) (hg : Even g) : Even (fun x => f (g x)) := by
  obtain ⟨u,a,hu,eu⟩ := hf
  obtain ⟨v,b,hv,ev⟩ := hg
  refine ⟨u++v,a+b,?_,?_⟩
  · rw [List.length_append,hu,hv,Nat.add_add_add_comm]
  · intro i; rw [run_append,ev,eu]

theorem Odd.mul (hf : Odd f) (hg : Odd g) : Even (fun x => f (g x)) := by
  obtain ⟨u,a,hu,eu⟩ := hf
  obtain ⟨v,b,hv,ev⟩ := hg
  refine ⟨u++v,a+b+1,?_,?_⟩
  · rw [List.length_append,hu,hv,Nat.add_add_add_comm (a+a) 1 (b+b) 1,
      Nat.add_add_add_comm a a b b,Nat.add_add_add_comm (a+b) (a+b) 1 1]
  · intro i; rw [run_append,ev,eu]

theorem Even.inverse (hf : Even f) (e : ∀ i, f (g i) = i) : Even g := by
  obtain ⟨u,a,hu,eu⟩ := hf
  refine ⟨backwards u,a,(backwards_len u).trans hu,?_⟩
  intro i
  have h := run_backwards u (g i)
  rwa [eu,e] at h

end SWP.Support

namespace SWP.Support

open SWP.PositiveWalk
open SWP.Probability
variable {n d r s : Nat} {G : FinGroup n}

set_option genInjectivity false in
structure Action (G : FinGroup n) (d : Nat) where
  act : Fin n → Fin d → Fin d
  one : ∀ x, act G.one x = x
  mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

namespace Action

variable (A : Action G d)

theorem undo (g : Fin n) (i : Fin d) : A.act (G.inv g) (A.act g i) = i := by
  rw [← A.mul,G.inv_mul,A.one]

theorem redo (g : Fin n) (i : Fin d) : A.act g (A.act (G.inv g) i) = i := by
  rw [← A.mul,G.mul_inv,A.one]

theorem inj (g : Fin n) : Injective (A.act g) := by
  intro x y eq
  have h := congrArg (A.act (G.inv g)) eq
  rwa [A.undo,A.undo] at h

def moved (g : Fin n) : Nat :=
  sumFin d (fun i => if A.act g i = i then 0 else 1)

variable {A} {f g : Fin d → Fin d}

end Action

end SWP.Support

namespace SWP.Conjugator

open SWP.PositiveWalk
open SWP.Support (Injective)
variable {n d : Nat} {x y : Fin n} {p : Fin d → Fin d}

theorem injective (h : Support.Even p) : Injective p := by
  obtain ⟨ss,_,_,e⟩ := h
  exact fun x y eq => Support.run_injective ss x y ((e x).trans (eq.trans (e y).symm))

end SWP.Conjugator
