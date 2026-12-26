import SWP.Foundations.SubgroupNumbering

/-! # Generating a stabilizer by short words -/

namespace SWP.Stabilize

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole)
variable {n m a r b k : Nat} {G : FinGroup n} {T : FinGroup m} {K H : Fin n → Prop}
  {P : Fin n → Nat → Prop} {S : Fin a → Fin n}

section

structure Budget (G : FinGroup n) (P : Fin n → Nat → Prop) : Prop where
  one : P G.one 0
  up : ∀ {g i j}, P g i → i ≤ j → P g j
  inv : ∀ {g i}, P g i → P (G.inv g) i
  mul : ∀ {g h i j}, P g i → P h j → P (G.mul g h) (i+j)

structure ListFor (G : FinGroup n) (H : Fin n → Prop) (P : Fin n → Nat → Prop)
    (b : Nat) (S : Fin a → Fin n) : Prop where
  mem : ∀ i, H (S i)
  short : ∀ i, P (S i) b
  gen : ∀ g, H g → ∃ w, evalWord G S w = g

def Generates (G : FinGroup n) (H : Fin n → Prop) (P : Fin n → Nat → Prop) (b : Nat) :=
  ∃ a, ∃ S : Fin a → Fin n, ListFor G H P b S

def Reps (G : FinGroup n) (K : Fin n → Prop) (P : Fin n → Nat → Prop) (b : Nat) :=
  ∀ x, ∃ y, P y b ∧ K (G.mul x (G.inv y))

theorem Budget.word (h : Budget G P) (short : ∀ i, P (S i) b) (w : SignedWord a) :
    P (evalWord G S w) (w.length * b) := by
  induction w with
  | nil =>
    change P G.one (0*b)
    rw [Nat.zero_mul]; exact h.one
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    have step : P (evalLetter G S (i,s)) b := by
      cases s with
      | true => exact short i
      | false => exact h.inv (short i)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact h.mul step ih

theorem word_mem (group : FiniteSubgroup G H) (mem : ∀ i, H (S i)) (w : SignedWord a) :
    H (evalWord G S w) := by
  induction w with
  | nil => exact group.1
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    apply group.2.1 _ _ _ ih
    cases s with
    | true => exact mem i
    | false => exact group.2.2 _ (mem i)

theorem map_eval {p : Fin n → Fin m} (group : FiniteSubgroup G H) (hom : Hom G H T p)
    (mem : ∀ i, H (S i)) (w : SignedWord a) :
    p (evalWord G S w) = evalWord T (fun i => p (S i)) w := by
  induction w with
  | nil => exact hom.one group
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    have hx : H (evalLetter G S (i,s)) := by
      cases s with
      | true => exact mem i
      | false => exact group.2.2 _ (mem i)
    have eq : p (evalLetter G S (i,s)) = evalLetter T (fun j => p (S j)) (i,s) := by
      cases s with
      | true => rfl
      | false => exact hom.inv group (mem i)
    rw [evalWord_cons,evalWord_cons,hom _ _ hx (word_mem group mem w),eq,ih]

theorem diameter_lift {p : Fin n → Fin m} (h : Budget G P) (group : FiniteSubgroup G H)
    (gen : Generates G H P b) (ep : Onto G H T p) (t : Fin m) :
    ∃ y, H y ∧ p y = t ∧ P y (CosetWords.diam T * b) := by
  obtain ⟨a,S,g⟩ := gen
  have hit : CosetWords.SignedGenerates T (fun i => p (S i)) := by
    intro x
    obtain ⟨u,hu,rfl⟩ := ep.surj x
    obtain ⟨w,rfl⟩ := g.gen u hu
    exact ⟨w,(map_eval group ep.mul g.mem w).symm⟩
  obtain ⟨w,len,eq⟩ := (CosetWords.diam_spec T _).mp (Nat.le_refl _) _ hit t
  exact ⟨_,word_mem group g.mem w,(map_eval group ep.mul g.mem w).trans eq,
    h.up (h.word g.short w) (Nat.mul_le_mul_right b len)⟩

end

theorem schreier (h : Budget G P) (gen : Generates G Whole P b)
    {c : Fin n → Fin r} (cos : CosetWords.RightCosets G H c)
    (reps : ∀ j, ∃ y, c y = j ∧ P y k) : Generates G H P (k+b+k) := by
  obtain ⟨a,S,g⟩ := gen
  have pick (j) : ∃ w, c (evalWord G S w) = j ∧ P (evalWord G S w) k ∧
      (j = c G.one → evalWord G S w = G.one) := by
    by_cases eq : j = c G.one
    · exact ⟨[],eq.symm,h.up h.one (Nat.zero_le _),fun _ => rfl⟩
    · obtain ⟨x,e,hx⟩ := reps j
      obtain ⟨w,rfl⟩ := g.gen x trivial
      exact ⟨w,e,hx,fun u => (eq u).elim⟩
  obtain ⟨T,t⟩ := CosetWords.finite_selection _ pick
  have tran : CosetWords.Transversal G S c T := ⟨(t _).2.2 rfl,fun _ => (t _).1⟩
  have step (x l) : P (evalWord G S (CosetWords.stepWord G S c T x l)) (k+b+k) := by
    have letter : P (evalLetter G S l) b := by
      obtain ⟨i,s⟩ := l
      cases s with
      | true => exact g.short _
      | false => exact h.inv (g.short i)
    rw [CosetWords.step_eval]
    exact h.mul (h.mul (t _).2.1 letter) (h.inv (t _).2.1)
  obtain ⟨m,D,ok,all⟩ := CosetWords.schreier_by G S (fun x => g.gen x trivial)
    cos tran (fun w => P (evalWord G S w) (k+b+k)) step
  refine ⟨m,fun i => evalWord G S (D i),fun i => (ok i).1,fun i => (ok i).2,?_⟩
  intro x hx
  obtain ⟨w,e⟩ := all x hx
  exact ⟨positiveToSigned w,(evalPositive_asSigned _ _ _).trans e⟩

end SWP.Stabilize
