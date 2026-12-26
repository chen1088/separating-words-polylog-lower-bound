import SWP.S05SimpleGroups.ParallelCount

/-! # A bounded-depth gate for every value of a finite sum -/

namespace SWP.Wires
open SWP.PositiveWalk SWP.Sampling SWP.Gate
open SWP.Probability (sumFin)
variable {l t h a i j k n : Nat} {Ω : Type} {P : Ω → Prop} {B : Test l}
variable {E : Ω → Env l}
variable {p q : Row Ω}

theorem ones_map {α β : Type} (D : β → Ω → Bool) (x : Ω) (f : α → β) (xs : List α) :
    ones D x (xs.map f) = ones (fun i => D (f i)) x xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,ones,ih]; rfl

theorem enumerate (a : Nat) :
    ∃ xs : List (Fin a), xs.length = a ∧
      ∀ (D : Fin a → Ω → Bool) x, ones D x xs = sumFin a (fun i => (D i x).toNat) := by
  induction a with
  | zero => exact ⟨[],rfl,fun _ _ => rfl⟩
  | succ a ih =>
    obtain ⟨xs,e,f⟩ := ih
    refine ⟨Fin.last a :: xs.map Fin.castSucc,?_,?_⟩
    · rw [List.length_cons,List.length_map,e]
    · intro D x
      rw [ones,ones_map,f,Probability.sumFin_succ,Nat.add_comm]

theorem count {D : Fin a → Ω → Bool} (fit : a ≤ 2^k)
    (bits : ∀ i, Bit E t h (D i)) (j : Nat) :
    Wire E t (depth h k) (fun x => sumFin a (fun i => (D i x).toNat) = j) := by
  obtain ⟨xs,e,f⟩ := enumerate (Ω:=Ω) a
  exact (count_list bits xs (Nat.le_trans (Nat.le_of_eq e) fit) j).congr
    (fun x => by rw [f])

theorem card {P : Fin a → Ω → Prop} (fit : a ≤ 2^k)
    (p : ∀ i, Wire E t h (P i)) (dec : ∀ x, DecidablePred (fun i => P i x)) (j : Nat) :
    Wire E t (depth h k) (fun x => @coreCard a (fun i => P i x) (dec x) = j) := by
  let D := fun i x => @decide (P i x) (dec x i)
  have bits : ∀ i, Bit E t h (D i) := fun i => (p i).congr (fun x =>
    ⟨@decide_eq_true _ (dec x i),@of_decide_eq_true _ (dec x i)⟩)
  apply (count fit bits j).congr
  intro x
  let _ := dec x
  have e : sumFin a (fun i => (D i x).toNat) = @coreCard a (fun i => P i x) (dec x) := by
    apply Probability.sumFin_congr
    intro i
    change (@decide (P i x) (dec x i)).toNat = @ite Nat (P i x) (dec x i) 1 0
    cases dec x i <;> rfl
  rw [e]

/-! ## Exact counts and invariance under a change of model -/

theorem depth_eq (h k : Nat) : depth h k = h+42*k+13 := by
  rw [depth,Nat.mul_add 11,Nat.mul_one,← Nat.mul_assoc,Nat.add_right_comm h 1 (20*k),
    ← Nat.add_assoc _ 11, Nat.add_right_comm _ 11 (11*2*k),Nat.add_right_comm _ 1 (11*2*k),
    Nat.add_assoc h (20*k),← Nat.add_mul]

theorem exact_count {P : Fin a → Ω → Prop} (fit : a ≤ 2^k)
    (p : ∀ i, Wire E t h (P i)) (dec : ∀ x, DecidablePred (fun i => P i x)) (j : Nat) :
    Wire E t (h+42*k+13) (fun x => @coreCard a (fun i => P i x) (dec x) = j) := by
  rw [← depth_eq]
  exact card fit p dec j

theorem invariant {e f : Env l} {π : Fin e.n → Fin f.n} (hom : KernelTests.Hom e.G f.G π)
    (inj : ∀ i j, π i = π j → i = j) (matchX : ∀ i, π (e.X i) = f.X i) (B : Test l) :
    e.TrueAt B ↔ f.TrueAt B := by
  induction B with
  | eq p q =>
    have eq (p) : π (e.get p) = f.get p := CosetWords.map_eval _ _ _ hom _ _ matchX p
    change e.get p = e.get q ↔ f.get p = f.get q
    rw [← eq,← eq q]
    exact ⟨congrArg π,inj _ _⟩
  | neg p ih => exact ⟨fun h a => h (ih.mpr a),fun h a => h (ih.mp a)⟩
  | both p q ih jh =>
    exact ⟨fun h => ⟨ih.mp h.1,jh.mp h.2⟩,fun h => ⟨ih.mpr h.1,jh.mpr h.2⟩⟩

end SWP.Wires
