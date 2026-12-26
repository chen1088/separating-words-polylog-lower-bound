import SWP.S07OrbitRouting.Relations.RootRelationCost

/-! # A single readable family separating all small sets of position vectors -/
namespace SWP.RootRelations.Context.Hashes
open SWP.Signature (Vec Matrix Circuit applyMap dot)
open SWP.Wires (Wire Env Bit)
open SWP.DyadicCalendar (ceilLog)
variable {m l d b f r v K Q h t : Nat} {Ω : Type} {E : Ω → Env l}

theorem circuit {z : Ω → Vec m} (p : ∀ i, Bit E t 1 (fun x => z x i))
    (c : Circuit m h) : Bit E t (1+5*h) (fun x => c.eval (z x)) := by
  induction c with
  | zero =>
    exact Wire.mono (Bit.const _ _ 0 false) (by omega)
  | bit i => exact Wire.mono (p i) (by omega)
  | @gate k u w left right =>
    rw [Nat.mul_succ,← Nat.add_assoc 1 (5*k) 5]
    exact left.xor right

theorem equals {z : Ω → Vec d} (p : ∀ i, Bit E t h (fun x => z x i)) (y : Vec d) :
    Wire E t (h+1+d) (fun x => z x = y) := by
  have each (i) : Wire E t (h+1) (fun x => z x i = y i) := by
    apply ((p i).compare (y i).toNat).congr
    intro x
    cases z x i <;> cases y i <;> decide
  apply (Wires.all (Growth.le_two_pow d) each).congr
  exact fun x => ⟨fun w => funext w,fun e i => congrFun e i⟩

def bits (e : (Fin r × Fin v) ≃ Fin m) (z : Fin r → Fin v) : Vec m :=
  fun i => decide (z (e.symm i).1 = (e.symm i).2)

theorem bits_injective (e : (Fin r × Fin v) ≃ Fin m) {z w : Fin r → Fin v}
    (h : ∀ i, bits e z i = bits e w i) (j) : z j = w j := by
  have a := h (e (j,w j))
  simpa [bits] using a

def output (A : Matrix m) (size : A.length = d) (z : Vec m) : Vec d :=
  fun i => dot m (A.get (Fin.cast size.symm i)) z

theorem output_eq {A : Matrix m} {size : A.length = d} {z w : Vec m}
    (eq : output A size z = output A size w) : applyMap A z = applyMap A w := by
  apply List.ext_get (by simp [applyMap])
  intro i u v
  have le : i < d := by simpa [applyMap,size] using u
  simp only [applyMap,List.get_eq_getElem,List.getElem_map]
  exact congrFun eq ⟨i,le⟩

theorem output_wire {A : Matrix m} (size : A.length = d)
    (real : Signature.realizes A h) {z : Ω → Vec m}
    (p : ∀ i, Bit E t 1 (fun x => z x i)) (y : Vec d) :
    Wire E t (1+5*h+1+d) (fun x => output A size (z x) = y) := by
  apply equals
  intro i
  obtain ⟨c,e⟩ := (real _ (List.get_mem A (Fin.cast size.symm i))).2.2
  exact Wire.congr (circuit p c) (fun x => by dsimp only; rw [e]; rfl)

def Reads (B : Hashes r v K f d) (depth : Nat) :=
  ∀ {Ω : Type} {l t} (E : Ω → Env l) (z : Ω → Fin r → Fin v),
    (∀ i j, Wire E t 1 (fun x => z x i = j)) →
    ∀ h j, Wire E t depth (fun x => B.tag h (z x) = j)

def depth (b : Nat) := 12+5*b

theorem readable (big : 2 ≤ Q) (ge : K ≤ Q) (width : r*v ≤ Q^b) :
    ∃ f ≤ Q^(b+4), ∃ d ≤ Q^11, ∃ B : Hashes r v K f d,
      B.Reads (depth b * ceilLog Q) := by
  let e := Fintype.equivFin (Fin r × Fin v)
  have fit : Fintype.card (Fin r × Fin v) ≤ Q^b := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using width
  obtain ⟨k,t,le,near,dim,_,small,L,_,few,good⟩ := Signature.signature_maps big fit
  have eq := OrbitCodes.sharp le near
  subst k
  have rows (i) : (L.get i).length = t :=
    (Signature.value_length _ (fun _ => false)).symm.trans
      ((good.maps _ (List.get_mem _ i)).1 _)
  let code := Fintype.equivFin (Vec t)
  let tag := fun i z => code (output _ (rows i) (bits e z))
  have sep {s} (size : s ≤ 2*K^2) (z : Fin s → Fin r → Fin v) :
      ∃ i, ∀ j k, tag i (z j) = tag i (z k) → ∀ t, z j t = z k t := by
    obtain ⟨A,mem,h⟩ := good.hit (Nat.le_trans size
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _))) (fun i => bits e (z i))
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,fun j k eq => bits_injective e (h j k (output_eq (code.injective eq)))⟩
  let B : Hashes r v K L.length (Fintype.card (Vec t)) := ⟨tag,sep⟩
  refine ⟨L.length,few,_,?_,B,?_⟩
  · rw [show Fintype.card (Vec t) = 2^t by
      unfold Signature.Vec
      rw [Fintype.card_pi_const,Fintype.card_bool]]
    rw [show 11 = 7+4 by decide,Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt small)
      (Nat.mul_le_mul_right _ (Gate.Bound.num big (i:=7) (by decide : 80 ≤ 2^7)).le)
  intro Ω l u E z p i j
  have input (k) : Bit E u 1 (fun x => bits e (z x) k) := by
    apply (p (e.symm k).1 (e.symm k).2).congr
    intro x
    simp only [bits,decide_eq_true_eq]
  have out := output_wire (rows i) (good.maps _ (List.get_mem _ i)).2 input (code.symm j)
  have cap : 1+5*(ceilLog Q*b)+1+t ≤ depth b * ceilLog Q := by
    rw [depth,Nat.add_mul,Nat.mul_assoc 5,Nat.mul_comm b]
    have pos := DyadicCalendar.ceilLog_positive big
    omega
  exact (out.mono cap).congr (fun _ => code.eq_symm_apply)

end SWP.RootRelations.Context.Hashes
