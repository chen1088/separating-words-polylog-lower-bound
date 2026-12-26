import DFA.MatrixCircuit

/-!
# Turning a visible value into a group word

The two time slices give all constants and their conjugates.
An input question has a short word for any chosen nonidentity
output on a positive answer. Gates only require a set closed
under taking commutator preimages. We use the class diameter
to change the target after the last gate.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Sampling Selector Mixed

variable {T X : Type} [Group T] {d e n m : ℕ}

def probes (T : Type) [Group T] := chunk (layers T) 0 2

lemma constant_in (x : T) : (fun _ : T => x)∈probes T := by
  have e : (fun _ : T => x)=diag T (0+0) x := by
    funext y
    change x=MulAut.conj (y^(0+0)) x
    rw [Nat.zero_add,pow_zero,map_one,MulAut.one_apply]
  rw [e]
  exact diag_mem 0 0 (by decide) _

lemma basis (na : Nonabelian T) (diam : ClassDiameter T d) (pos : 0<d) :
    Lookup.Basis (probes T) d := ⟨constant_in,pos,diam,na⟩

def branch (P : T → Prop) (x : T) (t : T) := if P t then x else 1

def sensor (T : Type) [Group T] (e : ℕ) : Input T :=
  fun P => ∀ x : T, Sampling.Cost (probes T) e (branch P x)

lemma computed {u : T → X} (get : Lookup.Computes (probes T) e u) :
    Seen (sensor T e) 1 u := by
  intro P
  apply Depth.later
  apply Depth.atom
  intro x
  exact get (fun z => if P z then x else 1)

lemma branch_map (P : T → Prop) : ∃ f : T →* (T → T), ∀ x, f x=branch P x := by
  refine ⟨⟨⟨branch P,?_⟩,?_⟩,fun _ => rfl⟩
  · funext t
    simp [branch]
  intro u v
  funext t
  by_cases b : P t <;> simp [b,branch]

lemma branch_cost (pos : 1≤e) {P : T → Prop} {S : Set T} (cl : Rows.ClosedTargets S)
    (proof : Depth (sensor T e) n P) :
    ∀ z∈S, Sampling.Cost (probes T) (4^n*e) (branch P z) := by
  induction proof with
  | atom h =>
    rw [pow_zero,one_mul]
    exact fun z _ => h z
  | truth =>
    intro z _
    rw [pow_zero,one_mul]
    have eq : branch (fun _ => True) z=(fun _ : T => z) := by funext; simp [branch]
    rw [eq]
    exact (Sampling.Cost.letter (constant_in _)).weaken pos
  | @neg P n _ ih =>
    intro z hz
    have eq : branch (fun t => ¬P t) z=(fun _ : T => z)*(branch P z)⁻¹ := by
      funext t
      by_cases b : P t <;> simp [b,branch]
    rw [eq,pow_succ',mul_assoc]
    have le : 1≤4^n*e := Nat.mul_pos (by positivity) pos
    exact ((Sampling.Cost.letter (constant_in _)).mul (ih z hz).inv).weaken (by omega)
  | @both P Q n _ _ a b =>
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := cl z hz
    have eq : branch (fun t => P t ∧ Q t) (Sampling.bracket u v) =
        Sampling.bracket (branch P u) (branch Q v) := by
      funext t
      by_cases hp : P t <;> by_cases hq : Q t <;>
        simp [branch,hp,hq,Sampling.bracket]
    rw [eq,pow_succ',mul_assoc]
    exact (cost_bracket (a u hu) (b v hv)).weaken (by omega)
  | later _ ih =>
    rw [pow_succ',mul_assoc]
    exact fun z hz => (ih z hz).weaken (Nat.le_mul_of_pos_left _ (by decide))

lemma boost {S : Set T} (live : ∃ z∈S, z≠1) (cl : Rows.ClosedTargets S) (pos : 1≤e)
    (diam : ClassDiameter T d) {P : T → Prop} (proof : Depth (sensor T e) n P)
    (x : T) : Sampling.Cost (probes T) (d*(2+4^n*e)) (branch P x) := by
  obtain ⟨z,hz,nz⟩ := live
  obtain ⟨f,hf⟩ := branch_map P
  rw [← hf]
  apply (Sampling.Cost.project (diam z nz x) f).bind
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  have eq : f (g*z*g⁻¹)=(fun _ : T => g)*branch P z*(fun _ : T => g)⁻¹ := by
    rw [hf]
    funext t
    by_cases b : P t <;> simp [b,branch]
  rw [eq]
  have one := Sampling.Cost.letter (constant_in g)
  exact ((one.mul (branch_cost pos cl proof z hz)).mul one.inv).weaken (by omega)

end
end DFA.Revision.Circuit
