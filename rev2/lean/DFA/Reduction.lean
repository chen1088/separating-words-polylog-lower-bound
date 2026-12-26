import DFA.CosetWords

/-!
# A sequence of low-rank corrections

The reduction is defined on all matrices. On a group element
each correction and the final remainder have rank change at most
two. On an arbitrary matrix, successful decoding of the corrections
and the remainder certifies a factorization. The second assertion
does not require any prior membership test.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit
open DFA.Schedule

variable {F I G Y : Type} [Field F] [Fintype I] [DecidableEq I]
  [Group G] {τ : G →* Square I F} {l u d : ℕ} {A : Input Y} {v : Y → Square I F}

def CheapStep (R : Square I F → Square I F) (u : ℕ) :=
  ∀ (Y : Type) (A : Input Y) (d : ℕ) (M : Y → Square I F), 1≤d → Entries A d M →
    Entries A (d+u) (fun y => R (M y))

structure Reduction (τ : G →* Square I F) (l u : ℕ) where
  step : ℕ → Square I F → Square I F
  stage : ℕ → G → Prop
  initial : ∀ x, stage 0 x
  last : ∀ x, stage l x → Update (Fin 2) (τ x)
  valid : ∀ i<l, ∀ x, stage i x → ∃ a : Letter τ,
    τ a.val=step i (τ x) ∧ stage (i+1) (a.val*x)
  price : ∀ i<l, CheapStep (step i) u

namespace Reduction
variable (R : Reduction τ l u)

def state (M : Square I F) : ℕ → Square I F
  | 0 => M
  | i+1 => R.step i (state M i)*state M i

def written (i : ℕ) (M : Square I F) : Square I F :=
  if i<l then R.step i (R.state M i) else R.state M l

def direct (l i : ℕ) (a : Letter τ) := if i<l then flip a else a

lemma stage_at (x : G) (i : ℕ) (le : i≤l) :
    ∃ y, R.stage i y ∧ R.state (τ x) i=τ y := by
  induction i with
  | zero => exact ⟨x,R.initial _,rfl⟩
  | succ i ih =>
    obtain ⟨y,hy,e⟩ := ih (by omega)
    obtain ⟨a,ha,k⟩ := R.valid i le y hy
    exact ⟨_,k,by rw [state,e,← ha,map_mul]⟩

lemma valid_all (x : G) (i : ℕ) : ∃ a : Letter τ, R.written i (τ x)=τ a.val := by
  by_cases hi : i<l
  · obtain ⟨y,hy,e⟩ := R.stage_at x i hi.le
    obtain ⟨a,ha,_⟩ := R.valid i hi y hy
    exact ⟨a,by rw [written,if_pos hi,e,ha]⟩
  obtain ⟨y,hy,e⟩ := R.stage_at x l le_rfl
  exact ⟨⟨y,R.last y hy⟩,by rw [written,if_neg hi,e]⟩

theorem reconstruct (M : Square I F) (a : ℕ → Letter τ)
    (h : ∀ i<l+1, R.written i M=τ (a i).val) :
    τ (product (word (fun i => direct l i (a i))) (l+1))=M := by
  let f := word (fun i => direct l i (a i))
  have prev (i : ℕ) (le : i≤l) : τ (product f i)*R.state M i=M := by
    induction i with
    | zero => rw [product_zero,state,map_one,one_mul]
    | succ i ih =>
      have e := h i (by omega)
      have hi : i<l := le
      rw [written,if_pos hi] at e
      have val : f i=(a i).val⁻¹ := by simp [f,word,direct,hi,flip]
      rw [product_next,map_mul,val,state,e,mul_assoc,← mul_assoc (τ ((a i).val⁻¹)),← map_mul,
        inv_mul_cancel,map_one,one_mul,ih hi.le]
  have endval : f l=(a l).val := by simp [f,word,direct]
  have last := h l (Nat.lt_succ_self _)
  rw [written,if_neg (lt_irrefl _)] at last
  change τ (product f (l+1))=M
  rw [product_next,endval,map_mul,← last,prev l le_rfl]

def time (I F : Type) [Fintype I] [Fintype F] (d l u : ℕ) := d+l*(u+pace I F)

variable [Fintype F]

lemma state_cost (pos : 1≤d) (h : Entries A d v) (i : ℕ) (le : i≤l) :
    Entries A (time I F d i u) (fun y => R.state (v y) i) := by
  induction i with
  | zero => simpa only [time,zero_mul,add_zero,state] using h
  | succ i ih =>
    have prior := ih (by omega)
    have next := R.price i le Y A _ _ (by unfold time; omega) prior
    have combined := next.mul (prior.more (Nat.le_add_right _ u))
    apply (combined.more ?_).transport (fun _ => by rw [state])
    unfold time
    rw [Nat.succ_mul]
    omega

lemma visible (pos : 1≤d) (h : Entries A d v) (i : ℕ) :
    Entries A (time I F d l u) (fun y => R.written i (v y)) := by
  by_cases hi : i<l
  · have prev := R.state_cost pos h i hi.le
    have next := R.price i hi Y A _ _ (by unfold time; omega) prev
    apply (next.more ?_).transport (fun _ => by rw [written,if_pos hi])
    have le := Nat.mul_le_mul_right (u+pace I F) hi
    rw [Nat.succ_mul] at le
    unfold time
    omega
  exact (R.state_cost pos h l le_rfl).transport (fun _ => by rw [written,if_neg hi])

end Reduction
end
end DFA.Revision.MatrixGroup
