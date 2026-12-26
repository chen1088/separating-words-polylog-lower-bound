import SWP.Foundations.Iteration
import SWP.S02Identities.Transfer
namespace SWP
open Letter

def block (a : Letter) : Nat → Word
  | 0 => []
  | n+1 => a :: block a n

theorem block_length (a : Letter) (n : Nat) : (block a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem run_block {Q : Type} (t : Table Q) (p : Q) (a : Letter) (n : Nat) :
    run t p (block a n) = walk (fun q => t q a) p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [block, run, ih]
    exact (walk_add (fun q => t q a) p 1 n).symm.trans
      (congrArg (walk (fun q => t q a) p) (Nat.add_comm 1 n))

def baseline (k : Nat) := k + period k + k

/-- A factorial-length witness for the existence lemma. -/
theorem witness (k : Nat) : ∃ u v : Word, TIdentity k u v ∧
    u.length = baseline k ∧ v.length = baseline k := by
  let u := block x k ++ (block x (period k) ++ block y k)
  let v := block x k ++ (block y (period k) ++ block y k)
  have neq : u ≠ v := by
    intro e
    have h := strip_left (block x k) (u := block x (period k) ++ block y k)
      (v := block y (period k) ++ block y k) e
    have pos := period_pos k
    generalize eperiod : period k = d at pos h
    cases d with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ d =>
      have he : x = y := (List.cons.inj (show x :: (block x d ++ block y k) =
        y :: (block y d ++ block y k) from h)).1
      cases he
  refine ⟨u, v, ⟨neq, ?_⟩, ?_, ?_⟩
  · intro t p
    unfold u v
    rw [run_append, run_append, run_append, run_append]
    simp only [run_block]
    rw [← walk_add (fun q => t q x) p k (period k), periodic,
      ← walk_add (fun q => t q y) _ (period k) k, Nat.add_comm (period k), periodic]
  · unfold u baseline
    rw [len_append, len_append, block_length, block_length, block_length, Nat.add_assoc]
  · unfold v baseline
    rw [len_append, len_append, block_length, block_length, block_length, Nat.add_assoc]

theorem permutation_identity_exists (k : Nat) :
    ∃ u v : Word, SIdentity k u v ∧ u.length = baseline k ∧ v.length = baseline k := by
  obtain ⟨u,v,h,hu,hv⟩ := witness k
  exact ⟨u,v,⟨h.1,fun s _ => h.2 s⟩,hu,hv⟩

end SWP
