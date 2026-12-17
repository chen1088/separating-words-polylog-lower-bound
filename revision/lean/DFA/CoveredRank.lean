import DFA.RankExtrema

/-!
# The lower comparison for ranks

Use the universal block D as prefix and after each encoded
letter. Every short word divides D, so its image must be at
least as large as the state cost of the original pair. Padding
preserves this implication.
-/
namespace DFA.Revision.Rank
noncomputable section
open Classical Tour
universe u
variable {n m d k : ℕ} {b : Bool} {x y : Word}

def shrink (n d : ℕ) := (n-blockLength d)/(blockLength d+1)

lemma fits (pos : 1≤shrink n d) :
    blockLength d + (1+blockLength d)*shrink n d ≤ n := by
  have h := Nat.div_mul_le_self (n-blockLength d) (blockLength d+1)
  have big : blockLength d≤n := by
    by_contra! bad
    rw [shrink,Nat.sub_eq_zero_of_le bad.le,Nat.zero_div] at pos
    omega
  rw [← shrink,Nat.mul_comm,Nat.add_comm _ 1] at h
  omega

theorem code (p : Pair b m x y) (pos : 1≤d)
    (room : blockLength d+(1+blockLength d)*m≤n) :
    ∃ X Y : Word, Pair b n X Y ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (X ∈ A.accepts ↔ Y ∈ A.accepts) →
        ∀ z : Word, z.length≤d → Search.price x y≤wordRank A z := by
  obtain ⟨ne,hx,hy,same⟩ := p
  obtain ⟨D,len,all⟩ := block pos
  let L := blockLength d+(1+blockLength d)*m
  let pad := List.replicate (n-L) false
  have result (w : Word) (h : w.length=m) : (substitute D w++pad).length=n := by
    rw [List.length_append,substitute_length,h,len,List.length_replicate]
    exact Nat.add_sub_of_le room
  refine ⟨_,_,⟨?_,result _ hx,result _ hy,?_⟩,?_⟩
  · exact fun e => ne (substitute_inj D (List.append_cancel_right e))
  · intro h a
    simp only [substitute,List.count_append,ShortWords.counts,same h a,hx,hy]
  intro σ _ A sep z hz
  obtain ⟨l,r,e⟩ := all z hz
  have small : wordRank A D ≤ wordRank A z := by
    rw [e]; exact wordRank_factor A l z r
  by_contra! lt
  have law := (Search.price_iff ne (hx.trans hy.symm)).mp lt
  have eq := law.small_image A D small
  apply sep
  rw [mem_accepts,mem_accepts,eval,evalFrom_of_append,evalFrom_of_append]
  exact iff_of_eq (congrArg (fun s => A.evalFrom s pad∈A.accept) eq)

theorem lower (b : Bool) (pos : 1≤d) (big : 1≤shrink n d) :
    ordinary b (shrink n d) ≤ maximum b n d := by
  apply ordinary_le.mpr
  intro x y p
  obtain ⟨X,Y,v,need⟩ := code.{0} p pos (fits big)
  obtain ⟨σ,f,A,sep,z,hz,h⟩ := rank_le.mp le_rfl X Y v
  exact (price_iff p.1 (p.2.1.trans p.2.2.1.symm)).mpr ((need σ A sep z hz.le).trans h)

theorem balanced (pos : 1≤d) (big : 2≤shrink n d) :
    ∃ X Y : Word, Pair true n X Y ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (X ∈ A.accepts ↔ Y ∈ A.accepts) →
        ∀ z : Word, z.length≤d → Search.states (shrink n d)≤wordRank A z := by
  obtain ⟨ne,hx,hy,same⟩ := Search.pair_valid big
  exact code (b:=true) ⟨ne,hx,hy,fun _ => same⟩ pos (fits (by omega))

theorem endpoint (b : Bool) (n : ℕ) (hn : 2≤n) :
    maximum b n (Nat.log 2 n)≤2 := by
  apply rank_le.mpr
  rintro x y ⟨ne,hx,_,_⟩
  rw [← hx]
  exact prefix_rank_log ne (hn.trans_eq hx.symm)

end
end DFA.Revision.Rank
