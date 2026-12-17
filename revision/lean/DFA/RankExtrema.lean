import DFA.UniversalBlock

/-!
# State and rank extrema

Use the least bound that works for every pair. In a rank bound
the separator can have arbitrarily many states, and one word of
length d must have small image. The Boolean parameter restricts
the pairs to balanced ones when set to true.
-/
namespace DFA.Revision.Rank
noncomputable section
open Classical PrefixImages

variable {n m d k : ℕ} {b : Bool} {x y : Word}

def Pair (b : Bool) (n : ℕ) (x y : Word) :=
  x≠y ∧ x.length=n ∧ y.length=n ∧ (b=true → ∀ a : Bool, x.count a=y.count a)

def ByStates (k : ℕ) (x y : Word) :=
  ∃ (σ : Type) (_ : Fintype σ) (A : DFA Bool σ),
    ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) ∧ Fintype.card σ≤k

def ByRank (d k : ℕ) (x y : Word) :=
  ∃ (σ : Type) (_ : Fintype σ) (A : DFA Bool σ),
    ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) ∧
    ∃ z : Word, z.length=d ∧ wordRank A z≤k

lemma states_cap (h : x≠y) (len : x.length≤n) : ByStates (n+2) x y := by
  refine ⟨_,inferInstance,path x,?_,?_⟩
  · rw [PrefixImages.accepts,PrefixImages.accepts]
    exact fun e => h (e.mp rfl).symm
  rw [Fintype.card_option,Fintype.card_coe]
  have le := List.toFinset_card_le x.inits
  rw [List.length_inits] at le
  omega

lemma rank_cap (n d : ℕ) (b : Bool) :
    ∃ k, ∀ x y, Pair b n x y → ByRank d k x y := by
  refine ⟨(n+1-d)/2^d+1,?_⟩
  rintro x y ⟨ne,hx,_,_⟩
  rw [← hx]
  exact prefix_rank_bound ne d

lemma ordinary_cap (n : ℕ) (b : Bool) :
    ∃ k, ∀ x y, Pair b n x y → ByStates k x y :=
  ⟨n+2,fun _ _ p => states_cap p.1 p.2.1.le⟩

lemma upto_cap (n : ℕ) :
    ∃ k, ∀ x y : Word, x≠y → x.length≤n → y.length≤n → ByStates k x y :=
  ⟨n+2,fun _ _ ne le _ => states_cap ne le⟩

def maximum (b : Bool) (n d : ℕ) := Nat.find (rank_cap n d b)
def ordinary (b : Bool) (n : ℕ) := Nat.find (ordinary_cap n b)
def atMost (n : ℕ) := Nat.find (upto_cap n)

theorem rank_le : maximum b n d≤k ↔ ∀ x y, Pair b n x y → ByRank d k x y := by
  refine ⟨?_,Nat.find_min' (rank_cap n d b)⟩
  intro le x y p
  obtain ⟨σ,f,A,h,z,e,w⟩ := Nat.find_spec (rank_cap n d b) x y p
  exact ⟨σ,f,A,h,z,e,w.trans le⟩

theorem ordinary_le : ordinary b n≤k ↔ ∀ x y, Pair b n x y → ByStates k x y := by
  refine ⟨?_,Nat.find_min' (ordinary_cap n b)⟩
  intro le x y p
  obtain ⟨σ,f,A,h,w⟩ := Nat.find_spec (ordinary_cap n b) x y p
  exact ⟨σ,f,A,h,w.trans le⟩

theorem atMost_le :
    atMost n≤k ↔ ∀ x y : Word, x≠y → x.length≤n → y.length≤n → ByStates k x y := by
  refine ⟨?_,Nat.find_min' (upto_cap n)⟩
  intro le x y ne hx hy
  obtain ⟨σ,f,A,h,w⟩ := Nat.find_spec (upto_cap n) x y ne hx hy
  exact ⟨σ,f,A,h,w.trans le⟩

lemma price_iff (ne : x≠y) (e : x.length=y.length) :
    ByStates k x y ↔ Search.price x y≤k := by
  constructor
  · rintro ⟨σ,f,A,h,w⟩
    exact le_of_not_gt (fun l => h (((Search.price_iff ne e).mp l).accepts_iff A w))
  intro le
  obtain ⟨A,h⟩ := (Search.price_automata ne e).1
  exact ⟨_,inferInstance,A,h,(Fintype.card_fin _).le.trans le⟩

theorem ordinary_eq (n : ℕ) : ordinary false n=separationNumber n := by
  apply le_antisymm
  · apply ordinary_le.mpr
    rintro x y ⟨ne,hx,hy,_⟩
    exact (price_iff ne (hx.trans hy.symm)).mpr (Search.price_le ne hx hy)
  by_contra! lt
  obtain ⟨x,y,ne,hx,hy,h⟩ := separation_automata.mp lt
  obtain ⟨σ,f,A,sep,w⟩ := (ordinary_le.mp le_rfl) x y
    (show Pair false n x y from ⟨ne,hx,hy,by simp⟩)
  exact sep ((law_iff_automata.mpr h).accepts_iff A w)

lemma exact_le (n : ℕ) : separationNumber n≤atMost n := by
  rw [← ordinary_eq,ordinary_le]
  exact fun _ _ p => (atMost_le.mp le_rfl) _ _ p.1 p.2.1.le p.2.2.1.le

/-- Allowing any length through d gives exactly the same threshold. -/
theorem upto_rank : maximum b n d≤k ↔ ∀ x y, Pair b n x y →
    ∃ (σ : Type) (_ : Fintype σ) (A : DFA Bool σ),
      ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) ∧
      ∃ z : Word, z.length≤d ∧ wordRank A z≤k := by
  rw [rank_le]
  constructor
  · intro h x y p
    obtain ⟨σ,f,A,sep,z,e,w⟩ := h x y p
    exact ⟨σ,f,A,sep,z,e.le,w⟩
  intro h x y p
  obtain ⟨σ,f,A,sep,z,e,w⟩ := h x y p
  let q := List.replicate (d-z.length) false
  refine ⟨σ,f,A,sep,z++q,?_,(wordRank_factor A [] z q).trans w⟩
  rw [List.length_append,List.length_replicate]
  omega

end
end DFA.Revision.Rank
