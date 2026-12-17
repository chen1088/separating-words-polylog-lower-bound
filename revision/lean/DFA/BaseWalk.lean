import DFA.LinearGate
import DFA.BracketTree

/-!
# Starting the walk from a single signal

Use the dictionary for conjugating words and the conjugates of the
chosen letter for the initial signal. Whenever a projection of the
letter survives, these conjugates generate the simple target.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
open NormalWords Selector
variable {I : Type} {G : I → Type} [∀ i, Group (G i)] [Fintype X]
  {a : X → ∀ i, G i} {r q n d j t : ℕ} {z : ∀ i, G i}

def baseCost (x r : ℕ) := budget x (16*2^r)

def draw (a : X → H) (r : ℕ) := (sample X (16*2^r)).map (val a)

def spread (a : X → H) (z : H) (r : ℕ) := draw (fun x => a x*z*(a x)⁻¹) r

lemma draw_cost {a : X → H} {y : H} (h : (draw a r).ok y) :
    Cost (Set.range a) (baseCost (Fintype.card X) r) y := by
  obtain ⟨w,p,rfl⟩ := h
  have e := written a (fun i => Cost.letter (Set.mem_range_self i)) w
  rw [mul_one] at e
  exact e.weaken (sample_length p)

lemma draw_close [Fintype K] (π : H →* K) (a : X → H)
    (size : Fintype.card K≤2^r) (diam : Diameter (Set.range (π ∘ a)) (2^r)) :
    Close (push π (draw a r)) := by
  let R := 16*2^r
  have lim : Fintype.card K≤2^R := size.trans (Nat.pow_le_pow_right (by decide)
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by decide))))
  have h := positive_walk (π ∘ a) R _ lim diam
  have b : Close ((sample X R).map (val (π ∘ a))) := by
    apply close_near _ _ h
    · exact_mod_cast (by unfold rate; positivity : 0<rate R)
    unfold rate R
    push_cast
    nlinarith [show (1:ℚ)≤2^r from one_le_pow₀ (by norm_num)]
  intro f u bd
  have w := b f u bd
  have e : (push π (draw a r)).avg f=((sample X R).map (val (π ∘ a))).avg f := by
    change (sample X R).avg (fun v => f (π (val a v)))=_
    apply Law.congr
    intro v _
    simp [NormalWords.val,MonoidHom.map_list_prod,List.map_map]
  rwa [e]

lemma full_close [Fintype K] (π : H →* K) (a : X → H)
    (size : Fintype.card K≤2^r) (onto : Surjective (π ∘ a)) :
    Close (push π (draw a r)) :=
  draw_close π a size (fun x => (Cost.letter (show x∈Set.range (π ∘ a) from onto x)).weaken Nat.one_le_two_pow)

lemma spread_close [Fintype K] [IsSimpleGroup K] (π : H →* K) (a : X → H)
    (size : Fintype.card K≤2^r) (onto : Surjective (π ∘ a)) {v : H} (ne : π v≠1) :
    Close (push π (spread a v r)) := by
  apply draw_close π _ size
  intro x
  apply Cost.mono (Cost.weaken (simple_diameter _ ne x) size)
  rintro _ ⟨g,rfl⟩
  obtain ⟨i,rfl⟩ := onto g
  exact ⟨i,by simp⟩

lemma simple_perfect [IsSimpleGroup H] (na : Nonabelian H) : commutator H=⊤ := by
  apply (show (commutator H).Normal from inferInstance).eq_bot_or_eq_top.resolve_left
  intro eq
  obtain ⟨x,y,ne⟩ := na
  exact ne (Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp eq (Subgroup.mem_top y)) _
      (Subgroup.mem_top x))

def pool (a : X → H) (z : H) (r n : ℕ) :=
  finalLaw (draw a r) (spread a z r) n r

variable [Fintype I] [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)]

theorem projection_list (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (na : ∀ i, Nonabelian (G i)) (all : Enough (fun _ => Set.univ) a)
    (u : ∀ i, G i) (n : ℕ) (z : ∀ i, G i) :
    ∃ w : List (∀ i, G i), w.length=(2*2^r)*(q+1) ∧
      (∀ y∈w, (pool a z r n).ok y) ∧ ∀ i, z i≠1 → ∃ y∈w, y i=u i := by
  let s := univ.filter (fun i => z i≠1)
  have hit_i (i) (h : i∈s) : (1:ℚ)/(↑(2*2^r:ℕ)) ≤
      (pool a z r n).avg (fun y => bit (y i=u i)) := by
    let π := Pi.evalMonoidHom G i
    have onto : Surjective (π ∘ a) := fun x => all i (Set.mem_univ _)
    push_cast
    exact reachable (simple_perfect (na i)) (full_close π a (size i) onto)
      (spread_close π a (size i) onto (v:=z) (mem_filter.mp h).2) n (size i) (u i)
  obtain ⟨w,len,ok,works⟩ := covers_static (pool a z r n) s (fun i y => y i=u i)
    (by positivity : 0<2*2^r) ((card_le_univ _).trans count) hit_i
  exact ⟨w,len,ok,fun i h => works _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end
end DFA.Averaging
