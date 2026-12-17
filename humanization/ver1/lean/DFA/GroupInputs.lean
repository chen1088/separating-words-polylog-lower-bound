import DFA.Comparison
import DFA.NaturalInverse
import DFA.BoundedInverse

/-!
# Natural masks and the outer automorphism and diameter estimates
-/

/-! Reading signed names on the enlarged dictionary back into the
original alphabet, with a single literal word for each name. -/
namespace DFA.Stream
noncomputable section
open Classical NormalWords Sampling Inverting Selector Bounds
variable {I X Y : Type} {F : I → Type} [∀ i, Group (F i)] {n b : ℕ}

def listAt (i : Marked X F) : X → F i.1 := i.2.val

lemma dict_cost (D : Y → List X) (bd : ∀ j, (D j).length≤b)
    {z : ∀ i : Marked X F, F i.1}
    (c : Cost (Set.range (mark (listAt (F:=F)) D)) n z) :
    ∃ w : Signed X, w.length≤n*b ∧ ∀ i : Marked X F, val (signs (listAt i)) w=z i := by
  let a (x : X) (i : Marked X F) := listAt i x
  have h : Cost (Set.range a) (n*b) z := by
    apply c.bind
    rintro _ ⟨j,rfl⟩
    have e : mark listAt D j=val a (D j) := by
      funext i
      rw [evaluate]; rfl
    rw [e]
    apply (written a (B:=Set.range a) (e:=1) (fun x => Cost.letter ⟨x,rfl⟩) _).weaken
    simpa using bd j
  obtain ⟨w,len,hw⟩ := spell h
  refine ⟨w,len,fun i => ?_⟩
  rw [← hw,evaluate_signs]
  rfl

theorem as_book (D : Y → List X) (bd : ∀ j, (D j).length≤b)
    (β : ∀ i : Marked X F, MulAut (F i.1))
    (cost : ∀ z : ∀ j, F j, Cost (Set.range (mark listAt D)) n (fun i => β i (z i.1))) :
    Nonempty (Book X F (n*b)) := by
  let label (i : I) (a : X → F i) : MulAut (F i) :=
    if h : Full a then β ⟨i,a,h⟩ else 1
  refine ⟨label,?_⟩
  intro i z
  obtain ⟨w,bound,h⟩ := dict_cost D bd (cost (Pi.mulSingle i z))
  refine ⟨w,bound,?_,?_⟩
  · intro a ha
    have eq := h ⟨i,a,ha⟩
    simpa only [listAt,Pi.mulSingle_eq_same,label,dif_pos ha] using eq
  intro j ne a ha
  have eq := h ⟨j,a,ha⟩
  simpa only [listAt,Pi.mulSingle_eq_of_ne ne.symm,map_one] using eq

end
end DFA.Stream

/-! One set of signed names for all the natural degrees. -/
namespace DFA.Stream
noncomputable section
open Classical NormalWords Sampling Selector Bounds Ranking Recognition
variable {X : Type} {r s k : ℕ}

abbrev Natural (k : ℕ) (i : Degree k) := A i.val.val

def Diameters (k s : ℕ) :=
  ∀ n, 10≤n → n≤k → ∀ S : Set (A n), Subgroup.closure S=⊤ → Diameter S (2^s)

lemma natural_top (i : Degree k) : i.val.val≤k := Nat.le_of_lt_succ i.val.isLt

def extend (z : ∀ i, Natural k i) (n : ℕ) : A n :=
  if p : 10≤n ∧ n≤k then z ⟨⟨n,Nat.lt_succ_of_le p.2⟩,p.1⟩ else 1

lemma extend_at (z : ∀ i, Natural k i) (i : Degree k) : extend z i.val.val=z i := by
  unfold extend
  rw [dif_pos (And.intro i.property (natural_top i))]

variable [Fintype X]

lemma alt_count (alphabet : Fintype.card X≤2^r) (scale : k≤2^r) (diam : Diameters k s) :
    Fintype.card (Marked X (Natural k))≤2^(2^(3*r+2)) := by
  apply le_trans _ (natural_count (d:=2^s) alphabet scale)
  rw [Fintype.card_sigma,Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro j _
  exact Fintype.card_subtype_mono _ _ (fun a ha => diam _ j.property (natural_top j) _ ha)

theorem natural_book (alphabet : Fintype.card X≤2^r) (large : 10≤k)
    (scale : k≤2^r) (diam : Diameters k s) :
    ∃ m≤2^(243000*(r+1)^2+330*s), Nonempty (Book X (Natural k) m) := by
  have big : 2^r≤2^(3*r+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have count := alt_count alphabet scale diam
  let n (i : Marked X (Natural k)) := i.1.val.val
  have lo (i) : 10≤n i := i.1.property
  have hi (i) : n i≤k := natural_top i.1
  have env := natural_sampler _ large lo hi
  obtain ⟨D,_,bd,has⟩ := env.enlarge count listAt
    (fun i => diam _ (lo i) (hi i) _ i.2.property)
  let Y := Alphabet X (Fin (k+1)) (120*k^4) (2^(3*r+2)) (k*k)
  obtain ⟨sx,sk⟩ := fit (Fintype.card Y) k
  obtain ⟨β,h⟩ := natural_labels count large lo hi has sx sk
  have fee := natural_fee (alphabet.trans big) (scale.trans big) le_rfl (le_refl (2^s))
    (y:=Fintype.card Y) letters
  rw [show 27000*(3*r+2+1)^2=243000*(r+1)^2 by ring] at fee
  refine ⟨_,fee,as_book D bd (fun i => back (β i)) fun z => ?_⟩
  have p := h (extend z)
  simp only [n,extend_at] at p
  exact p

end
end DFA.Stream

/-! The starting Cayley diameter is the only group-specific
hypothesis in natural degree. -/
namespace DFA.Stream
noncomputable section
open Physical Sampling Inverting Bounds Ranking Alt
variable {X : Type} [Fintype X] {R r l c s k : ℕ}

theorem natural_mask (pos : 0<R) (period : R≤2^r) (cut : 64*(r+1)≤c) (le : r≤l)
    (letters : Fintype.card X≤2^l) (low : 10≤k) (high : k≤2^l) (diam : Diameters k s) :
    Comparison X (Natural k) R c (altCost l s) := by
  have big : 2^l ≤ 2^(2*l+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eight (i : Degree k) : 8 ≤ i.val.val := (by decide : 8≤10).trans i.property
  letI simple (i : Degree k) : IsSimpleGroup (Natural k i) :=
    alt_simple (by rw [Fintype.card_fin]; exact eight i)
  obtain ⟨pulses,alphabet⟩ := shifted_size letters
    (period.trans (Nat.pow_le_pow_right (by decide) le))
  obtain ⟨m,b,⟨B⟩⟩ := natural_book pulses low (high.trans (room l)) diam
  obtain ⟨u,bound,P,fixed,ok⟩ := natural_universal s alphabet low (high.trans (room l))
  have inv : Inverses (Lifted X (viewSize R)) (Natural k)
      (2^(13778910*(2*l+3+1)^3+330*s)) :=
    ⟨u,bound,P,fixed,fun i a gen =>
      ok _ i.property (natural_top i) a (diam _ i.property (natural_top i) _ gen)⟩
  let L := fun i => Classical.choice (natural_kit (eight i) ((natural_top i).trans (high.trans big)))
  exact (given_book B L pos period cut (degree_size high) (by omega)
    (letters.trans big) b inv).weaken (alt_fee le s)

end
end DFA.Stream

/-! The group estimates used in the one-step construction.
The proofs in DFA.Paper supply them from the cited group data.
The primitive-action condition is listed separately in PrimitiveInput. -/
namespace DFA.Assembly
noncomputable section
open Classical Stream Sampling Phases

/-- Consequence of Kohl's outer automorphism estimate. The kernel
of the projection onto the outer automorphism group consists of
inner automorphisms. -/
def OuterBound :=
  ∀ S : Type, ∀ [Group S] [Fintype S] [IsSimpleGroup S], Nonabelian S →
    ∀ b, Fintype.card S≤2^b → ∃ O : Type, ∃ _ : Group O, ∃ _ : Fintype O,
      Fintype.card O≤2*b ∧ ∃ p : MulAut S →* O, p.ker ≤ MulAut.conj.range

/-- The Helfgott–Seress diameter estimate in a uniform dyadic form.
The constant can absorb all exceptional small degrees. -/
def DiameterBound (c : ℕ) :=
  ∀ a : ℕ, Diameters (2^a) (c*(a+1)^4*(Nat.log 2 (a+1)+1))

end
end DFA.Assembly
