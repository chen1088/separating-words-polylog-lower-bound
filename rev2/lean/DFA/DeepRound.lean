import DFA.AllSections

/-!
# The small permutation comparison as a binary-code update

After preparation, the same pair compares all homomorphisms into a
symmetric group on at most D points, without a surjectivity condition.
One normal replacement suffices for all these homomorphisms.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Equiv Phases NormalWords Descent Assembly Sampling

variable {X G : Type} [Group G] [Fintype G] {D r E n : ℕ}

def label (y : X) (w : Tape) : Physical.Tape X := w.map (Option.map (fun _ => y))

lemma read_label (a : X → G) (x y : X) (w : Tape) (i : ℕ) :
    Stream.observed (Stream.orbit (Stream.clock a x) (Stream.delta a x)) i (label y w) =
    play (turn i (route (Stream.clock a x) (Stream.delta a x y))) w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [show label y (b::w)=b.map (fun _ => y)::label y w from rfl,
      Stream.observed,ih,play,turn_add]
    cases b <;> simp [Physical.slot,turn,route,Stream.orbit]

lemma compare (a : X → G) (x y : X) (w : Tape) :
    val a ((label y w).map (Stream.fill x)) * (val a (List.replicate w.length x))⁻¹ =
      (output (Stream.clock a x) w (Stream.delta a x y)).val := by
  have l : (label y w).length=w.length := List.length_map _
  have h := Stream.compare_actual a x (label y w)
  rwa [l,read_label,turn_zero] at h

lemma distinct {x y : X} (ne : x≠y) {w : Tape} (v : Live w) :
    List.replicate w.length x ≠ (label y w).map (Stream.fill x) := by
  intro eq
  have mem : y ∈ (label y w).map (Stream.fill x) :=
    List.mem_map.mpr ⟨some y,List.mem_map.mpr ⟨some (),v,rfl⟩,rfl⟩
  rw [← eq] at mem
  exact ne (List.mem_replicate.mp mem).2.symm

def AllActions {P : Type} [Group P] (D : ℕ) (H U : Subgroup P) :=
  ∀ n≤D, ∀ f : H →* Sym n, ∀ x : H, x.val∈U → f x=1

lemma all_actions {P : Type} [Group P] {H U : Subgroup P}
    (h : ∀ f : H →* Sym D, ∀ x : H, x.val∈U → f x=1) :
    AllActions D H U := by
  intro n le f x hx
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α:=Fin n) (β:=Fin D) (by
    rw [Fintype.card_fin,Fintype.card_fin]; exact le)
  let e := Equiv.ofInjective i i.injective
  apply Perm.extendDomainHom_injective e
  rw [map_one]
  exact h ((Perm.extendDomainHom e).comp f) x hx

theorem round (c : Config D (periodLog r) E) (C : State r) :
    Achieve C (fee r (deepBits (periodLog r) E)) (AllActions D) := by
  obtain ⟨A,cost,ready,equal⟩ := warm 0 C
  obtain ⟨w,len,live,ok⟩ := deep_tape c
  let p := List.replicate w.length A.x
  let q := (label A.y w).map (Stream.fill A.x)
  have eq : p.length=q.length := by simp [p,q,label]
  obtain ⟨words,inj,same,price,works⟩ := quotient_replacement (window r) (inputLog r)
    (ambient r) _ (population r) (fun z => A.read z) A.x p q (distinct A.ne live) eq
  have lp : p.length≤2^deepBits (periodLog r) E := List.length_replicate.trans_le len
  have total := price.trans (walk_cost A.small lp)
  have step (z : Tests r) :
      let H := A.diff z
      let V := differences (val (A.read z) ∘ words) 0
      Below H V ∧ AllActions D H V := by
    obtain ⟨sub,norm,kill⟩ := works z (Finset.mem_univ _)
    refine ⟨.step .same sub norm,all_actions ?_⟩
    intro f x hx
    have vis : Invisible (A.diff z) (val (A.read z) q * (val (A.read z) p)⁻¹) f.range := by
      dsimp only [q,p]
      rw [compare]
      intro π _ _
      apply Subtype.ext
      have small : Fintype.card (Fin (points r))≤2^periodLog r := by
        rw [Fintype.card_fin,points,periodLog]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have b : Fintype.card (A.diff z) ≤ 2^(2^periodLog r) :=
        (Fintype.card_le_of_injective _ (A.diff z).subtype_injective).trans (ambient_any r _)
      exact ok _ small (A.diff z) (same_card _ _ _ b)
        (A.read z A.x) (diff_normal (A.read z) A.x (letter_mem (A.read z) A.x))
        (fun i hi => ready z i (hi.trans (fit r 0)))
        (f.range.subtype.comp π) (Stream.delta (A.read z) A.x A.y)
    exact congrArg Subtype.val
      ((kill f.range vis).on_element f.rangeRestrict f.rangeRestrict_surjective x hx)
  obtain ⟨B,time,h⟩ := accept_code A words inj same total (Q:=AllActions D) step
  have u := fee_sum r 0 (deepBits (periodLog r) E)
  simp only [surcharge,Nat.zero_pow (by decide : 0<2),Nat.mul_zero,Nat.add_zero] at u
  refine ⟨B,(cost.trans time).mono u,?_⟩
  intro z
  rw [← equal]
  exact h z

theorem bounded_round (c : Config D (periodLog r) E)
    (fit : E*E≤periodLog r+1) (C : State r) :
    Achieve C (5000000000*(r+1)^2) (AllActions D) := by
  apply (round c C).weaken
  unfold fee
  apply (Nat.add_le_add_left (deep_cost c fit) _).trans
  unfold periodLog
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2)]

end
end DFA.Deep
