import DFA.ListAccounting
import DFA.ExtendList

/-!
# The diameter bound from the estimate for transitive groups
-/

/-! One creation followed by arbitrarily many extensions paying only
the polynomial radius of splitting. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {H B t u : ℕ} {A C : Finset E}

def Supply (S : Set (Perm E)) (t : ℕ) (A : Finset E) : Prop :=
  ∃ d f l, 9*A.card ≤ 10*d ∧ d.factorial ≤ 2*f ∧
    f ≤ Fintype.card (fixedBall S l A)^5 ∧ 2*l ≤ 2^t

lemma Supply.mono (q : Supply S t A) (le : t ≤ u) : Supply S u A := by
  obtain ⟨d,f,l,x,y,z,w⟩ := q
  exact ⟨d,f,l,x,y,z,w.trans (Nat.pow_le_pow_right (by decide) le)⟩

lemma make_supply (c : Clock (Fintype.card E) H B) (rich : Rich S)
    (trans : TransitiveCase (Fintype.card E) B) (large : seedSize (Fintype.card E) ≤ A.card)
    (a : Admissible S (2^t) A) : Solved S (t+B+H) ∨ Supply S (t+H^2) A := by
  have big := c.big
  have sz := (seed_large _).trans large
  obtain ⟨D,R,h⟩ := layer a.1 (by omega)
  obtain ⟨x,more⟩ := a.2
  obtain ⟨Γ,o⟩ := h.orbit (by omega) more
  rcases h.inspect c rich trans o large with done|⟨many,r,avoid⟩
  · exact .inl done
  have num := h.large
  exact .inr ⟨D.card,Fintype.card R,_,num,h.size (by omega),h.create o avoid r (by omega),
    c.create (card_le_univ Γ) (by omega) t⟩

theorem use_supply (c : Clock (Fintype.card E) H B) (rich : Rich S)
    (trans : TransitiveCase (Fintype.card E) B) (large : seedSize (Fintype.card E) ≤ A.card)
    (q : Supply S t A) (ac : A ⊆ C) (a : Admissible S (2^t) C)
    (slow : H*(C.card-A.card) < A.card*Nat.log 2 A.card) :
    Solved S (t+B+H) ∨
      ∃ F, C ⊆ F ∧ Admissible S (2^(t+H)) F ∧ A.card*Nat.log 2 A.card ≤ H^2*(F.card-C.card) := by
  have large' := large.trans (card_le_card ac)
  have big := c.big
  have sz := (seed_large _).trans large
  have sz' := sz.trans (card_le_card ac)
  obtain ⟨D,R,h⟩ := layer a.1 (by omega)
  obtain ⟨x,more⟩ := a.2
  obtain ⟨Γ,o⟩ := h.orbit (by omega) more
  rcases h.inspect c rich trans o large' with done|⟨many,r,avoid⟩
  · exact .inl done
  have no : ¬Witness S (2*2^t) := by
    intro e
    apply avoid
    exact e.weaken (Nat.mul_le_mul_left 2
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
  obtain ⟨F,cf,v,split⟩ := extend_list a h o (by omega) many r no
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t H)) (c.split (card_le_univ Γ) t)
  refine .inr ⟨F,cf,v,?_⟩
  obtain ⟨d,f,l,num,fact,w,le⟩ := q
  have keep := surviving (S:=S) ac le
  exact enough_gain large c.scale (bits_pos _) slow
    (list_bill (by omega) num fact w keep split)

end
end DFA.DiameterProof

/-! Discharge the abstract repeated-splitting step. If a diameter bound
is reached, all longer lists are formally available for the iteration. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {H B t m u : ℕ} {A : Finset E}

def reached (H : ℕ) (S : Set (Perm E)) (t m : ℕ) : Prop :=
  Solved S (t+H^3) ∨
    ∃ A : Finset E, seedSize (Fintype.card E) ≤ A.card ∧ Admissible S (2^t) A ∧ m=A.card

lemma reached_mono (m : ℕ) : Monotone (fun t => reached H S t m) := by
  intro i j le h
  rcases h with done|⟨A,n,a,rfl⟩
  · exact .inl (done.weaken (Nat.add_le_add_right le _))
  exact .inr ⟨A,n,a.weaken (Nat.pow_le_pow_right (by decide) le),rfl⟩

lemma finish_instead {P : ℕ → ℕ → Prop} (p : 0 < H) (h : ∀ n u, t ≤ u → P u n) :
    Refine H P t m := by
  refine ⟨fun _ _ => True,trivial,fun i d _ _ => h _ _ (by omega),?_⟩
  intro i d _ _ _ _
  refine ⟨d+m*Nat.log 2 m,Nat.le_add_right _ _,trivial,?_⟩
  rw [Nat.add_sub_cancel_left]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos p)

def holding (H t : ℕ) (S : Set (Perm E)) (A : Finset E) (i d : ℕ) :=
  Solved S (t+H^3) ∨
    ∃ C, A ⊆ C ∧ Admissible S (2^(t+H^2+i*H)) C ∧ d=C.card

theorem refine_list (c : Clock (Fintype.card E) H B) (rich : Rich S)
    (trans : TransitiveCase (Fintype.card E) B)
    (h : reached H S t m) : Refine H (reached H S) t m := by
  have p : 0 < H := by have := bits_pos (Fintype.card E); have := c.scale; omega
  have bill := c.enough
  rcases h with done|⟨A,large,a,rfl⟩
  · exact finish_instead p (fun _ _ le => .inl (done.weaken (by omega)))
  rcases make_supply c rich trans large a with done|q
  · exact finish_instead p (fun _ _ le => .inl (done.weaken (by omega)))
  refine ⟨holding H t S A,.inr ⟨A,Subset.rfl,
    a.weaken (Nat.pow_le_pow_right (by decide) (by omega)),rfl⟩,?_,?_⟩
  · intro i d _ r
    rcases r with done|⟨C,ac,v,rfl⟩
    · exact .inl (done.weaken (by omega))
    exact .inr ⟨C,large.trans (card_le_card ac),v,rfl⟩
  intro i d hi _ r slow
  have stop (done : Solved S (t+H^3)) :
      ∃ e ≥ d, holding H t S A (i+1) e ∧ A.card*Nat.log 2 A.card ≤ H^2*(e-d) := by
    refine ⟨d+A.card*Nat.log 2 A.card,Nat.le_add_right _ _,.inl done,?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos p)
  rcases r with done|⟨C,ac,v,rfl⟩
  · exact stop done
  have next := q.mono (Nat.le_add_right (t+H^2) (i*H))
  rcases use_supply c rich trans large next ac v slow with done|⟨F,cf,ad,le⟩
  · apply stop
    have ih : i*H ≤ H^2 := (Nat.mul_le_mul_right _ hi.le).trans_eq (pow_two _).symm
    exact done.weaken (by omega)
  refine ⟨F.card,card_le_card cf,.inr ⟨F,ac.trans cf,?_,rfl⟩,le⟩
  rwa [Nat.succ_mul,←Nat.add_assoc]

end
end DFA.DiameterProof

/-! There is space for the initial list, and all the prescribed images
are reached by the first tuple search. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {H B n j : ℕ} {A : Finset E}

lemma seed_space (h : 66 ≤ j) : 10*(1000000*(j+1)^2) ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j h ih => rw [pow_succ 2 j]; nlinarith

lemma Clock.room (c : Clock n H B) : 10*seedSize n ≤ n := by
  have p : n ≠ 0 := by have := c.big; omega
  exact (seed_space ((Nat.pow_le_iff_le_log (by decide : 1<2) p).mp c.big)).trans
    (Nat.pow_log_le_self _ p)

lemma Clock.initial (c : Clock n H B) : n^(seedSize n+1) ≤ 2^(H^3) := by
  have s := c.scale
  have pos := bits_pos n
  have v : 1 ≤ bits n^2 := Nat.pow_pos pos
  have step := Nat.pow_le_pow_left s 2
  rw [mul_pow] at step
  apply (Nat.pow_le_pow_left (bits_up n).le _).trans
  rw [←pow_mul,pow_succ' H 2]
  apply Nat.pow_le_pow_right (by decide)
  unfold seedSize
  exact Nat.mul_le_mul (by omega) (by omega)

lemma first_point (c : Clock (Fintype.card E) H B) (rich : Rich S)
    (small : A.card ≤ seedSize (Fintype.card E)) {x : E} (fresh : x∉A) :
    nextPoint S (2^(H^3)) A x := by
  have room := c.room
  have big := c.large
  have sub : Aᶜ ⊆ targets S (2^(H^3)) A x := by
    intro y hy
    let i := Function.Embedding.subtype (· ∈ insert x A)
    have r : Fintype.card (↥(insert x A)) + 2 ≤ Fintype.card E := by
      rw [Fintype.card_coe,card_insert_of_not_mem fresh]
      omega
    obtain ⟨g,cost,e⟩ := rich.represent i (i.trans (swap x y).toEmbedding) r
    rw [Fintype.card_coe,card_insert_of_not_mem fresh] at cost
    have q : Fintype.card E^(A.card+1) ≤ 2^(H^3) :=
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ small)).trans c.initial
    refine mem_filter.mpr ⟨mem_univ _,g,cost.weaken q,?_,?_⟩
    · intro z hz
      have zx : z ≠ x := fun t => fresh (t ▸ hz)
      have zy : z ≠ y := fun t => mem_compl.mp hy (t ▸ hz)
      exact (e ⟨z,mem_insert_of_mem hz⟩).trans (swap_apply_of_ne_of_ne zx zy)
    exact (e ⟨x,mem_insert_self _ _⟩).trans (swap_apply_left _ _)
  have k := card_le_card sub
  rw [card_compl] at k
  exact ⟨fresh,by omega⟩

theorem start_list (c : Clock (Fintype.card E) H B) (rich : Rich S) :
    ∃ m ≥ 2, reached H S (H^3) m := by
  have cap := c.room
  have low := seed_large (Fintype.card E)
  let m := seedSize (Fintype.card E)
  have le : m < (univ : Finset E).card := by rw [card_univ]; unfold m; omega
  obtain ⟨A,_,num⟩ := exists_subset_card_eq le.le
  have k : ∀ B' : Finset E, B'.card ≤ m → Chain S (2^(H^3)) B' := by
    intro B'
    induction B' using Finset.induction_on with
    | empty => exact fun _ => .start
    | @insert x F fresh ih =>
      rw [card_insert_of_not_mem fresh]
      intro size
      exact (ih (by omega)).step (first_point c rich (Nat.le_of_succ_le size) fresh)
  obtain ⟨x,_,ne⟩ := exists_mem_not_mem_of_card_lt_card (num.trans_lt le)
  exact ⟨m,by unfold m; omega,.inr ⟨A,num.ge,⟨k _ num.le,x,first_point c rich num.le ne⟩,num.symm⟩⟩

end
end DFA.DiameterProof

/-! Reduce the full alternating-group diameter bound to the estimate
for transitive actions which only charge smaller degrees. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling Ranking Assembly
variable {n H B t : ℕ} {X : Set (A n)}

def onPoints (X : Set (A n)) := (alternatingGroup (Fin n)).subtype '' X

lemma rich_on_points (h : Subgroup.closure X = ⊤) : Rich (onPoints X) := by
  unfold Rich onPoints
  rw [←MonoidHom.map_closure,h]
  exact fun g hg => ⟨⟨g,hg⟩,Subgroup.mem_top _,rfl⟩

lemma Solved.close (h : Solved (onPoints X) t) : Closed X t := by
  obtain ⟨L,less,done⟩ := h
  rw [Fintype.card_fin] at less
  refine ⟨L,less.down,less.fit,?_⟩
  intro v
  obtain ⟨u,w,e⟩ := lift_one (S:=X) (alternatingGroup (Fin n)).subtype (done v v.property)
  exact (show u=v from Subtype.ext e) ▸ w

lemma all_lists (gen : Subgroup.closure X = ⊤)
    (c : Clock n H B) (trans : TransitiveCase n B) : ListAlternative H X := by
  have rich := rich_on_points gen
  have clock : Clock (Fintype.card (Fin n)) H B := by rwa [Fintype.card_fin]
  have case' : TransitiveCase (Fintype.card (Fin n)) B := by rwa [Fintype.card_fin]
  refine ⟨reached H (onPoints X),start_list clock rich,reached_mono,
    fun _ _ => refine_list clock rich case',?_⟩
  intro t m size h
  rcases h with done|⟨A,_,_,rfl⟩
  · exact done.close
  have u := card_le_univ A
  rw [Fintype.card_fin] at u
  have s := c.scale
  have p := (bits_up n).trans_le (Nat.pow_le_pow_right (by decide) (by omega : bits n ≤ H))
  omega

def TransitiveEstimate : Prop :=
  ∃ c N, ∀ n ≥ N, TransitiveCase n (c*(bits n)^3)

theorem diameter_of_transitive (h : TransitiveEstimate) : ∃ C, DiameterBound C := by
  obtain ⟨c,N,step⟩ := h
  apply diameter_of_lists (by omega : 0<1000000+c) (N:=N+2^66)
  intro n big X gen
  exact all_lists gen (clock_ready (by omega) c) (step n (by omega))

end
end DFA.DiameterProof
