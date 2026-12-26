import SWP.S03GroupWords.SimpleGroups.PurePeel

/-! # Alternating actions and lifts of even permutations -/

namespace SWP.Pure

open SWP.PositiveWalk

section

open SWP.Support (Action Flip)
open SWP.KernelTests (Normal CostLaws cost times)
variable {n d r j k : Nat} {G : FinGroup n} {A : Action G d} {S : Fin r → Fin n}
  {N M : Fin n → Prop} {W : Type} [Zero W] [Add W] [LE W] {ω : Fin r → W} {w : W}
  {f g : Fin d → Fin d} {a b c : Fin d}

theorem Realizes.mul (hf : Realizes A S ω N M w j f) (hg : Realizes A S ω N M w k g)
    (L : CostLaws W) (h : Detected A S ω N M w) :
    Realizes A S ω N M w (j+k) (fun i => f (g i)) := by
  obtain ⟨x,nx,mx,lx,ex⟩ := hf
  obtain ⟨y,ny,my,ly,ey⟩ := hg
  refine ⟨x++y,?_,?_,?_,?_⟩
  · rw [KernelTests.eval_append]; exact h.normal.1.2.1 _ _ nx ny
  · rw [KernelTests.eval_append]; exact h.other.1.2.1 _ _ mx my
  · rw [KernelTests.cost_append L,KernelTests.times_add L]; exact L.mono lx ly
  · intro i; rw [KernelTests.eval_append,A.mul,ey,ex]

theorem identity_lift (L : CostLaws W) (h : Detected A S ω N M w) :
    Realizes A S ω N M w 0 (fun i => i) :=
  ⟨[],h.normal.1.1,h.other.1.1,L.refl 0,A.one⟩

theorem two_at (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w)
    (ab : a ≠ b) (ac : a ≠ c) :
    Realizes A S ω N M w 12 (fun i => trans a b (trans a c i)) := by
  by_cases eq : c = b
  · have h0 := (identity_lift L h).mono L h.nonneg (Nat.zero_le 12)
    exact h0.congr (fun i => by rw [eq,trans_twice])
  · exact any_cycle L hd h (show Triple a c b from ⟨ac,ab,eq⟩)

theorem two_flips (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w)
    (s t : Flip d) : Realizes A S ω N M w 24 (fun i => s.act (t.act i)) := by
  obtain ⟨a,b,c,e,ab,ac,ce,eq⟩ := bridge_pair s t
  have first := two_at L hd h ab ac
  have last := two_at L hd h (Ne.symm ac) ce
  exact (first.mul last L h).congr (fun i => (eq i).symm)

theorem even_lift (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w)
    (xs : List (Flip d)) (k : Nat) (len : xs.length = k+k) :
    Realizes A S ω N M w (12*xs.length) (Support.run xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact identity_lift L h
    | cons s ss => exact (Nat.noConfusion len)
  | succ k ih =>
    rw [Nat.succ_add,Nat.add_succ] at len
    cases xs with
    | nil => exact (Nat.noConfusion len)
    | cons s xs =>
      cases xs with
      | nil => exact (Nat.noConfusion (Nat.succ.inj len))
      | cons t ts =>
        have eq : ts.length = k+k := Nat.succ.inj (Nat.succ.inj len)
        have e : 12 * (s::t::ts).length = 24 + 12 * ts.length := by
          change 12*(ts.length+2) = _
          rw [Nat.mul_add,Nat.add_comm]
        rw [e]
        exact (two_flips L hd h s t).mul (ih ts eq) L h

/-- Every requested even action has a word in both subgroups. -/
theorem pure_label (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w)
    (hf : Support.Even f) : Realizes A S ω N M w (12*d) f := by
  obtain ⟨zs,k,lt,len,eq⟩ := short_even (Nat.lt_of_lt_of_le (by decide) hd) hf
  exact ((even_lift L hd h zs k len).congr eq).mono L h.nonneg
    (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))

end

section

open SWP.Support (Action)
open SWP.KernelTests (Normal CostLaws cost times Hom)
variable {n m d r b : Nat} {G : FinGroup n} {T : FinGroup m} {A : Action T d} {S : Fin r → Fin n}
  {N M : Fin n → Prop} {π : Fin n → Fin m} {W : Type} [Zero W] [Add W] [LE W] {ω : Fin r → W}
  {w : W}

/-- The chosen numbering of the alternating group on Fin d. -/
structure Alternating (A : Action T d) : Prop where
  faithful : ∀ x y, (∀ i, A.act x i = A.act y i) → x = y
  even : ∀ x, Support.Even (A.act x)
  full : ∀ f, Support.Even f → ∃ x, ∀ i, A.act x i = f i

def pullback (A : Action T d) (hom : Hom G T π) : Action G d where
  act x := A.act (π x)
  one i := by rw [hom.one,A.one]
  mul x y i := by rw [hom,A.mul]

theorem moves (alt : Alternating A) {t : Fin m} (ne : t ≠ T.one) :
    ∃ i, A.act t i ≠ i := by
  rcases Coord.finite_cases (fun i => A.act t i ≠ i) (fun _ => Decidable.em _) with ex | fixed
  · exact ex
  apply False.elim
  apply ne
  apply alt.faithful
  intro i
  rw [A.one]
  by_cases eq : A.act t i = i
  · exact eq
  · exact (fixed i eq).elim

theorem pure_projection (L : CostLaws W) (hd : 5 ≤ d) (alt : Alternating A)
    (hom : Hom G T π) (pos : 0 ≤ w) (hn : Normal G N) (hm : Normal G M)
    (witness : ∃ x : SignedWord r, N (evalWord G S x) ∧ cost ω x ≤ w ∧
      π (evalWord G S x) ≠ T.one)
    (lift : ∀ t, ∃ y : SignedWord r, M (evalWord G S y) ∧ cost ω y ≤ w ∧
      π (evalWord G S y) = t) (t : Fin m) :
    ∃ x : SignedWord r, N (evalWord G S x) ∧ M (evalWord G S x) ∧
      π (evalWord G S x) = t ∧ cost ω x ≤ times w (12*d) := by
  have h : Detected (pullback A hom) S ω N M w := by
    refine ⟨pos,hn,hm,?_,?_⟩
    · obtain ⟨x,nx,le,ne⟩ := witness
      exact ⟨x,nx,le,moves alt ne⟩
    · intro f even
      obtain ⟨s,eq⟩ := alt.full f even
      obtain ⟨y,my,le,ey⟩ := lift s
      exact ⟨y,my,le,fun i => (congrArg (fun z => A.act z i) ey).trans (eq i)⟩
  obtain ⟨x,nx,mx,le,eq⟩ := pure_label L hd h (alt.even t)
  exact ⟨x,nx,mx,alt.faithful _ _ eq,le⟩

end

end SWP.Pure
