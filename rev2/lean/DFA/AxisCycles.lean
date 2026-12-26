import DFA.CoreGenerators

/-!
# Two cycles and a shift fixing the first set of axes
-/
namespace DFA.Revision.MatrixGroup.Block
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}
  {n : ℕ} {B : Type} {u : (Fin n × B) ↪ I}

open Equiv

def Rotations (τ : G →* Square I F) (π : G →* Q) (u : (Fin n × B) ↪ I) :=
  ∀ x : Even n, ∃ g∈π.ker, ∀ i, run τ g (axis F i)=axis F (move u x i)

lemma rotations [IsSolvable Q] (hn : 8≤n) (faith : Injective τ)
    (full : ∀ x : Even n, ∃ g, τ g=matrices u F x) : Rotations τ π u := by
  obtain ⟨f,hf⟩ := pull _ _ faith full
  intro x
  refine ⟨f x,dies hn (π.comp f) x,fun i => ?_⟩
  rw [draw_mat (M:=act u F x) (hf x),on_axis]

abbrev origin (hn : 8≤n) : Fin n := ⟨0,by omega⟩

def Off (u : (Fin n × B) ↪ I) (hn : 8≤n) (i : I) :=
  ∀ b, i≠u (origin hn,b)

structure Twins (τ : G →* Square I F) (π : G →* Q) (u : (Fin n × B) ↪ I) (hn : 8≤n) where
  g : Bool → G
  mem : ∀ b, g b∈π.ker
  away : ∀ b, ∃ j, j≠origin hn ∧
    ∀ c, run τ (g b) (axis F (u (origin hn,c)))=axis F (u (j,c))
  avoid : ∀ i, Off u hn i → ∃ b, run τ (g b) (axis F i)=axis F i

lemma cycle (r : Rotations τ π u) (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ g∈π.ker, (∀ c, run τ g (axis F (u (i,c)))=axis F (u (j,c))) ∧
      ∀ t, (∀ c, t≠u (i,c)) → (∀ c, t≠u (j,c)) → (∀ c, t≠u (k,c)) →
        run τ g (axis F t)=axis F t := by
  let x : Even n := ⟨swap i k*swap i j,Perm.mem_alternatingGroup.mpr
    (by rw [map_mul,Perm.sign_swap ik,Perm.sign_swap ij,neg_mul_neg,one_mul])⟩
  obtain ⟨g,m,a⟩ := r x
  refine ⟨g,m,fun c => ?_,fun t ti tj tk => ?_⟩
  · rw [a,inside]
    simp [x,swap_apply_of_ne_of_ne ij.symm jk]
  rw [a]
  by_cases e : t∈Set.range u
  · obtain ⟨⟨l,b⟩,rfl⟩ := e
    have li : l≠i := by rintro rfl; exact ti b rfl
    have lj : l≠j := by rintro rfl; exact tj b rfl
    have lk : l≠k := by rintro rfl; exact tk b rfl
    rw [inside]
    simp [x,swap_apply_of_ne_of_ne li lj,swap_apply_of_ne_of_ne li lk]
  rw [outside u x e]

lemma twins (r : Rotations τ π u) (hn : 8≤n) : Nonempty (Twins τ π u hn) := by
  let j (b : Bool) : Fin n := ⟨if b then 3 else 1,by split <;> omega⟩
  let k (b : Bool) : Fin n := ⟨if b then 4 else 2,by split <;> omega⟩
  have l (b) : origin hn≠j b := by cases b <;> simp [origin,j]
  have p (b) : origin hn≠k b := by cases b <;> simp [origin,k]
  have q (b) : j b≠k b := by cases b <;> simp [j,k]
  choose g hg e keep using fun b => cycle r _ _ _ (l b) (p b) (q b)
  refine ⟨g,hg,fun b => ⟨j b,(l b).symm,e b⟩,fun i hi => ?_⟩
  by_cases h : (∀ c, i≠u (j false,c)) ∧ (∀ c, i≠u (k false,c))
  · exact ⟨false,keep _ _ hi h.1 h.2⟩
  push_neg at h
  by_cases z : ∀ c, i≠u (j false,c)
  · obtain ⟨c,rfl⟩ := h z
    exact ⟨true,keep _ _ hi (by simp [j,k]) (by simp [k])⟩
  push_neg at z
  obtain ⟨c,rfl⟩ := z
  exact ⟨true,keep _ _ hi (by simp [j]) (by simp [j,k])⟩

lemma skip (hn : 8≤n) : ∃ x : Even n, x.val (origin hn)=origin hn ∧
    ∀ i : ℕ, ∀ hi : i+2<n, 0 < i → x.val ⟨i,by omega⟩=⟨i+2,hi⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    let y := swap (origin hn) (⟨1,by omega⟩ : Fin (n+1)) * finRotate (n+1)
    have fix : y (origin hn)=origin hn := by
      unfold y origin
      rw [Perm.mul_apply,finRotate_of_lt (by omega : 0<n),swap_apply_right]
    have step (i : ℕ) (hi : i<n) (lo : 0 < i) :
        y ⟨i,by omega⟩=⟨i+1,by omega⟩ := by
      unfold y origin
      rw [Perm.mul_apply,finRotate_of_lt hi,swap_apply_of_ne_of_ne] <;>
        intro e <;> have := congrArg Fin.val e <;> simp at this; omega
    refine ⟨⟨y*y,Perm.mem_alternatingGroup.mpr (by rw [map_mul,Int.units_mul_self])⟩,?_,?_⟩
    · exact (congrArg y fix).trans fix
    intro i hi lo
    exact (congrArg y (step i (by omega) lo)).trans (step (i+1) (by omega) (by omega))

def Shift (τ : G →* Square I F) (u : (Fin n × B) ↪ I) (hn : 8≤n) (g : G) :=
  (∀ c, run τ g (axis F (u (origin hn,c)))=axis F (u (origin hn,c))) ∧
  ∀ i : ℕ, ∀ hi : i+2<n, 0 < i → ∀ c,
    run τ g (axis F (u (⟨i,by omega⟩,c)))=axis F (u (⟨i+2,hi⟩,c))

lemma shifted (r : Rotations τ π u) (hn : 8≤n) :
    ∃ g∈π.ker, Shift τ u hn g := by
  obtain ⟨x,ox,step⟩ := skip hn
  obtain ⟨g,hg,a⟩ := r x
  exact ⟨g,hg,fun c => by rw [a,inside,ox],fun i hi lo c => by rw [a,inside,step i hi lo]⟩

abbrev initial (hn : 8≤n) (j : Fin 2) : Fin n := ⟨j.val+1,by omega⟩

lemma spread {hn : 8≤n} {g : G} (step : Shift τ u hn g)
    (P : I → Prop) (first : ∀ j : Fin 2, ∀ c, P (u (initial hn j,c)))
    (follow : ∀ i j, run τ g (axis F i)=axis F j → P i → P j) :
    ∀ i : Fin n, i≠origin hn → ∀ c, P (u (i,c)) := by
  rintro ⟨i,hi⟩ ne c
  have l : 0 < i := by
    by_contra! h
    exact ne (Fin.ext (Nat.eq_zero_of_le_zero h))
  clear ne
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i≤2
    · have e : (⟨i,hi⟩ : Fin n)=initial hn ⟨i-1,by omega⟩ := Fin.ext (by simp [initial]; omega)
      rw [e]
      apply first
    have p : i-2+2<n := by omega
    have e : (⟨i,hi⟩ : Fin n)=⟨i-2+2,p⟩ := Fin.ext (by simp; omega)
    rw [e]
    exact follow _ _ (step.2 _ p (by omega) c) (ih _ (by omega) _ (by omega))

end
end DFA.Revision.MatrixGroup.Block
