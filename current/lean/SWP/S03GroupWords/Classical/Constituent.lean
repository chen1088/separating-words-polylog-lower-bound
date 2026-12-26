import SWP.S03GroupWords.Classical.Rank

/-! # Subspaces of the paired representation -/

namespace SWP.Constituent
open SWP.PositiveWalk SWP.Pairing
open SWP.Rank (Section zeros origin mv tr allSpace)
variable {R : Type} [Field R] {b d e m n : Nat} {i j l : Fin d} {s : R} {G : FinGroup n}
  {H : Ambient G R d e} {g p : Fin n} {u v : Space R d e} {U : Space R d e → Prop}

structure Plane (U : Space R d e → Prop) : Prop where
  zero : U (origin R d e)
  respect : ∀ {u v}, Same u v → U u → U v
  add : ∀ {u v} (s : R), U u → U v → U (mix s u v)

def Stable (U : Space R d e → Prop) :=
  ∀ i j : Fin d, i ≠ j → ∀ s : R, Pairing.Prime s → ∀ u, U u → U (block i j s u)

def swap (u : Space R d e) : Space R d e := ⟨u.y,u.x,u.rest⟩
def swapped (U : Space R d e → Prop) := fun u => U (swap u)

omit [Field R] in
theorem same_swap (h : Same u v) : Same (swap u) (swap v) := ⟨h.y,h.x,h.rest⟩

theorem Plane.swap (h : Plane U) : Plane (swapped U) :=
  ⟨h.zero,fun e w => h.respect (same_swap e) w,fun t a b =>
    h.add (u:=Constituent.swap _) (v:=Constituent.swap _) t a b⟩

theorem Stable.swap (h : Stable U) : Stable (swapped U) := by
  intro i j ne s b u a
  have e := h j i (Ne.symm ne) (-s) ((prime R).neg b) (Constituent.swap u) a
  unfold block at e
  rw [neg_neg] at e
  exact e

def gap (u v : Space R d e) := mix (-1) v u

theorem gap_at (x y : Vec R d) (i) : combine (-1) y x i = x i + -(y i) := by
  rw [combine,neg_mul,one_mul,add_comm]

theorem Plane.diff (h : Plane U) (a : U u) (b : U v) : U (gap u v) := h.add (-1) b a

def axis (i : Fin d) (s : R) : Vec R d := fun k => if k = i then s else 0
def point (i : Fin d) (s : R) : Space R d e := ⟨axis i s,zeros R d,zeros R e⟩

theorem axis_self (i : Fin d) (s : R) : axis i s i = s := ite_eq_left rfl
theorem axis_off (ne : j ≠ i) (s : R) : axis i s j = 0 := ite_eq_right ne

theorem Plane.scale (h : Plane U) (a : U (point i s)) (t : R) :
    U (point i (t*s)) := by
  apply h.respect _ (h.add t a h.zero)
  have eq (k) : t*axis i s k + 0 = axis i (t*s) k := by
    by_cases e : k = i
    · rw [e,axis_self,axis_self,add_zero]
    · rw [axis_off e,axis_off e,mul_zero,add_zero]
  exact ⟨eq,fun _ => (add_zero _).trans (mul_zero _),fun _ => (add_zero _).trans (mul_zero _)⟩

/-! ## Two elementary differences isolate a single coordinate -/

def delta (i j : Fin d) (s : R) (u : Space R d e) := gap (block i j s u) u

theorem moved (x : Vec R d) (i j : Fin d) (s : R) (k) :
    combine (-1) x (move i j s x) k = axis i (s*x j) k := by
  rw [gap_at]
  by_cases e : k = i
  · rw [e,at_row,axis_self,add_right_comm,add_neg_cancel,zero_add]
  · rw [away e,axis_off e,add_neg_cancel]

theorem delta_x (u : Space R d e) (i j s k) :
    (delta i j s u).x k = axis i (s*u.x j) k := moved _ _ _ _ _

theorem delta_y (u : Space R d e) (i j s k) :
    (delta i j s u).y k = axis j (-s*u.y i) k := moved _ _ _ _ _

theorem delta_rest (u : Space R d e) (i j s k) :
    (delta i j s u).rest k = 0 := by
  change combine (-1) u.rest u.rest k = 0
  rw [gap_at,add_neg_cancel]

theorem axis_zero (i k : Fin d) : axis i (0:R) k = 0 := by
  by_cases e : k = i
  · rw [e,axis_self]
  · exact axis_off e _

theorem alone (i j : Fin d) (h : u.y i = 0) :
    Same (delta i j 1 u) (point i (u.x j)) := by
  refine ⟨?_,?_,delta_rest _ _ _ _⟩
  · intro k
    rw [delta_x,one_mul]; rfl
  · intro k
    rw [delta_y,h,mul_zero,axis_zero]; rfl

theorem isolate (h : Distinct i l j) (u : Space R d e) :
    Same (delta l i 1 (delta i j 1 u)) (point l (u.x j)) := by
  have eq : (delta i j 1 u).y l = 0 := (delta_y _ _ _ _ _).trans (axis_off h.jl _)
  have moved := alone l i eq
  rwa [delta_x,axis_self,one_mul] at moved

theorem Plane.elementary (h : Plane U) (stable : Stable U) (ne : i ≠ j) (a : U u) :
    U (delta i j 1 u) :=
  h.diff (stable i j ne 1 (prime R).one u a) a

theorem another (big : 3 ≤ d) (j : Fin d) : ∃ i, i ≠ j := by
  let x : Fin d := ⟨0,Nat.lt_of_lt_of_le (by decide) big⟩
  let y : Fin d := ⟨1,Nat.lt_of_lt_of_le (by decide) big⟩
  by_cases a : x = j
  · exact ⟨y,fun e => (by decide : (0:Nat) ≠ 1) (congrArg Fin.val (a.trans e.symm))⟩
  · exact ⟨x,a⟩

theorem Plane.axes (h : Plane U) (stable : Stable U) (big : 3 ≤ d)
    (a : U u) (live : u.x j ≠ 0) (k : Fin d) (s : R) : U (point k s) := by
  obtain ⟨i,ne⟩ := another big j
  obtain ⟨l,t⟩ := third big ne
  have w := h.elementary stable ne a
  have axisL := h.respect (isolate t u) (h.elementary stable (Ne.symm t.ij) w)
  have axisK : U (point k (u.x j)) := by
    by_cases b : k = l
    · rw [b]; exact axisL
    · have val := alone k l (u:=point l (u.x j) (e:=e)) rfl
      have x := h.respect val (h.elementary stable b axisL)
      change U (point k (axis l (u.x j) l)) at x
      rwa [axis_self] at x
  have ret := h.scale axisK (s*(u.x j)⁻¹)
  rwa [mul_assoc,inv_mul_cancel₀ live,mul_one] at ret

section
variable {V : Space R d e → Prop}

/-! ## A small quotient kills both moving coordinate spaces -/

structure Small (U V : Space R d e → Prop) : Prop where
  upper : Plane U
  lower : Plane V
  dep : ∀ x : Fin d → Space R d e, (∀ i, U (x i)) →
    ∃ w : Vec R d, (∃ i, w i ≠ 0) ∧ V (allSpace x w)

theorem Small.flip (h : Small U V) : Small (swapped U) (swapped V) := by
  refine ⟨h.upper.swap,h.lower.swap,?_⟩
  intro x a
  obtain ⟨w,live,b⟩ := h.dep (fun i => swap (x i)) a
  exact ⟨w,live,b⟩

theorem point_combination (w : Vec R d) (i) :
    (allSpace (fun j => point (e:=e) j 1) w).x i = w i := by
  change dot w (fun j => axis j 1 i) = _
  have eq (j) : axis j (1:R) i = unit i j := eye_at j i
  exact (dot_congr (fun _ => rfl) eq).trans (dot_unit _ _)

theorem point_zero (i : Fin d) : Same (origin R d e) (point (R:=R) i 0) :=
  ⟨fun j => (axis_zero i j).symm,fun _ => rfl,fun _ => rfl⟩

theorem Small.kills (h : Small U V) (up : Stable U) (down : Stable V)
    (big : 3 ≤ d) (a : U u) (i j) (s : R) [DecidableEq R] :
    V (point i (s*u.x j)) := by
  by_cases z : u.x j = 0
  · rw [z,mul_zero]
    exact h.lower.respect (point_zero _) h.lower.zero
  have hi (k) := h.upper.axes up big a z k 1
  obtain ⟨w,⟨l,ne⟩,b⟩ := h.dep _ hi
  have live : (allSpace (fun j => point (e:=e) j 1) w).x l ≠ 0 :=
    fun e => ne ((point_combination _ _).symm.trans e)
  exact h.lower.axes down big b live _ _

theorem delta_pair (i j : Fin d) (s : R) (u : Space R d e) :
    Same (mix 1 (point i (s*u.x j)) (swap (point j (-s*u.y i)))) (delta i j s u) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    change 1*axis i (s*u.x j) k + 0 = _
    rw [one_mul,add_zero,delta_x]
  · intro k
    change 1*0 + axis j (-s*u.y i) k = _
    rw [mul_zero,zero_add,delta_y]
  · intro k
    change (1:R)*0 + 0 = _
    rw [mul_zero,add_zero,delta_rest]

theorem Small.trivial [DecidableEq R] (h : Small U V) (up : Stable U) (down : Stable V)
    (big : 3 ≤ d) (a : U u) (i j s) : V (delta i j s u) := by
  have left := h.kills up down big a i j s
  have right := h.flip.kills up.swap down.swap big (u:=swap u) a j i (-s)
  exact h.lower.respect (delta_pair _ _ _ _) (h.lower.add 1 left right)

end

section

/-! ## The domain and kernel of a subquotient map -/

abbrev Quot (H : Ambient G R d e) (b : Nat) := Section H G.one (eye R b)

variable (W : Quot H b)

def upper (u : Space R d e) := ∃ x, W.rel u x
def lower (u : Space R d e) := ∃ x, W.rel u x ∧ ∀ i, x i = 0

def Preserves (g : Fin n) :=
  (∀ u, upper W u → upper W (H.act g u)) ∧ ∀ u, lower W u → lower W (H.act g u)

def Acts (g : Fin n) (L : Mat R b) :=
  ∀ u x, W.rel u x → W.rel (H.act g u) (mv L x)

theorem preserves {L : Mat R b} (h : Acts W g L) : Preserves W g := by
  constructor
  · rintro u ⟨x,hx⟩
    exact ⟨_,h _ _ hx⟩
  · rintro u ⟨x,hx,z⟩
    exact ⟨_,h _ _ hx,fun i => (Rank.mv_congr L z i).trans (Rank.mv_zeros _ _)⟩

theorem upper_plane : Plane (upper W) := by
  refine ⟨⟨_,W.zero⟩,?_,?_⟩
  · rintro u v eq ⟨x,hx⟩
    exact ⟨_,W.respect eq hx⟩
  · rintro u v s ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,W.add s hx hy⟩

theorem lower_plane : Plane (lower W) := by
  refine ⟨⟨_,W.zero,fun _ => rfl⟩,?_,?_⟩
  · rintro u v eq ⟨x,hx,z⟩
    exact ⟨_,W.respect eq hx,z⟩
  · rintro u v s ⟨x,hx,z⟩ ⟨y,hy,t⟩
    exact ⟨_,W.add s hx hy,fun i => by rw [combine,z,t,mul_zero,zero_add]⟩

theorem small [DecidableEq R] (lt : b < d) : Small (upper W) (lower W) := by
  refine ⟨upper_plane W,lower_plane W,?_⟩
  intro x a
  obtain ⟨Y,h⟩ := CosetWords.finite_selection (fun i y => W.rel (x i) y) a
  obtain ⟨w,zero,live⟩ := Rank.null_vector (tr Y) lt
  exact ⟨w,live,_,W.sum h w,fun i => (Rank.weighted_mv Y w i).trans (zero i)⟩

def Silent (g : Fin n) :=
  ∀ u x, W.rel u x → ∃ y, W.rel (H.act g u) y ∧ ∀ i, y i = x i

theorem add_gap (u v : Space R d e) : Same (mix 1 u (gap v u)) v := by
  have h {m} (x y : Vec R m) (i) : combine 1 x (combine (-1) x y) i = y i := by
    rw [combine,one_mul,gap_at,add_comm (x i),add_assoc,neg_add_cancel,add_zero]
  exact ⟨h _ _,h _ _,h _ _⟩

theorem silent_of (h : ∀ u, upper W u → lower W (gap (H.act g u) u)) :
    Silent W g := by
  intro u x rel
  obtain ⟨y,r,z⟩ := h u ⟨x,rel⟩
  exact ⟨_,W.respect (add_gap _ _) (W.add 1 rel r),
    fun i => by rw [combine,one_mul,z,add_zero]⟩

end

section
variable (W : Quot H b)

/-! ## The kernel of each subquotient action is a subgroup -/

def Kernel (g : Fin n) := Silent W g ∧ Silent W (G.inv g)

theorem quiet_one : Silent W G.one :=
  fun u x h => ⟨x,W.respect (H.one u).symm h,fun _ => rfl⟩

theorem quiet_mul {f : Fin n} (hf : Silent W f) (hg : Silent W g) :
    Silent W (G.mul f g) := by
  intro u x hx
  obtain ⟨y,hy,ey⟩ := hg _ _ hx
  obtain ⟨z,hz,ez⟩ := hf _ _ hy
  exact ⟨z,W.respect (H.mul f g u).symm hz,fun i => (ez i).trans (ey i)⟩

theorem kernel_group : FiniteSubgroup G (Kernel W) := by
  refine ⟨⟨quiet_one W,by rw [inv_one]; exact quiet_one W⟩,?_,?_⟩
  · rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨quiet_mul W a c,by rw [inv_mul_rev]; exact quiet_mul W d b⟩
  · rintro x ⟨a,b⟩
    exact ⟨b,by rw [inv_inv]; exact a⟩

theorem fixed_action {L : Mat R b} (h : Kernel W g) (a : Acts W g L) :
    ∀ x, Rank.FixedBy L x := by
  intro x
  obtain ⟨u,hu⟩ := W.onto x
  obtain ⟨y,hy,e⟩ := h.1 u x hu
  exact fun i => (W.single (a u x hu) hy i).trans (e i)

theorem elementary_spaces (all : Available H Pairing.Prime)
    (pres : ∀ x, Copy H Pairing.Prime x → Preserves W x) :
    Stable (upper W) ∧ Stable (lower W) := by
  constructor
  · intro i j ne s b u a
    obtain ⟨x,h⟩ := all i j ne s b
    exact (upper_plane W).respect (h u)
      ((pres x (generated H Pairing.Prime i j s x ne b h)).1 u a)
  · intro i j ne s b u a
    obtain ⟨x,h⟩ := all i j ne s b
    exact (lower_plane W).respect (h u)
      ((pres x (generated H Pairing.Prime i j s x ne b h)).2 u a)

theorem quiet_generator [DecidableEq R] (lt : b < d) (big : 3 ≤ d)
    (up : Stable (upper W)) (down : Stable (lower W)) (a : Elementary H i j s g) :
    Silent W g := by
  apply silent_of W
  intro u h
  exact (lower_plane W).respect (Rank.mix_congr (-1) (Same.refl u) (a u).symm)
    ((small W lt).trivial up down big h i j s)

theorem quiet_copy [DecidableEq R] (lt : b < d) (big : 3 ≤ d)
    (all : Available H Pairing.Prime) (pres : ∀ x, Copy H Pairing.Prime x → Preserves W x)
    (h : Copy H Pairing.Prime g) : Kernel W g := by
  obtain ⟨up,down⟩ := elementary_spaces W all pres
  apply h _ (kernel_group W)
  exact fun _ _ _ _ ne _ act => ⟨quiet_generator W lt big up down act,
    quiet_generator W lt big up down (act.inverse ne)⟩

end

section
variable (W : Quot H b) (lin : Linear (H.act p))

/-! ## Pulling the quotient back along a linear conjugator -/

omit [Field R] in
theorem back (H : Ambient G R d e) (p : Fin n) (u) :
    Same (H.act p (H.act (G.inv p) u)) u := by
  have h := (H.mul p (G.inv p) u).symm
  rw [G.mul_inv] at h
  exact h.trans (H.one _)

def before (W : Quot H b) {p : Fin n} (lin : Linear (H.act p)) : Quot H b where
  rel u x := W.rel (H.act p u) x
  onto x := by
    obtain ⟨u,h⟩ := W.onto x
    exact ⟨_,W.respect (back _ p _).symm h⟩
  respect e h := W.respect (lin.1 _ _ e) h
  single a b := W.single a b
  zero := W.respect (Rank.zero_linear lin) W.zero
  add s a b := W.respect (lin.2 s _ _).symm (W.add s a b)
  equiv h := W.respect ((H.one _).trans (lin.1 _ _ (H.one _).symm)) (W.equiv h)

theorem pull_stable (a : Preserves W (conjugate G p g)) : Preserves (before W lin) g := by
  constructor
  · intro u h
    exact (upper_plane W).respect (Rank.conjugate_act H p g u) (a.1 _ h)
  · intro u h
    exact (lower_plane W).respect (Rank.conjugate_act H p g u) (a.2 _ h)

theorem push_silent (a : Silent (before W lin) g) : Silent W (conjugate G p g) := by
  intro u x h
  obtain ⟨y,hy,eq⟩ := a (H.act (G.inv p) u) x (W.respect (back H p u).symm h)
  have same := (H.mul p g (H.act (G.inv p) u)).symm.trans
    (H.mul (G.mul p g) (G.inv p) u).symm
  exact ⟨y,W.respect same hy,eq⟩

theorem conjugate_inv (G : FinGroup n) (p g) :
    G.inv (conjugate G p g) = conjugate G p (G.inv g) := by
  rw [conjugate,conjugate,inv_mul_rev,inv_inv,inv_mul_rev,G.mul_assoc]

include lin in
theorem conjugate_copy [DecidableEq R] (lt : b < d) (big : 3 ≤ d)
    (all : Available H Pairing.Prime)
    (pres : ∀ x, Copy H Pairing.Prime x → Preserves W (conjugate G p x))
    (h : Copy H Pairing.Prime g) : Kernel W (conjugate G p g) := by
  have k := quiet_copy (before W lin) lt big all (fun x hx =>
    pull_stable W lin (pres x hx)) h
  exact ⟨push_silent W lin k.1,by rw [conjugate_inv]; exact push_silent W lin k.2⟩

end

section

/-! ## Dimension of a nontrivial constituent -/

/-- The group generated by a collection of conjugates of the embedded
special linear group. P designates the conjugating elements. -/
def Group (H : Ambient G R d e) (Δ : Mat R d → R) (P : Fin n → Prop) (x : Fin n) :=
  ∀ V, FiniteSubgroup G V →
    (∀ p, P p → ∀ g, Special H Pairing.Prime Δ g → V (conjugate G p g)) → V x

variable [DecidableEq R] {Δ : Mat R d → R} {P : Fin n → Prop}

omit [DecidableEq R] in
theorem member (p : Fin n) (hp : P p) (a : Special H Pairing.Prime Δ g) :
    Group H Δ P (conjugate G p g) := fun _ _ gen => gen p hp g a

theorem group_quiet (W : Quot H b) (big : 3 ≤ d) (avail : Available H Pairing.Prime) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p))
    (pres : ∀ x, Group H Δ P x → Preserves W x) (lt : b < d)
    (x : Fin n) (hx : Group H Δ P x) : Kernel W x := by
  have equiv := characterization (prime R) det avail
  apply hx _ (kernel_group W)
  intro p hp g act
  exact conjugate_copy W (lin p hp) lt big avail
    (fun y hy => pres _ (member p hp ((equiv _).mpr hy))) ((equiv _).mp act)

/-- Only the elementary maps over the prime field need to be present.
The argument works for any nontrivial subquotient, without an
irreducibility or semisimplicity assumption. -/
theorem dimension (W : Quot H b) (big : 3 ≤ d) (avail : Available H Pairing.Prime) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p)) (L : Fin n → Mat R b)
    (action : ∀ x, Group H Δ P x → Acts W x (L x))
    (live : ∃ x, Group H Δ P x ∧ ∃ w, ¬Rank.FixedBy (L x) w) : d ≤ b := by
  obtain ⟨x,hx,w,ne⟩ := live
  apply Nat.le_of_not_gt
  intro lt
  have kernel := group_quiet W big avail det lin
    (fun y hy => preserves W (action y hy)) lt x hx
  exact ne (fixed_action W kernel (action x hx) w)

/-- Lemma 3.21 for the two 64-dimensional blocks. -/
theorem constituent_size {H : Ambient G R 64 e} {Δ : Mat R 64 → R}
    (W : Quot H b) (avail : Available H Pairing.Prime) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p)) (L : Fin n → Mat R b)
    (action : ∀ x, Group H Δ P x → Acts W x (L x))
    (live : ∃ x, Group H Δ P x ∧ ∃ w, ¬Rank.FixedBy (L x) w) : 64 ≤ b :=
  dimension W (by decide) avail det lin L action live

end

end SWP.Constituent
