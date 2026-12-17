import DFA.OrbitMixing
import DFA.InstructionPaths
import DFA.SmallSupport

/-!
# Five short words and their common centralizer
-/

/-! First and second moments for a short random word sending one
of a distribution of pairs to a match. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv
variable {E : Type} [Fintype E] {M : Law (Perm E)} {k : ℕ}

def hit (g : Perm E) (u : E × E) := bit (g u.1 = u.2)

lemma hit_first (a : Samples M k) (hi : 2 ≤ k) (u : E × E) :
    let r : ℚ := Fintype.card E
    r-1 ≤ r^2*M.avg (fun g => hit g u) := by
  let r : ℚ := Fintype.card E
  have pos : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ Fintype.card E from
    Fintype.card_pos_iff.mpr ⟨u.1⟩)
  have h := (a.one_point (by omega) u.1 u.2).1
  apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
  change r^2-1 ≤ r^2*r*M.avg (fun g => hit g u) at h
  change r*(r-1) ≤ r*(r^2*M.avg (fun g => hit g u))
  linarith

lemma hit_second (a : Samples M k) (hi : 2 ≤ k) (big : 2 ≤ Fintype.card E) (u v : E × E) :
    let r : ℚ := Fintype.card E
    r^3*M.avg (fun g => hit g u * hit g v) ≤ r+3+2*r^2*bit (u=v) := by
  let r : ℚ := Fintype.card E
  have hr : 2 ≤ r := by unfold r; exact_mod_cast big
  dsimp only
  by_cases e : u=v
  · subst v
    have eq (g : Perm E) : hit g u * hit g u = hit g u := by
      unfold hit bit; split <;> norm_num
    have h : r^2*r*M.avg (fun g => hit g u) ≤ r^2+1 := (a.one_point (by omega) _ _).2
    rw [bit_true (Eq.refl u),mul_one]
    simp only [eq]
    change r^3*M.avg (fun g => hit g u) ≤ r+3+2*r^2
    linarith [sq_nonneg r]
  rw [bit_false e,mul_zero,add_zero]
  have both (g : Perm E) : hit g u*hit g v = bit (g u.1=u.2 ∧ g v.1=v.2) := by
    by_cases p : g u.1 = u.2 <;> simp [hit,p]
  simp only [both]
  by_cases ok : ∃ g : Perm E, g u.1=u.2 ∧ g v.1=v.2
  · obtain ⟨g,h,j⟩ := ok
    have ne : u.1 ≠ v.1 := fun t => e (Prod.ext t (h.symm.trans ((congrArg g t).trans j)))
    have nv : u.2 ≠ v.2 := by rw [←h,←j]; exact g.injective.ne ne
    let p := mass M (fun w => w u.1=u.2 ∧ w v.1=v.2)
    have t : r^2*((r-1)*r)*p ≤ r^2+1 := (a.two_points hi ne nv).2
    change r^3*p ≤ r+3
    apply le_of_mul_le_mul_left _ (show 0 < r-1 by linarith)
    linarith
  push_neg at ok
  have z (g : Perm E) : bit (g u.1=u.2 ∧ g v.1=v.2) = 0 :=
    bit_false (fun p => ok g p.1 p.2)
  rw [show M.avg (fun g => bit (g u.1=u.2 ∧ g v.1=v.2)) = 0 by simp only [z,M.fixed],mul_zero]
  positivity

end
end DFA.DiameterProof.Paths

/-! A single further short word connects most of the points to a
single, prescribed orbit. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv
variable {E : Type} [Fintype E] {M : Law (Perm E)} {k : ℕ}

def no_link (L : Law (E × E)) (g : Perm E) : Prop :=
  ∀ u, L.ok u → g u.1 ≠ u.2

omit [Fintype E] in
lemma miss_squared (L : Law (E × E)) (g : Perm E) (r : ℚ) :
    bit (no_link L g) ≤ r^2*(L.avg (hit g)*L.avg (hit g)) - 2*(r*L.avg (hit g)) + 1 := by
  by_cases e : no_link L g
  · have z : L.avg (hit g) = 0 := by
      exact (L.congr (g:=fun _ => 0) (fun u hu => bit_false (e u hu))).trans (L.fixed _)
    rw [bit_true e,z]; norm_num
  rw [bit_false e]
  linarith only [sq_nonneg (r*L.avg (hit g)-1)]

theorem link_bound (a : Samples M k) (hi : 2 ≤ k) (big : 2 ≤ Fintype.card E)
    (L : Law (E × E)) :
    let r : ℚ := Fintype.card E
    r*mass M (no_link L) ≤ 5+2*r^2*coll L := by
  let r : ℚ := Fintype.card E
  let Z := fun g : Perm E => L.avg (hit g)
  have first : r-1 ≤ r^2*M.avg Z := by
    unfold Z
    rw [exchange M L,← L.scale]
    exact L.lower fun u _ => hit_first a hi u
  have prod (g : Perm E) : Z g * Z g =
      L.avg (fun u => L.avg (fun v => hit g u * hit g v)) := by
    simp only [L.scale,right_scale,Z]
  have second : r^3*M.avg (fun g => Z g*Z g) ≤ r+3+2*r^2*coll L := by
    simp only [prod]
    rw [exchange M L,← L.scale]
    apply le_trans (b:=L.avg (fun u => L.avg (fun v => r+3+2*r^2*bit (u=v))))
    · apply L.mono
      intro u _
      rw [exchange M L,←L.scale]
      exact L.mono fun v _ => hit_second a hi big u v
    simp only [L.add,L.scale,L.fixed,coll,le_refl]
  have d := M.mono (f:=fun g => bit (no_link L g)) (g:=fun g => r^2*(Z g*Z g) - 2*(r*Z g)+1)
    (fun g _ => miss_squared L g r)
  rw [M.add,M.sub,M.fixed,M.scale,M.scale,M.scale] at d
  change r*mass M (no_link L) ≤ 5+2*r^2*coll L
  apply (mul_le_mul_of_nonneg_left d (by unfold r; positivity : 0 ≤ r)).trans
  linarith only [first,second]

lemma link_pair (a : Samples M k) (hi : 2 ≤ k) (big : 2 ≤ Fintype.card E)
    (L T : Law E) :
    (Fintype.card E:ℚ)*mass M (no_link (joint L T)) ≤ 5+2*skew L*skew T := by
  apply le_trans (link_bound a hi big (joint L T))
  rw [coll_joint]
  unfold skew
  exact le_of_eq (by ring)

end
end DFA.DiameterProof.Paths

/-! A root, two words producing many endpoints, and a word connecting
the endpoint set to those of all but a tenth of the points. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {E : Type} [Fintype E] [DecidableEq E] {M : Law (Perm E)} {k : ℕ}

def detached (k : ℕ) (g : Perm E × Perm E) (x : E) (T : Perm E) :=
  univ.filter fun y => no_link (joint (endpoints k g x) (endpoints k g y)) T

theorem connected (a : Samples M (2*k)) (room : 2*k+2 ≤ Fintype.card E)
    (wide : Fintype.card E ≤ 2^k) (hi : 1 ≤ k)
    (large : 10*(5+2*loss k*loss k) ≤ Fintype.card E) :
    ∃ (g : Perm E × Perm E) (x : E) (T : Perm E), M.ok g.1 ∧ M.ok g.2 ∧ M.ok T ∧
      10*(detached k g x T).card ≤ Fintype.card E := by
  haveI : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨g,h,u,d⟩ := spread_pair a room wide
  let Y := allLaw E
  let L := endpoints k g
  let r : ℚ := Fintype.card E
  let l := (loss k : ℚ)
  obtain ⟨x,_,le⟩ := Y.pick_min (fun y => skew (L y))
  have small : skew (L x) ≤ l := le.trans d
  let P := fun y => no_link (joint (L x) (L y))
  let f := fun T => Y.avg fun y => bit (P y T)
  have Eavg : r*M.avg f ≤ 5+2*l*l := by
    unfold f
    rw [exchange M Y,← Y.scale]
    apply le_trans (b:=Y.avg (fun y => 5+2*skew (L x)*skew (L y)))
    · exact Y.mono fun y _ => link_pair a (by omega) (by omega) (L x) (L y)
    rw [Y.add,Y.fixed,Y.scale]
    have sn : 0 ≤ Y.avg (fun y => skew (L y)) := Y.lower fun y _ => skew_nonneg (L y)
    have a₁ := mul_le_mul_of_nonneg_left small (by norm_num : (0:ℚ) ≤ 2)
    have a₂ : 0 ≤ 2*l := by unfold l; positivity
    exact add_le_add_left (mul_le_mul a₁ d sn a₂) 5
  obtain ⟨T,c,p⟩ := M.pick_min f
  refine ⟨g,x,T,h,u,c,?_⟩
  have count : ((detached k g x T).card:ℚ) = r*f T := by
    unfold detached
    rw [←sum_bits]
    unfold r f Y allLaw
    rw [←card_univ,Law.uniform_mul]
  have t := (mul_le_mul_of_nonneg_left p (by unfold r; positivity : 0 ≤ r)).trans Eavg
  have q : ((detached k g x T).card:ℚ) ≤ 5+2*(loss k:ℚ)*loss k := count.le.trans t
  have q' : (detached k g x T).card ≤ 5+2*loss k*loss k := by exact_mod_cast q
  exact (Nat.mul_le_mul_left 10 q').trans large

end
end DFA.DiameterProof.Paths

/-! Two short words fixing x with no other common fixed point. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {E : Type} [Fintype E] [DecidableEq E] {M : Law (Perm E)} {k : ℕ}

lemma fixed_extra (a : Samples M k) (hi : 2 ≤ k) (big : 5 ≤ Fintype.card E) (x : E) :
    ∃ g, M.ok g ∧ g x=x ∧ 2*((univ.erase x).filter fun y => g y=y).card ≤ 3 := by
  let r : ℚ := Fintype.card E
  let b := mass M (fun g => g x = x)
  have hr : 5 ≤ r := by unfold r; exact_mod_cast big
  have pr : 0 < r := by linarith
  have h1 : 0 < r-1 := by linarith
  have p : r^2-1 ≤ r^2*r*b := (a.one_point (by omega) x x).1
  have hb : 0 < b := pos_of_mul_pos_right (lt_of_lt_of_le (by nlinarith) p) (by positivity)
  apply conditional_choice hb (fun g => ((univ.erase x).filter fun y => g y=y).card)
  push_cast
  rw [sum_on_event M _ (fun y g => g y = y)]
  apply le_of_mul_le_mul_left _ (show 0 < r^2*((r-1)*r) by positivity)
  have count : ((univ.erase x).card:ℚ) = r-1 := by
    rw [card_erase_of_mem (mem_univ x),card_univ,Nat.cast_sub (by omega),Nat.cast_one]
  have lim : r^2*((r-1)*r) * ∑ y ∈ univ.erase x, mass M (fun g => g x=x ∧ g y=y)
      ≤ (r-1)*(r^2+1) := by
    rw [mul_sum]
    apply le_trans (b:=∑ _ ∈ univ.erase x, (r^2+1))
    · apply sum_le_sum
      intro y hy
      have n := (mem_erase.mp hy).1.symm
      exact (a.two_points hi n n).2
    rw [sum_const,nsmul_eq_mul,count]
  have e : 2*(r^2+1) ≤ 3*(r^2-1) := by nlinarith
  have t := mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left p (by norm_num :
    (0:ℚ) ≤ 3))) h1.le
  linarith only [lim,t]

variable {S : Set (Perm E)}

theorem anchor (rich : Rich S) (a : Samples M k) (hi : 2 ≤ k)
    (big : 5 ≤ Fintype.card E) (x : E) :
    ∃ g h, M.ok g ∧ Sampling.Cost S (Fintype.card E^2) h ∧ g x=x ∧ h x=x ∧
      ∀ t, g t=t → h t=t → t=x := by
  obtain ⟨g,c,f,p⟩ := fixed_extra a hi big x
  let B := (univ.erase x).filter fun y => g y=y
  have one : B.card ≤ 1 := by unfold B; omega
  by_cases other : B.Nonempty
  · obtain ⟨y,hy⟩ := other
    have xy := (mem_erase.mp (mem_filter.mp hy).1).1.symm
    have h : (univ.erase x).card > 1 := by rw [card_erase_of_mem (mem_univ _),card_univ]; omega
    obtain ⟨z,hz⟩ := exists_mem_ne h y
    have xz := (mem_erase.mp hz.1).1.symm
    obtain ⟨w,hw,t⟩ := rich.represent (two xy) (two xz) (by rw [Fintype.card_bool]; omega)
    rw [Fintype.card_bool] at hw
    refine ⟨g,w,c,hw,f,t false,?_⟩
    intro u hu fu
    by_contra ne
    have e := card_le_one.mp one u (show u ∈ B from mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,hu⟩) y hy
    subst u
    exact hz.2 ((t true).symm.trans fu)
  refine ⟨g,1,c,.one _ _,f,rfl,?_⟩
  intro u hu _
  by_contra ne
  exact other ⟨u,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,hu⟩⟩

end
end DFA.DiameterProof.Paths

/-! Five short words with no large-support common centralizer.
This is the precise consequence needed when comparing conjugates. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Paths
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)} {k : ℕ}
  {g : Perm E × Perm E} {p T : Perm E} {x : E}

omit [Fintype E] [DecidableEq E] in
lemma run_commutes (a : p*g.1=g.1*p) (b : p*g.2=g.2*p) (w : List Bool) (y : E) :
    p (Paths.run g y w) = Paths.run g (p y) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    cases z
    · exact (DFunLike.congr_fun b _).trans (congrArg g.2 ih)
    · exact (DFunLike.congr_fun a _).trans (congrArg g.1 ih)

lemma commute_few (a : p*g.1=g.1*p) (b : p*g.2=g.2*p) (t : p*T=T*p)
    (fixed : p x=x) (k : ℕ) : p.support ⊆ detached k g x T := by
  intro y hy
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro _ ⟨_,⟨u,_,rfl⟩,_,⟨v,_,rfl⟩,rfl⟩ eq
  have h := DFunLike.congr_fun t (Paths.run g x (List.ofFn u))
  change T (Paths.run g x (List.ofFn u)) = Paths.run g y (List.ofFn v) at eq
  change p (T (Paths.run g x _)) = T (p (Paths.run g x _)) at h
  rw [eq,run_commutes a b,run_commutes a b,fixed,eq] at h
  apply mem_support.mp hy
  clear hy
  generalize List.ofFn v = w at h
  induction w with
  | nil => exact h
  | cons z w ih => exact ih ((if z then g.1 else g.2).injective h)

def CentralSmall (Y : Finset (Perm E)) : Prop :=
  ∀ p : Perm E, (∀ y ∈ Y, p*y=y*p) → 10*p.support.card ≤ Fintype.card E

theorem five_words (rich : Rich S) (room : 2*k+2 ≤ Fintype.card E)
    (wide : Fintype.card E ≤ 2^k) (hi : 1 ≤ k)
    (large : 10*(5+2*loss k*loss k) ≤ Fintype.card E) :
    ∃ Y : Finset (Perm E), Y.card ≤ 5 ∧
      (∀ y ∈ Y, Sampling.Cost S (Fintype.card E^(6*(2*k)+31)) y) ∧ CentralSmall Y := by
  have big : 5 ≤ Fintype.card E := by omega
  obtain ⟨M,words,a⟩ := rich.samples room
  obtain ⟨g,x,T,u,v,t,cap⟩ := connected a room wide hi large
  obtain ⟨i,j,h,c,hx,jx,anchor⟩ := anchor rich a (by omega) big x
  refine ⟨{g.1,g.2,T,i,j},?_,?_,?_⟩
  · apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact words _ u
    · exact words _ v
    · exact words _ t
    · exact words _ h
    · exact c.weaken (Nat.pow_le_pow_right (by omega) (by omega))
  intro p q
  have f := DFunLike.congr_fun (q i (by simp)) x
  have l := DFunLike.congr_fun (q j (by simp)) x
  simp only [Perm.mul_apply,hx,jx] at f l
  have fixed := anchor (p x) f.symm l.symm
  exact (Nat.mul_le_mul_left 10 (card_le_card (commute_few
    (q g.1 (by simp)) (q g.2 (by simp)) (q T (by simp)) fixed k))).trans cap

end
end DFA.DiameterProof

/-! An explicit threshold for the five short words. -/
namespace DFA.DiameterProof.Paths
variable {n j : ℕ}

lemma enough (h : 64 ≤ j) : 10*(5+2*loss (j+1)*loss (j+1)) ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have e : 3*loss (j+1+1) ≤ 4*loss (j+1) := by
      unfold loss
      nlinarith
    have p := Nat.mul_le_mul e e
    have q : loss (j+1+1)*loss (j+1+1) ≤ 2*(loss (j+1)*loss (j+1)) := by nlinarith
    rw [pow_succ]
    linarith

lemma enough_room (h : 2^64 ≤ n) :
    2*(Nat.log 2 n+1)+2 ≤ n ∧
      10*(5+2*loss (Nat.log 2 n+1)*loss (Nat.log 2 n+1)) ≤ n := by
  have p : n ≠ 0 := by omega
  have hi := (Nat.pow_le_iff_le_log (by decide : 1<2) p).mp h
  have e := (enough hi).trans (Nat.pow_log_le_self _ p)
  refine ⟨?_,e⟩
  let k := Nat.log 2 n+1
  have l : k ≤ loss k := by unfold loss; nlinarith
  have sq := Nat.mul_le_mul l l
  change 2*k+2 ≤ n
  change 10*(5+2*loss k*loss k) ≤ n at e
  nlinarith

end DFA.DiameterProof.Paths

/-! A bound polynomial in r to a logarithmic power. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Paths
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}

def centralLength (r : ℕ) := r^(6*(2*(Nat.log 2 r+1))+31)

theorem central_words (rich : Rich S) (big : 2^64 ≤ Fintype.card E) :
    ∃ Y : Finset (Perm E), Y.card ≤ 5 ∧
      (∀ y ∈ Y, Sampling.Cost S (centralLength (Fintype.card E)) y) ∧ CentralSmall Y := by
  have room := enough_room big
  exact five_words rich room.1 (Nat.lt_pow_succ_log_self (by decide) _).le
    (Nat.succ_pos _) room.2

end
end DFA.DiameterProof
