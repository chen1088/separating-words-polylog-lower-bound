import SWP.S03GroupWords.SimpleGroups.Coordinates
import SWP.S03GroupWords.Permutations.Actions

/-! # Pointwise transpositions and three-cycles for 9.6 -/

namespace SWP.Pure

section
open SWP.Support
variable {d : Nat} {a b c x : Fin d}

/-- This extended swap fixes every point when its two arguments coincide. -/
def trans (a b x : Fin d) := if x = a then b else if x = b then a else x

theorem trans_left (a b : Fin d) : trans a b a = b := by rw [trans,ite_eq_left rfl]

theorem trans_right (a b : Fin d) : trans a b b = a := by
  by_cases eq : b = a
  · rw [eq,trans_left]
  · rw [trans,ite_eq_right eq,ite_eq_left rfl]

theorem trans_fixed (l : x ≠ a) (r : x ≠ b) : trans a b x = x := by
  rw [trans,ite_eq_right l,ite_eq_right r]

theorem trans_same (a x : Fin d) : trans a a x = x := by
  by_cases eq : x = a
  · rw [eq,trans_left]
  · exact trans_fixed eq eq

theorem trans_symm (a b x : Fin d) : trans a b x = trans b a x := by
  by_cases ha : x = a
  · rw [ha,trans_left,trans_right]
  by_cases hb : x = b
  · rw [hb,trans_left,trans_right]
  · rw [trans_fixed ha hb,trans_fixed hb ha]

theorem trans_twice (a b x : Fin d) : trans a b (trans a b x) = x := by
  by_cases ha : x = a
  · rw [ha,trans_left,trans_right]
  by_cases hb : x = b
  · rw [hb,trans_right,trans_left]
  · rw [trans_fixed ha hb,trans_fixed ha hb]

theorem trans_inj (a b : Fin d) : Injective (trans a b) := by
  intro x y eq
  have h := congrArg (trans a b) eq
  rwa [trans_twice,trans_twice] at h

theorem move_trans {f : Fin d → Fin d} (inj : Injective f) (a b x : Fin d) :
    f (trans a b x) = trans (f a) (f b) (f x) := by
  by_cases ha : x = a
  · rw [ha,trans_left,trans_left]
  by_cases hb : x = b
  · rw [hb,trans_right,trans_right]
  · rw [trans_fixed ha hb,trans_fixed (fun e => ha (inj _ _ e)) (fun e => hb (inj _ _ e))]

def Triple (a b c : Fin d) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def cycle (a b c x : Fin d) := trans a c (trans a b x)

theorem cycle_a (t : Triple a b c) : cycle a b c a = b := by
  rw [cycle,trans_left,trans_fixed (Ne.symm t.1) t.2.2]

theorem cycle_b (a b c : Fin d) : cycle a b c b = c := by
  rw [cycle,trans_right,trans_left]

theorem cycle_c (t : Triple a b c) : cycle a b c c = a := by
  rw [cycle,trans_fixed (Ne.symm t.2.1) (Ne.symm t.2.2),trans_right]

theorem cycle_fixed (l : x ≠ a) (m : x ≠ b) (r : x ≠ c) : cycle a b c x = x := by
  rw [cycle,trans_fixed l m,trans_fixed l r]

theorem cycle_undo (a b c x : Fin d) : cycle a b c (cycle a c b x) = x := by
  rw [cycle,cycle,trans_twice,trans_twice]

theorem cycle_even (t : Triple a b c) : Support.Even (cycle a b c) :=
  ⟨[⟨a,c,t.2.1⟩,⟨a,b,t.1⟩],1,rfl,fun _ => rfl⟩

theorem move_cycle {f : Fin d → Fin d} (inj : Injective f) (a b c x : Fin d) :
    f (cycle a b c x) = cycle (f a) (f b) (f c) (f x) := by
  rw [cycle,move_trans inj,move_trans inj]; rfl

/-- Pointwise action of the commutator of f with the indicated cycle. -/
def step (f : Fin d → Fin d) (a b c x : Fin d) :=
  cycle (f a) (f b) (f c) (cycle a c b x)

theorem triple_rotate (t : Triple a b c) : Triple b c a :=
  ⟨t.2.2,Ne.symm t.1,Ne.symm t.2.1⟩

theorem triple_reverse (t : Triple a b c) : Triple a c b :=
  ⟨t.2.1,t.1,Ne.symm t.2.2⟩

end

section
open SWP.Support
variable {d k : Nat} {p y z : Fin d} {s : Flip d}

/-! ## Removing one point from a transposition word

Float the unique transposition involving the last point to the front.
Each cancellation deletes two letters. All remaining letters have their
endpoints in the strictly smaller initial interval.
-/

def Small (k : Nat) (ss : List (Flip d)) : Prop :=
  ∀ t ∈ ss, t.a.val < k ∧ t.b.val < k

def used (p y : Fin d) := if p = y then 0 else 1

theorem small_cons {ss : List (Flip d)} (h : Small k ss)
    (ha : s.a.val < k) (hb : s.b.val < k) : Small k (s::ss) := by
  intro t ht
  cases ht with
  | head => exact ⟨ha,hb⟩
  | tail _ h' => exact h _ h'

theorem under (le : y.val ≤ p.val) (ne : y ≠ p) : y.val < p.val :=
  Nat.lt_of_le_of_ne le (fun eq => ne (Fin.ext eq))

theorem flip_cases (ha : s.a.val ≤ p.val) (hb : s.b.val ≤ p.val) :
    (s.a.val < p.val ∧ s.b.val < p.val) ∨
    ∃ z : Fin d, z.val < p.val ∧ ∀ x, s.act x = trans p z x := by
  by_cases l : s.a = p
  · right
    refine ⟨s.b,under hb (fun e => s.ne (l.trans e.symm)),?_⟩
    intro x; rw [← l]; rfl
  by_cases r : s.b = p
  · right
    refine ⟨s.a,under ha l,?_⟩
    intro x; rw [← r,trans_symm]; rfl
  · exact .inl ⟨under ha l,under hb r⟩

theorem flip_bound (ha : s.a.val ≤ p.val) (hb : s.b.val ≤ p.val)
    (hy : y.val ≤ p.val) : (s.act y).val ≤ p.val := by
  by_cases l : y = s.a
  · rw [l,s.left]; exact hb
  by_cases r : y = s.b
  · rw [r,s.right]; exact ha
  · rw [s.fixed l r]; exact hy

theorem used_map (h : s.act p = p) (y : Fin d) : used p (s.act y) = used p y := by
  by_cases eq : p = y
  · rw [← eq,h]
  have ne : p ≠ s.act y := fun e => eq (trans_inj s.a s.b p y (h.trans e))
  rw [used,ite_eq_right ne,used,ite_eq_right eq]

theorem interchange (zp : z ≠ p) (yz : y ≠ z) (i : Fin d) :
    trans p z (trans p y i) = trans p y (trans y z i) := by
  rw [move_trans (trans_inj p y) y z,trans_right,trans_fixed zp (Ne.symm yz)]

theorem peel (p : Fin d) (xs : List (Flip d)) (h : Small (p.val+1) xs) :
    ∃ (y : Fin d) (ys : List (Flip d)) (t : Nat),
      y.val ≤ p.val ∧ Small p.val ys ∧ xs.length = (t+t)+(ys.length+used p y) ∧
      ∀ i, Support.run xs i = trans p y (Support.run ys i) := by
  induction xs with
  | nil =>
    refine ⟨p,[],0,Nat.le_refl _,(fun _ h => nomatch h),?_,?_⟩
    · rw [used,ite_eq_left rfl]; rfl
    · exact fun i => (trans_same p i).symm
  | cons s ss ih =>
    obtain ⟨l,r⟩ := h s (.head _)
    obtain ⟨y,ys,t,hy,sm,len,runEq⟩ := ih (fun i hi => h i (.tail _ hi))
    have la := Nat.le_of_lt_succ l
    have rb := Nat.le_of_lt_succ r
    rcases flip_cases (p:=p) (s:=s) la rb with ⟨a,b⟩ | ⟨z,lt,eq⟩
    · have fix : s.act p = p := s.fixed
        (fun e => Nat.lt_irrefl _ (e ▸ a : s.a.val < s.a.val))
        (fun e => Nat.lt_irrefl _ (e ▸ b : s.b.val < s.b.val))
      refine ⟨s.act y,s::ys,t,flip_bound la rb hy,small_cons sm a b,?_,?_⟩
      · rw [List.length_cons,len,used_map fix,List.length_cons,Nat.succ_add]
        rfl
      · intro i
        rw [Support.run,runEq,Support.run]
        have e := move_trans (trans_inj s.a s.b) p y (Support.run ys i)
        change s.act (trans p y (Support.run ys i)) =
          trans (s.act p) (s.act y) (s.act (Support.run ys i)) at e
        rwa [fix] at e
    have zp : z ≠ p := fun e => Nat.lt_irrefl _ (e ▸ lt : p.val < p.val)
    by_cases py : p = y
    · refine ⟨z,ys,t,Nat.le_of_lt lt,sm,?_,?_⟩
      · rw [List.length_cons,len,used,ite_eq_left py,used,ite_eq_right (Ne.symm zp)]; rfl
      · intro i; rw [Support.run,runEq,← py,trans_same,eq]
    by_cases yz : y = z
    · refine ⟨p,ys,t+1,Nat.le_refl _,sm,?_,?_⟩
      · rw [List.length_cons,len,used,ite_eq_right py,used,ite_eq_left rfl,
          Nat.add_add_add_comm t 1 t 1,Nat.add_right_comm (t+t) (1+1)]
        rfl
      · intro i; rw [Support.run,runEq,yz,eq,trans_twice,trans_same]
    · let u : Flip d := ⟨y,z,yz⟩
      refine ⟨y,u::ys,t,hy,small_cons sm (under hy (Ne.symm py)) lt,?_,?_⟩
      · rw [List.length_cons,len,List.length_cons,Nat.succ_add]; rfl
      · intro i; rw [Support.run,runEq,eq,interchange zp yz]; rfl

end

section
open SWP.Support
variable {d k : Nat} {f : Fin d → Fin d}

/-! ## A short even spelling without a parity axiom -/

theorem normalize (k : Nat) (le : k ≤ d) (xs : List (Flip d)) (sm : Small k xs) :
    ∃ (zs : List (Flip d)) (t : Nat), zs.length ≤ k ∧ (0 < k → zs.length < k) ∧
      xs.length = t+t + zs.length ∧ ∀ i, Support.run xs i = Support.run zs i := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],0,Nat.le_refl _,fun h => h,rfl,fun i => rfl⟩
    | cons s ss => exact (Nat.not_lt_zero _ (sm s (.head _)).1).elim
  | succ k ih =>
    let p : Fin d := ⟨k,le⟩
    obtain ⟨y,ys,t,hy,small,len,eq⟩ := peel p xs sm
    obtain ⟨zs,u,sz,short,ln,ez⟩ := ih (Nat.le_of_succ_le le) ys small
    rw [ln, Nat.add_assoc (u+u), ← Nat.add_assoc (t+t),
      Nat.add_add_add_comm t t u u] at len
    by_cases e : p = y
    · refine ⟨zs,t+u,Nat.le_succ_of_le sz,fun _ => Nat.lt_succ_of_le sz,?_,?_⟩
      · rw [used,ite_eq_left e] at len; exact len
      · intro i; rw [eq,← e,trans_same,ez]
    · have lt : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (under hy (Ne.symm e))
      have less : (⟨p,y,e⟩ :: zs : List (Flip d)).length < k+1 :=
        Nat.succ_lt_succ (short lt)
      refine ⟨⟨p,y,e⟩::zs,t+u,Nat.le_of_lt less,fun _ => less,?_,?_⟩
      · rw [used,ite_eq_right e] at len; exact len
      · intro i; rw [eq,ez]; rfl

theorem even_tail {n t j : Nat} (e : j+j = t+t+n) : ∃ r, n = r+r := by
  have le : t ≤ j := by
    by_cases h : t ≤ j
    · exact h
    · have lt := Nat.lt_of_not_le h
      have low := Nat.add_lt_add lt lt
      have high : t+t ≤ j+j := by rw [e]; exact Nat.le_add_right _ _
      exact (Nat.not_le_of_lt low high).elim
  obtain ⟨r,er⟩ := SWP.gap le
  rw [← er,Nat.add_add_add_comm t r t r] at e
  exact ⟨r,SWP.cancel_nat (z:=t+t) (by rw [Nat.add_comm n,Nat.add_comm (r+r)]; exact e.symm)⟩

theorem short_even (pos : 0 < d) (h : Support.Even f) :
    ∃ (zs : List (Flip d)) (r : Nat), zs.length < d ∧ zs.length = r+r ∧
      ∀ i, Support.run zs i = f i := by
  obtain ⟨xs,j,lx,ex⟩ := h
  obtain ⟨zs,t,_,short,len,eq⟩ := normalize d (Nat.le_refl _) xs
    (fun s _ => ⟨s.a.isLt,s.b.isLt⟩)
  obtain ⟨r,hr⟩ := even_tail (lx.symm.trans len)
  exact ⟨zs,r,short pos,hr,fun i => (eq i).symm.trans (ex i)⟩

/-- Every pair has an intermediate transposition through which to
factor. This includes equal pairs and both orientations of a swap. -/
theorem bridge_pair (s t : Flip d) :
    ∃ a b c e : Fin d, a ≠ b ∧ a ≠ c ∧ c ≠ e ∧
      ∀ i, s.act (t.act i) = trans a b (trans a c (trans c a (trans c e i))) := by
  have bridge (a b c e : Fin d) (i : Fin d) :
      trans a b (trans c e i) = trans a b (trans a c (trans c a (trans c e i))) := by
    rw [trans_symm c a,trans_twice]
  by_cases h : s.a = t.a
  · refine ⟨s.a,s.b,t.b,t.a,s.ne,fun e => t.ne (h.symm.trans e),Ne.symm t.ne,?_⟩
    intro i
    change trans s.a s.b (trans t.a t.b i) = _
    rw [trans_symm t.a t.b]
    exact bridge _ _ _ _ _
  · exact ⟨s.a,s.b,t.a,t.b,s.ne,h,t.ne,bridge _ _ _ _⟩

end

section
open SWP.Support SWP.Probability
variable {d : Nat} {a b c x y z : Fin d}

/-! ## Fresh points and triple transitivity in degrees at least five -/

theorem outside_four (h : 5 ≤ d) (a b c e : Fin d) :
    ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ e := by
  rcases Coord.finite_cases (fun t => t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ e)
    (fun _ => Decidable.em _) with ex | none
  · exact ex
  let δ := fun (u v : Fin d) => if u = v then 1 else 0
  have le : sumFin d (fun _ => 1) ≤ sumFin d
      (fun i => (δ a i + δ b i) + (δ c i + δ e i)) := by
    apply sumFin_mono
    intro i
    unfold δ
    by_cases ha : a = i
    · rw [ite_eq_left ha]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    by_cases hb : b = i
    · rw [ite_eq_left hb]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    by_cases hc : c = i
    · rw [ite_eq_left hc]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    by_cases he : e = i
    · rw [ite_eq_left he]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    · exact (none i ⟨Ne.symm ha,Ne.symm hb,Ne.symm hc,Ne.symm he⟩).elim
  rw [sumFin_const,Nat.mul_one,sumFin_add,sumFin_add,sumFin_add] at le
  unfold δ at le
  rw [sumFin_delta,sumFin_delta,sumFin_delta,sumFin_delta] at le
  exact (Nat.not_le_of_lt (show 4 < d from h) le).elim

theorem align (u : Triple a b c) (v : Triple x y z) :
    ∃ f : Fin d → Fin d, Injective f ∧ f a = x ∧ f b = y ∧ f c = z := by
  let p := trans a x
  have pi : Injective p := trans_inj _ _
  have pa : p a = x := trans_left a x
  have pb : x ≠ p b := fun e => u.1 (pi _ _ (pa.trans e))
  let q := fun i => trans (p b) y (p i)
  have qi : Injective q := fun i j e => pi i j (trans_inj _ _ _ _ e)
  have qa : q a = x := by unfold q; rw [pa,trans_fixed pb v.1]
  have qb : q b = y := trans_left _ _
  have xc : x ≠ q c := fun e => u.2.1 (qi _ _ (qa.trans e))
  have yc : y ≠ q c := fun e => u.2.2 (qi _ _ (qb.trans e))
  exact ⟨fun i => trans (q c) z (q i),fun i j e => qi i j (trans_inj _ _ _ _ e),
    by change trans (q c) z (q a) = x; rw [qa,trans_fixed xc v.2.1],by change trans (q c) z (q b) = y; rw [qb,trans_fixed yc v.2.2],trans_left _ _⟩

theorem triple_transitive (h : 5 ≤ d) (u : Triple a b c) (v : Triple x y z) :
    ∃ f : Fin d → Fin d, Support.Even f ∧ f a = x ∧ f b = y ∧ f c = z := by
  obtain ⟨f,inj,e₁,e₂,e₃⟩ := align u v
  rcases parity_of_injective inj with even | odd
  · exact ⟨f,even,e₁,e₂,e₃⟩
  obtain ⟨p,px,py,pz,_⟩ := outside_four h x y z z
  obtain ⟨q,qx,qy,qz,qp⟩ := outside_four h x y z p
  have sw : Odd (trans q p) := ⟨[⟨q,p,qp⟩],0,rfl,fun _ => rfl⟩
  exact ⟨_,sw.mul odd,by rw [e₁,trans_fixed (Ne.symm qx) (Ne.symm px)],
    by rw [e₂,trans_fixed (Ne.symm qy) (Ne.symm py)],
    by rw [e₃,trans_fixed (Ne.symm qz) (Ne.symm pz)]⟩

end

section
open SWP.Support
variable {d : Nat} {a b c e : Fin d} {f : Fin d → Fin d}

/-! ## Two commutators suffice to produce a three-cycle

If there is a chain of four distinct points or a swapped pair and a
fixed point, one commutator works. Otherwise the first commutator creates
one of these configurations. The argument includes degrees 5, 6 and 7.
-/

def Ready (f : Fin d → Fin d) : Prop :=
  (∃ a b c, Triple a b c ∧ f a = b ∧ f b = a ∧ f c = c) ∨
  (∃ a b c e, Triple a b c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ f a = b ∧ f b = c ∧ f c = e)

theorem step_pair (t : Triple a b c) (ha : f a = b) (hb : f b = a) (hc : f c = c) :
    ∀ x, step f a b c x = cycle a b c x := by
  intro x
  rw [step,ha,hb,hc]
  have u := triple_reverse t
  have v : Triple b a c := ⟨Ne.symm t.1,t.2.2,t.2.1⟩
  by_cases p : x = a
  · rw [p,cycle_a u,cycle_c v,cycle_a t]
  by_cases q : x = b
  · rw [q,cycle_c u,cycle_b,cycle_b]
  by_cases r : x = c
  · rw [r,cycle_b,cycle_a v,cycle_c t]
  · rw [cycle_fixed p r q,cycle_fixed q p r,cycle_fixed p q r]

theorem step_chain (t : Triple a b c) (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c)
    (ha : f a = b) (hb : f b = c) (hc : f c = e) :
    ∀ x, step f a b c x = cycle a e b x := by
  intro x
  rw [step,ha,hb,hc]
  have u := triple_reverse t
  have v : Triple b c e := ⟨t.2.2,Ne.symm eb,Ne.symm ec⟩
  have w : Triple a e b := ⟨Ne.symm ea,t.1,eb⟩
  by_cases p : x = a
  · rw [p,cycle_a u,cycle_b,cycle_a w]
  by_cases q : x = b
  · rw [q,cycle_c u,cycle_fixed t.1 t.2.1 (Ne.symm ea),cycle_c w]
  by_cases r : x = c
  · rw [r,cycle_b,cycle_a v,cycle_fixed (Ne.symm t.2.1) (Ne.symm ec) (Ne.symm t.2.2)]
  by_cases s : x = e
  · rw [s,cycle_fixed ea ec eb,cycle_c v,cycle_b]
  · rw [cycle_fixed p r q,cycle_fixed q r s,cycle_fixed p s q]

theorem Ready.finish (h : Ready f) :
    ∃ a b c, Triple a b c ∧ ∃ x y z, Triple x y z ∧ ∀ i, step f a b c i = cycle x y z i := by
  rcases h with ⟨a,b,c,t,ha,hb,hc⟩ | ⟨a,b,c,e,t,ea,eb,ec,ha,hb,hc⟩
  · exact ⟨a,b,c,t,a,b,c,t,step_pair t ha hb hc⟩
  · exact ⟨a,b,c,t,a,e,b,⟨Ne.symm ea,t.1,eb⟩,step_chain t ea eb ec ha hb hc⟩

theorem prepare_pair (h : 5 ≤ d) (inj : Injective f) (ab : a ≠ b)
    (ha : f a = b) (hb : f b = a) :
    Ready f ∨ ∃ x y z, Triple x y z ∧ Ready (step f x y z) := by
  obtain ⟨c,ca,cb,_,_⟩ := outside_four h a b b b
  have t : Triple a b c := ⟨ab,Ne.symm ca,Ne.symm cb⟩
  by_cases fixed : f c = c
  · exact .inl (.inl ⟨a,b,c,t,ha,hb,fixed⟩)
  have fca : f c ≠ a := fun e => cb (inj _ _ (e.trans hb.symm))
  have fcb : f c ≠ b := fun e => ca (inj _ _ (e.trans ha.symm))
  have v : Triple b a (f c) := ⟨Ne.symm ab,Ne.symm fcb,Ne.symm fca⟩
  obtain ⟨x,xa,xb,xc,xf⟩ := outside_four h a b c (f c)
  refine .inr ⟨a,b,c,t,.inl ⟨a,c,x,⟨Ne.symm ca,Ne.symm xa,Ne.symm xc⟩,?_,?_,?_⟩⟩
  · rw [step,ha,hb,cycle_a (triple_reverse t),cycle_fixed cb ca (Ne.symm fixed)]
  · rw [step,ha,hb,cycle_b,cycle_a v]
  · rw [step,ha,hb,cycle_fixed xa xc xb,cycle_fixed xb xa xf]

theorem prepare_three (h : 5 ≤ d) (inj : Injective f) (t : Triple a b c)
    (ha : f a = b) (hb : f b = c) (hc : f c = a) :
    ∃ x y z, Triple x y z ∧ Ready (step f x y z) := by
  obtain ⟨e,ea,eb,ec,_⟩ := outside_four h a b c c
  have v : Triple a b e := ⟨t.1,Ne.symm ea,Ne.symm eb⟩
  have fea : f e ≠ a := fun u => ec (inj _ _ (u.trans hc.symm))
  have feb : f e ≠ b := fun u => ea (inj _ _ (u.trans ha.symm))
  have fec : f e ≠ c := fun u => eb (inj _ _ (u.trans hb.symm))
  have w : Triple b c (f e) := ⟨t.2.2,Ne.symm feb,Ne.symm fec⟩
  refine ⟨a,b,e,v,?_⟩
  by_cases fixed : f e = e
  · obtain ⟨x,xa,xb,xc,xe⟩ := outside_four h a b c e
    refine .inl ⟨a,b,x,⟨t.1,Ne.symm xa,Ne.symm xb⟩,?_,?_,?_⟩
    · rw [step,ha,hb,cycle_a (triple_reverse v),fixed,cycle_c (show Triple b c e from ⟨t.2.2,Ne.symm eb,Ne.symm ec⟩)]
    · rw [step,ha,hb,cycle_c (triple_reverse v),cycle_fixed t.1 t.2.1 (Ne.symm fea)]
    · rw [step,ha,hb,fixed,cycle_fixed xa xe xb,cycle_fixed xb xc xe]
  · refine .inr ⟨a,e,c,f e,⟨Ne.symm ea,t.2.1,ec⟩,fea,fixed,fec,?_,?_,?_⟩
    · rw [step,ha,hb,cycle_a (triple_reverse v),cycle_fixed eb ec (Ne.symm fixed)]
    · rw [step,ha,hb,cycle_b,cycle_a w]
    · rw [step,ha,hb,cycle_fixed (Ne.symm t.2.1) (Ne.symm ec) (Ne.symm t.2.2),cycle_b]

theorem prepare (h : 5 ≤ d) (inj : Injective f) (ha : f a ≠ a) :
    Ready f ∨ ∃ x y z, Triple x y z ∧ Ready (step f x y z) := by
  by_cases e : f (f a) = a
  · exact prepare_pair h inj (Ne.symm ha) rfl e
  have t : Triple a (f a) (f (f a)) :=
    ⟨Ne.symm ha,Ne.symm e,fun ne => ha (inj _ _ ne.symm)⟩
  by_cases fixed : f (f (f a)) = a
  · exact .inr (prepare_three h inj t rfl rfl fixed)
  · exact .inl (.inr ⟨a,f a,f (f a),f (f (f a)),t,fixed,
      fun e' => e (inj _ _ e'),fun e' => ha (inj _ _ (inj _ _ e')),rfl,rfl,rfl⟩)

end

section
open SWP.PositiveWalk
open SWP.Support (Action Even)
open SWP.KernelTests (Normal CostLaws cost times comm commWord conjugateWord)
variable {n d r j k : Nat} {G : FinGroup n} {A : Action G d} {S : Fin r → Fin n}
  {N M : Fin n → Prop} {W : Type} [Zero W] [Add W] [LE W] {ω : Fin r → W} {w : W}
  {f g : Fin d → Fin d} {a b c : Fin d}

/-! ## Lifting a pure three-cycle through a normal subgroup

The witness belongs to the normal subgroup N. The lift must also lie in M,
the intersection of the kernels of all other label maps.
-/

structure Detected (A : Action G d) (S : Fin r → Fin n) (ω : Fin r → W)
    (N M : Fin n → Prop) (w : W) : Prop where
  nonneg : 0 ≤ w
  normal : Normal G N
  other : Normal G M
  witness : ∃ x : SignedWord r, N (evalWord G S x) ∧ cost ω x ≤ w ∧
    ∃ a, A.act (evalWord G S x) a ≠ a
  lift : ∀ f, Even f → ∃ y : SignedWord r, M (evalWord G S y) ∧ cost ω y ≤ w ∧
    ∀ i, A.act (evalWord G S y) i = f i

def Realizes (A : Action G d) (S : Fin r → Fin n) (ω : Fin r → W)
    (N M : Fin n → Prop) (w : W) (j : Nat) (f : Fin d → Fin d) : Prop :=
  ∃ x : SignedWord r, N (evalWord G S x) ∧ M (evalWord G S x) ∧
    cost ω x ≤ times w j ∧ ∀ i, A.act (evalWord G S x) i = f i

theorem Realizes.congr (h : Realizes A S ω N M w j f) (eq : ∀ i, f i = g i) :
    Realizes A S ω N M w j g := by
  obtain ⟨x,hn,hm,le,e⟩ := h
  exact ⟨x,hn,hm,le,fun i => (e i).trans (eq i)⟩

theorem Realizes.mono (h : Realizes A S ω N M w j f) (L : CostLaws W)
    (p : 0 ≤ w) (le : j ≤ k) : Realizes A S ω N M w k f := by
  obtain ⟨x,hn,hm,hx,e⟩ := h
  exact ⟨x,hn,hm,L.trans hx (KernelTests.times_mono L p le),e⟩

theorem act_conjugate {x y : Fin n} (e : ∀ i, A.act y i = cycle a b c i) (i : Fin d) :
    A.act (conjugate G x y) i = cycle (A.act x a) (A.act x b) (A.act x c) i := by
  rw [conjugate,A.mul,A.mul,e,move_cycle (A.inj _),A.redo]

theorem act_comm {x y : Fin n} (ex : ∀ i, A.act x i = f i)
    (ey : ∀ i, A.act y i = cycle a b c i) (i : Fin d) :
    A.act (KernelTests.comm G x y) i = step f a b c i := by
  have e : A.act (G.inv y) i = cycle a c b i := by
    apply A.inj y
    rw [A.redo,ey,cycle_undo]
  rw [KernelTests.comm,A.mul,act_conjugate ey,e,ex,ex,ex]; rfl

theorem eval_comm (G : FinGroup n) (S : Fin r → Fin n) (x y : SignedWord r) :
    evalWord G S (commWord x y) = KernelTests.comm G (evalWord G S x) (evalWord G S y) := by
  rw [KernelTests.commWord,KernelTests.eval_append,KernelTests.eval_conjugate,KernelTests.eval_inverse]
  rfl

theorem comm_lift (L : CostLaws W) (h : Detected A S ω N M w) {x : SignedWord r}
    (hx : N (evalWord G S x)) (le : cost ω x ≤ times w j)
    (ex : ∀ i, A.act (evalWord G S x) i = f i) (t : Triple a b c) :
    Realizes A S ω N M w (j+1+j+1) (step f a b c) := by
  obtain ⟨y,hy,ly,ey⟩ := h.lift _ (cycle_even t)
  refine ⟨commWord x y,?_,?_,?_,?_⟩
  · rw [eval_comm]; exact KernelTests.comm_left h.normal hx _
  · rw [eval_comm]; exact KernelTests.comm_right h.other hy _
  · rw [KernelTests.commWord,KernelTests.cost_append L,KernelTests.cost_inverse L,KernelTests.cost_conjugate L,
      KernelTests.times_add L w (j+1+j) 1,KernelTests.times_add L w (j+1) j,
      KernelTests.times_add L w j 1,KernelTests.times_one L]
    exact L.mono (L.mono (L.mono le ly) le) ly
  · intro i; rw [eval_comm]; exact act_comm ex ey i

theorem finish_lift (L : CostLaws W) (h : Detected A S ω N M w) {x : SignedWord r}
    (hx : N (evalWord G S x)) (le : cost ω x ≤ times w 4)
    (ex : ∀ i, A.act (evalWord G S x) i = f i) (ready : Ready f) :
    ∃ a b c, Triple a b c ∧ Realizes A S ω N M w 10 (cycle a b c) := by
  obtain ⟨p,q,t,ht,a,b,c,abc,eq⟩ := ready.finish
  exact ⟨a,b,c,abc,(comm_lift L h hx le ex ht).congr eq⟩

theorem first_cycle (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w) :
    ∃ a b c, Triple a b c ∧ Realizes A S ω N M w 10 (cycle a b c) := by
  obtain ⟨x,hx,le,i,move⟩ := h.witness
  have one : cost ω x ≤ times w 1 := by rw [KernelTests.times_one L]; exact le
  rcases prepare hd (A.inj _) move with ready | ⟨a,b,c,t,ready⟩
  · have four := L.trans one (KernelTests.times_mono L h.nonneg (show 1 ≤ 4 by decide))
    exact finish_lift L h hx four (fun _ => rfl) ready
  · obtain ⟨y,hy,_,ly,ey⟩ := comm_lift L h hx one (fun _ => rfl) t
    exact finish_lift L h hy ly ey ready

theorem any_cycle (L : CostLaws W) (hd : 5 ≤ d) (h : Detected A S ω N M w)
    (t : Triple a b c) : Realizes A S ω N M w 12 (cycle a b c) := by
  obtain ⟨p,q,s,hs,x,hn,hm,le,ex⟩ := first_cycle L hd h
  obtain ⟨f,hf,hp,hq,ht⟩ := triple_transitive hd hs t
  obtain ⟨y,_,ly,ey⟩ := h.lift f hf
  refine ⟨conjugateWord y x,?_,?_,?_,?_⟩
  · rw [KernelTests.eval_conjugate]; exact (h.normal.2 _ _).mpr hn
  · rw [KernelTests.eval_conjugate]; exact (h.other.2 _ _).mpr hm
  · rw [KernelTests.cost_conjugate L,show 12 = 1+10+1 from rfl,
      KernelTests.times_add L w (1+10) 1,KernelTests.times_add L w 1 10,KernelTests.times_one L]
    exact L.mono (L.mono ly le) ly
  · intro i
    rw [KernelTests.eval_conjugate,act_conjugate ex,ey,ey,ey,hp,hq,ht]

end

end SWP.Pure
