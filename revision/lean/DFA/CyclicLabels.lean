import DFA.TupleGates

/-!
# Periods, labels and cyclic phases of a stream

A single nonblank symbol suffices for small sections. A stream is
represented by its successive values, with the phase of its first
entry fixed by a lexicographic comparison of labelled rotations.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Finset

variable {G H : Type} {a b : ℕ → G} {h k n t : ℕ}

def turn (t : ℕ) (a : ℕ → G) := fun j => a (t+j)
def Repeats (a : ℕ → G) (h : ℕ) := turn h a=a
structure Exact (a : ℕ → G) (h : ℕ) : Prop where
  pos : 0<h
  least : ∀ t, Repeats a t ↔ h∣t

@[simp] lemma turn_zero (a : ℕ → G) : turn 0 a=a := by funext; simp [turn]
lemma turn_add (a : ℕ → G) (s t : ℕ) : turn t (turn s a) = turn (s+t) a := by
  funext; simp [turn,add_assoc]
lemma turn_map (f : G → H) (a : ℕ → G) (t : ℕ) : turn t (f ∘ a) = f ∘ turn t a := rfl

lemma Repeats.add (p : Repeats a h) (s : ℕ) : a (h+s)=a s := congrFun p s
lemma Repeats.plus (p : Repeats a h) (s : ℕ) : a (s+h)=a s := by rw [Nat.add_comm]; exact p.add _
lemma Repeats.map (p : Repeats a h) (f : G → H) : Repeats (f ∘ a) h := by
  rw [Repeats,turn_map,show turn h a=a from p]
lemma Repeats.turn (p : Repeats a h) (s : ℕ) : Repeats (Deep.turn s a) h := by
  rw [Repeats,turn_add,Nat.add_comm,← turn_add,show Deep.turn h a=a from p]

lemma Repeats.mult (p : Repeats a h) (d : h∣n) : Repeats a n := by
  obtain ⟨u,rfl⟩ := d
  induction u with
  | zero => rw [mul_zero,Repeats,turn_zero]
  | succ u ih =>
    rw [Nat.mul_succ,Repeats,← turn_add,show Deep.turn (h*u) a=a from ih]
    exact p

lemma Repeats.mod (p : Repeats a h) (s : ℕ) : a (s%h)=a s :=
  ((p.mult (dvd_mul_right _ _)).plus (s%h)).symm.trans (congrArg a (Nat.mod_add_div s h))

lemma Repeats.same (p : Repeats a h) {s : ℕ} (eq : s ≡ t [MOD h]) : a s=a t :=
  (p.mod s).symm.trans ((congrArg a eq).trans (p.mod t))

lemma Repeats.turn_same (p : Repeats a h) {s : ℕ} (eq : s ≡ t [MOD h]) :
    Deep.turn s a=Deep.turn t a := funext fun j => p.same (eq.add_right j)

lemma Repeats.ext (p : Repeats a h) (q : Repeats b h) (pos : 0<h)
    (e : ∀ j<h, a j=b j) : a=b :=
  funext fun j => (p.mod j).symm.trans ((e _ (Nat.mod_lt j pos)).trans (q.mod j))

lemma Repeats.min (p : Repeats a h) (pos : 0<h) : ∃ d, d∣h ∧ Exact a d := by
  have iter (n : ℕ) : (Deep.turn 1)^[n] a=Deep.turn n a := by
    induction n with
    | zero => rw [iterate_zero_apply,turn_zero]
    | succ n ih => rw [iterate_succ_apply',ih,turn_add]
  let d := minimalPeriod (Deep.turn 1) a
  have iff (n) : Repeats a n ↔ d∣n := by
    unfold d
    rw [← isPeriodicPt_iff_minimalPeriod_dvd,IsPeriodicPt,IsFixedPt,iter]
    rfl
  have dv := (iff h).mp p
  exact ⟨d,dv,Nat.pos_of_dvd_of_pos dv pos,iff⟩

lemma Exact.rep (p : Exact a h) : Repeats a h := (p.least _).mpr dvd_rfl

lemma Exact.map {f : G → H} (p : Exact a h) (inj : Injective f) : Exact (f ∘ a) h := by
  refine ⟨p.pos,fun n => ?_⟩
  rw [← p.least]
  exact ⟨fun e => funext fun i => inj (congrFun e i),fun e => e.map _⟩

lemma Exact.turn (p : Exact a h) (s : ℕ) : Exact (Deep.turn s a) h := by
  have back : Deep.turn (h-s%h) (Deep.turn s a)=a := by
    rw [p.rep.turn_same (Nat.mod_modEq s h).symm,turn_add,
      Nat.add_sub_of_le (Nat.mod_lt _ p.pos).le]
    exact p.rep
  refine ⟨p.pos,fun n => ?_⟩
  rw [← p.least]
  exact ⟨fun e => back ▸ e.turn (h-s%h),fun e => e.turn _⟩

lemma Exact.restore (p : Exact a h) (j : Fin h) : Deep.turn (h-j.val) (Deep.turn j.val a) = a := by
  rw [turn_add,Nat.add_sub_of_le j.isLt.le]
  exact p.rep

lemma Exact.range (p : Exact a h) (s : ℕ) : Set.range (Deep.turn s a)=Set.range a := by
  have back := p.restore ⟨s%h,Nat.mod_lt _ p.pos⟩
  change Deep.turn (h-s%h) (Deep.turn (s%h) a)=a at back
  rw [p.rep.turn_same (Nat.mod_modEq _ _)] at back
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨s+i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨h-s%h+i,congrFun back i⟩

variable [Group G] [Fintype G] {B : ℕ}

def record (h : ℕ) (a : ℕ → G) (x : Fin h × G) := a x.1.val=x.2
def Canon (a : ℕ → G) (h : ℕ) :=
  ∀ (e : MulAut G) (j : Fin h), ¬Stream.Prior (record h (e ∘ turn j.val a)) (record h a)

omit [Group G] [Fintype G] in
lemma code_eq (p : Exact a h) (q : Exact b h) (e : record h a=record h b) : a=b := by
  apply p.rep.ext q.rep p.pos
  intro j hj
  exact (show record h a (⟨j,hj⟩,b j) from
    (congrFun e (⟨j,hj⟩,b j)).symm ▸ (show record h b (⟨j,hj⟩,b j) from rfl))

lemma Canon.any (m : Canon a h) (p : Exact a h) (e : MulAut G) (t : ℕ) :
    ¬Stream.Prior (record h (e ∘ turn t a)) (record h a) := by
  rw [p.rep.turn_same (Nat.mod_modEq t h).symm]
  exact m e ⟨t%h,Nat.mod_lt _ p.pos⟩

lemma canon_exists (p : Exact a h) : ∃ (e : MulAut G) (j : Fin h),
    Canon (e ∘ turn j.val a) h := by
  letI : Nonempty (Fin h) := ⟨⟨0,p.pos⟩⟩
  let code := fun z : MulAut G × Fin h => record h (z.1 ∘ turn z.2.val a)
  obtain ⟨⟨e,j⟩,_,m⟩ := Stream.champion code univ univ_nonempty
  refine ⟨e,j,fun f k => ?_⟩
  rw [turn_map,turn_add,p.rep.turn_same (Nat.mod_modEq (j.val+k.val) h).symm]
  exact m (f*e,⟨_,Nat.mod_lt _ p.pos⟩) (mem_univ _)

omit [Fintype G] in
lemma power_fixes (p : Exact a h) (gen : Stream.Full a) {e : MulAut G} {s : ℕ}
    (eq : e ∘ turn s a=a) : e^h=1 := by
  have each (n) : (e^n : MulAut G) ∘ turn (n*s) a=a := by
    induction n with
    | zero => rw [pow_zero,zero_mul,turn_zero]; rfl
    | succ n ih =>
      rw [pow_succ,Nat.succ_mul,add_comm,← turn_add]
      change (e^n : MulAut G) ∘ turn (n*s) (e ∘ turn s a)=a
      rw [eq,ih]
  have v := each h
  rw [show turn (h*s) a=a from p.rep.mult (dvd_mul_right _ _)] at v
  exact free_labels gen v

theorem same_canon (rig : Rigid B G) (rough : Phases.Rough B h)
    (p : Exact a h) (gen : Stream.Full a) (m : Canon a h) {e : MulAut G} {s : ℕ}
    (n : Canon (e ∘ turn s a) h) : e=1 ∧ h∣s := by
  let b := e ∘ turn s a
  have q : Exact b h := (p.turn _).map e.injective
  have back : e.symm ∘ turn (h-s%h) b=a := by
    have r := p.restore ⟨s%h,Nat.mod_lt _ p.pos⟩
    change Deep.turn (h-s%h) (Deep.turn (s%h) a)=a at r
    rw [p.rep.turn_same (Nat.mod_modEq _ _)] at r
    unfold b
    rw [turn_map,r]
    exact funext fun _ => e.symm_apply_apply _
  have z := n.any q e.symm (h-s%h)
  rw [back] at z
  have eq := code_eq q p (Stream.agree (m.any p e s) z)
  have one := rig p.pos rough e (power_fixes p gen eq)
  refine ⟨one,(p.least _).mp ?_⟩
  change e ∘ turn s a=a at eq
  rw [one] at eq
  exact eq

end
end DFA.Deep
