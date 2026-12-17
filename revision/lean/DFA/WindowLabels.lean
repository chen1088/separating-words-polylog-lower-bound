import DFA.CyclicLabels

/-!
# Tests on a finite window

The raw alphabet consists of offsets. On any periodic stream of period
at most R we can test its exact period, the winning label and the
winning phase using a window of length 4R+1.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Selector
variable {G H : Type} {a : ℕ → G} {R h k t b E : ℕ}

abbrev Window (R : ℕ) := Fin (4*R+1)
def clip (R i : ℕ) : Window R := ⟨i%(4*R+1),Nat.mod_lt _ (by omega)⟩
def sample (R : ℕ) (a : ℕ → G) := fun i : Window R => a i.val
def report (v : Window R → G) := fun t => v (clip R t)

lemma report_at (h : t≤4*R) : report (sample R a) t = a t :=
  congrArg a (Nat.mod_eq_of_lt (by omega))

lemma sample_full (p : Exact a h) (le : h≤R) :
    Set.range (sample R a) = Set.range a := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨⟨j%h,by have := Nat.mod_lt j p.pos; omega⟩,p.rep.mod _⟩

def periodTest (h : ℕ) (v : Window R → G) :=
  ∀ t : Fin (R+1), (∀ i : Fin R, report v (t.val+i.val)=report v i.val) ↔ h ∣ t.val

lemma period_iff (p : Exact a k) (le : k≤R) (small : h≤R) :
    periodTest h (sample R a) ↔ h=k := by
  have eq (t : Fin (R+1)) :
      (∀ i : Fin R, report (sample R a) (t.val+i.val) = report (sample R a) i.val) ↔
      k∣t.val := by
    rw [← p.least]
    constructor
    · intro f
      apply (p.rep.turn _).ext p.rep p.pos
      intro i hi
      have e := f ⟨i,by omega⟩
      rw [report_at (by dsimp; omega),report_at (by dsimp; omega)] at e
      exact e
    intro d i
    rw [report_at (by omega),report_at (by omega),d.add]
  unfold periodTest
  simp only [eq]
  exact ⟨fun m => Nat.dvd_antisymm ((m ⟨k,by omega⟩).mp dvd_rfl)
    ((m ⟨h,by omega⟩).mpr dvd_rfl),by rintro rfl; simp⟩

lemma window_card (le : R≤2^b) : Fintype.card (Window R) ≤ 2^(b+3) := by
  rw [Fintype.card_fin,pow_add]
  have := Nat.one_le_two_pow (n:=b)
  omega

lemma fin_card (le : R≤2^b) : Fintype.card (Fin R) ≤ 2^b := (Fintype.card_fin _).trans_le le
lemma plus_card (le : R≤2^b) : Fintype.card (Fin (R+1)) ≤ 2^(b+1) := by
  rw [Fintype.card_fin,pow_succ]
  have := Nat.one_le_two_pow (n:=b)
  omega

variable [Fintype G]

lemma equality (cap : Fintype.card G ≤ 2^E) (x y : Window R) :
    Depth Letter (4+E) (fun v : Window R → G => v x=v y) := by
  have test := Depth.every cap fun g => Stream.iff_depth (letter x g) (letter y g)
  apply test.iff_at
  intro v
  exact ⟨fun e g => by rw [e],fun m => (m (v y)).mpr rfl⟩

lemma check_period (h : ℕ) (cap : Fintype.card G ≤ 2^E) (le : R≤2^b) :
    Depth Letter (4+E+b+4+(b+1)) (periodTest (G:=G) (R:=R) h) := by
  apply Depth.every (plus_card le)
  intro t
  exact Stream.iff_depth (Depth.every (fin_card le) (fun j =>
    equality cap (clip R (t.val+j.val)) (clip R j.val)))
    ((Depth.constant _).weaken (by omega))

variable [Group G]

def standard (j : Fin h) (v : Window R → G) := Canon (turn (h-j.val) (report v)) h

lemma as_standard (j : Fin h) (le : h≤R) :
    standard j (sample R a) ↔ Canon (turn (h-j.val) a) h := by
  have same : record h (turn (h-j.val) (report (sample R a)))=
      record h (turn (h-j.val) a) := by
    funext x
    unfold record turn
    rw [report_at (by omega)]
  have other (e : MulAut G) (t : Fin h) :
      record h (e ∘ turn t.val (turn (h-j.val) (report (sample R a))))=
      record h (e ∘ turn t.val (turn (h-j.val) a)) := by
    funext x
    simp only [record,Function.comp_apply,turn]
    rw [report_at (by omega)]
  unfold standard Canon
  simp only [same,other]

def labelDepth (b E : ℕ) := 4+(b+E)+1+(b+E)+2+1+b+E*E

lemma test_label (cap : Fintype.card G ≤ 2^E) (le : h≤2^b) (j : Fin h) :
    Depth Letter (labelDepth b E) (standard (R:=R) (G:=G) j) := by
  have count : Fintype.card (Fin h × G) ≤ 2^(b+E) := by
    rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul (fin_card le) cap
  unfold standard Canon labelDepth
  apply Depth.every (aut_count cap)
  intro e
  apply Depth.every (fin_card le)
  intro t
  apply Depth.neg
  apply Stream.prior_depth (d:=0) count
  · intro x
    apply (letter (clip R (h-j.val+(t.val+x.1.val))) (e.symm x.2)).iff_at
    exact fun _ => e.apply_eq_iff_eq_symm_apply
  exact fun x => letter (clip R (h-j.val+x.1.val)) x.2

def passes (j : Fin h) (v : Window R → G) := periodTest h v ∧ standard j v

theorem position_test (cap : Fintype.card G ≤ 2^E) (le : R≤2^b) (small : h≤R) (j : Fin h) :
    Depth Letter (labelDepth b E+1+1) (passes (R:=R) (G:=G) j) := by
  apply Depth.both
  · exact (check_period _ cap le).weaken (by unfold labelDepth; omega)
  exact (test_label cap (small.trans le) j).later

theorem phase_unique {B : ℕ} (rig : Rigid B G) (rough : Phases.Rough B h)
    (p : Exact a h) (gen : Stream.Full a) (best : Canon a h) (le : h≤R)
    (j t : Fin h) (e : MulAut G)
    (yes : standard t (sample R (e ∘ turn j.val a))) : e=1 ∧ j=t := by
  rw [as_standard _ le,turn_map,turn_add] at yes
  obtain ⟨one,d⟩ := same_canon rig rough p gen best yes
  refine ⟨one,Fin.ext ?_⟩
  have m := (Nat.modEq_zero_iff_dvd.mpr d).add_right t.val
  rw [add_assoc,Nat.sub_add_cancel t.isLt.le,zero_add] at m
  rw [Nat.ModEq,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt t.isLt] at m
  exact m

end
end DFA.Deep
