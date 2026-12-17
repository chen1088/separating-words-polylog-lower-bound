import DFA.UnaryRows

/-!
# Arbitrary requests from crossed single-phase schedules

We make one pass for each of at most r+1 commutators. The rest
of the request is retimed after each pass. The section order
is at most 2^r, so the log cost per join is still linear in r.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient Rows

variable {D r M n m : ℕ} {P : Finset Key} {W X Y : Task D r} {w : List Bool}

lemma Made.append (x : Made P X n) (y : Made P (retime n Y) m) :
    Made P (X*Y) (n+m) := by
  obtain ⟨u,lu,vu,px⟩ := x
  obtain ⟨v,lv,_,py⟩ := y
  refine ⟨u++v,by rw [List.length_append,lu,lv],vu.left _,?_⟩
  intro t mem a ok j
  rw [play_append,lu,turn_add,px t mem a ok j,
    ok.exact_period.rep.turn_same (show j.val+n ≡ (advance j n).val [MOD t.h] from
      (Nat.mod_modEq (j.val+n) t.h).symm),
    py t mem a ok (advance j n),retime_at]
  rfl

def upto (n : ℕ) (W : Task D r) : Task D r :=
  fun t j => if j.val<n then W t j else 1

def oneAt (n : ℕ) (W : Task D r) : Task D r :=
  fun t j => if j.val=n then W t j else 1

lemma oneAt_thin (n : ℕ) (X : Task D r) : Thin (oneAt n X) := by
  intro t i j
  by_cases a : i.val=n
  · by_cases b : j.val=n
    · exact (Fin.ext (a.trans b.symm) : i=j) ▸ Commute.refl _
    rw [show oneAt n X t j=1 from if_neg b]
    exact Commute.one_right _
  rw [show oneAt n X t i=1 from if_neg a]
  exact Commute.one_left _

lemma Legal.oneAt (x : Legal P X) (n : ℕ) : Legal P (Deep.oneAt n X) := by
  intro t ns
  funext j
  simp [Deep.oneAt,x t ns]

lemma first_pair (X Y : Task D r) :
    upto 1 (pairing X Y) = pairing (oneAt 0 X) (oneAt 0 Y) := by
  funext t j
  by_cases e : j.val=0 <;> simp [upto,pairing,oneAt,Nat.lt_one_iff,e,commutatorElement_def]

lemma next_pair (X Y : Task D r) (n : ℕ) :
    upto (n+1) (pairing X Y) =
      upto n (pairing X Y) * pairing (oneAt n X) (oneAt n Y) := by
  funext t j
  rcases lt_trichotomy j.val n with l|e|g
  · simp [upto,pairing,oneAt,l,l.ne,Nat.lt_succ_of_lt l,commutatorElement_def]
  · simp [upto,pairing,oneAt,e]
  simp [upto,pairing,oneAt,g.ne',Nat.not_lt_of_ge g.le,Nat.not_lt_of_ge g,commutatorElement_def]

lemma sweep (z : Zero D.factorial (2^r) w) (cl : Closed P)
    (prev : PartialControl D r P M) (x : Legal P X) (Y : Task D r) :
    Made P (pairing X Y) (duration M w*2^r) := by
  have aux (n : ℕ) : Made P (upto (n+1) (pairing X Y)) (duration M w*(n+1)) := by
    induction n with
    | zero =>
      rw [zero_add,mul_one,first_pair]
      exact crossed z cl prev (oneAt_thin _ _) (oneAt_thin _ _) (x.oneAt _)
    | succ n ih =>
      rw [next_pair X Y (n+1),Nat.mul_succ _ (n+1)]
      apply ih.append
      exact crossed z cl prev ((oneAt_thin _ _).retime _) ((oneAt_thin _ _).retime _)
        ((x.oneAt _).retime _)
  have eq : upto (2^r) (pairing X Y) = pairing X Y := by
    funext t j
    exact if_pos (j.isLt.trans_le t.small)
  have ok := aux (2^r-1)
  rwa [Nat.sub_add_cancel (Nat.one_le_two_pow),eq] at ok

lemma head_commutator {H : Type} [Group H] {x : H}
    (h : Sampling.Cost (commutatorSet H) (n+1) x) :
    ∃ u v y : H, ⁅u,v⁆*y=x ∧ Sampling.Cost (commutatorSet H) n y := by
  obtain ⟨w,rfl,len,ok⟩ := h
  cases w with
  | nil => exact ⟨1,1,1,by simp [commutatorElement_def],.one _ _⟩
  | cons z w =>
    have f : ∃ u v : H, ⁅u,v⁆=z := by
      rcases ok z List.mem_cons_self with ⟨u,v,e⟩|⟨u,v,e⟩
      · exact ⟨u,v,e⟩
      exact ⟨v,u,by rw [← commutatorElement_inv,e,inv_inv]⟩
    obtain ⟨u,v,rfl⟩ := f
    exact ⟨u,v,w.prod,rfl,w,rfl,by simpa using len,
      fun _ k => ok _ (List.mem_cons_of_mem _ k)⟩

def Width (P : Finset Key) (W : Task D r) (n : ℕ) :=
  ∀ t, t.selected P → ∀ j, Sampling.Cost (commutatorSet t.N) n (W t j)

lemma decompose (legal : Legal P W) (h : Width P W (n+1)) :
    ∃ X Y V : Task D r, Legal P X ∧ Legal P V ∧ Width P V n ∧ pairing X Y * V=W := by
  have each (t : Case D r) (j : Fin t.h) :
      ∃ x y v : t.N, (¬t.selected P → x=1 ∧ v=1) ∧
        (t.selected P → Sampling.Cost (commutatorSet t.N) n v) ∧ ⁅x,y⁆*v=W t j := by
    by_cases sel : t.selected P
    · obtain ⟨x,y,v,e,k⟩ := head_commutator (h _ sel j)
      exact ⟨x,y,v,fun t => (t sel).elim,fun _ => k,e⟩
    exact ⟨1,1,1,fun _ => ⟨rfl,rfl⟩,fun t => (sel t).elim,by simp [legal t sel,commutatorElement_def]⟩
  choose X Y V off lim eq using each
  exact ⟨X,Y,V,fun t no => funext fun j => (off t j no).1,
    fun t no => funext fun j => (off t j no).2,fun t sel j => lim t j sel,funext fun t => funext (eq t)⟩

lemma many_sweeps (z : Zero D.factorial (2^r) w) (cl : Closed P)
    (prev : PartialControl D r P M) (legal : Legal P W) (h : Width P W (n+1)) :
    Made P W (duration M w*2^r*(n+1)) := by
  induction n generalizing W with
  | zero =>
    obtain ⟨X,Y,V,x,v,lim,rfl⟩ := decompose legal h
    have e : V=1 := by
      funext t j
      by_cases sel : t.selected P
      · obtain ⟨u,eq,len,_⟩ := lim _ sel j
        rwa [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len),List.prod_nil,eq_comm] at eq
      rw [v _ sel]
      rfl
    rw [e,mul_one,zero_add,mul_one]
    exact sweep z cl prev x Y
  | succ n ih =>
    obtain ⟨X,Y,V,x,v,lim,rfl⟩ := decompose legal h
    rw [Nat.mul_succ _ (n+1),add_comm]
    apply (sweep z cl prev x Y).append
    exact ih (v.retime _) (fun t sel _ => lim t sel _)

attribute [local instance] Socle.finite_subgroups

theorem full_rows (cap : D.factorial≤2^r) (z : Zero D.factorial (2^r) w) (cl : Closed P)
    (prev : PartialControl D r P M) :
    Solves D r P (duration M w*2^r*(r+1)) := by
  intro W hw
  apply many_sweeps z cl prev hw
  intro t sel j
  exact CommWidth.commutator_diameter (perfect sel.2) ((t.section_of.sub t.N).size cap) _

end
end DFA.Deep
