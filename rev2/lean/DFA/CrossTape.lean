import DFA.PeriodicTapes
import DFA.ZeroWindow

/-!
# Crossing two masks

Pad a word by one equal blank slot after each occurrence. The first B
can then occupy the last blank slot preceding the final A, and the
final A can occupy the blank following this first B. The two prescribed
endpoint bits give an exact commutator at every start.
-/
namespace DFA.Deep
noncomputable section
open Classical Function

variable {G : Type} [Group G] {M k h m : ℕ} {A B : Tape} {w : List Bool}

def bit (M : ℕ) (A : Tape) (b : Bool) : Tape := if b then A else Physical.rest M
def spread (M g : ℕ) (A : Tape) (w : List Bool) :=
  w.flatMap (fun b => bit M A b ++ Physical.rest g)
def pulse (a : ℕ → G) (A : Tape) (d i : ℕ) := play (turn (d*i) a) A

lemma bit_length (len : A.length=M) (b : Bool) : (bit M A b).length=M := by
  cases b <;> simp [bit,len,Physical.rest_length]

lemma spread_length (len : A.length=M) (w : List Bool) (g : ℕ) :
    (spread M g A w).length=(M+g)*w.length := by
  induction w with
  | nil => simp [spread]
  | cons b w ih =>
    rw [show spread M g A (b::w)=(bit M A b++Physical.rest g)++spread M g A w from rfl,
      List.length_append,List.length_append,bit_length len,Physical.rest_length,ih,
      List.length_cons,Nat.mul_succ,add_comm]

lemma spread_value (a : ℕ → G) (len : A.length=M) (w : List Bool) (g i : ℕ) :
    play (turn ((M+g)*i) a) (spread M g A w)=Delta.mask (pulse a A (M+g)) i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [show spread M g A (b::w)=(bit M A b++Physical.rest g)++spread M g A w from rfl,
      play_append,play_append,play_rest,mul_one,List.length_append,bit_length len,
      Physical.rest_length,turn_add,← Nat.mul_succ,ih,Delta.mask]
    cases b <;> simp [bit,play_rest,pulse]

lemma spread_first (a : ℕ → G) (len : A.length=M) (w : List Bool) (g : ℕ) :
    play a (spread M g A w)=Delta.mask (pulse a A (M+g)) 0 w := by
  simpa only [Nat.mul_zero,turn_zero] using spread_value a len w g 0

lemma spread_live (live : Live A) (M g : ℕ) (w : List Bool) :
    Live (spread M g A (true::w)) := (live.left (Physical.rest g)).left _

def front (M : ℕ) (A : Tape) (w : List Bool) :=
  A ++ w.flatMap (fun b => Physical.rest M ++ bit M A b)
def cross (M : ℕ) (A B : Tape) (w : List Bool) :=
  front M A w ++ B ++ A ++ spread M M B (w++[true])
def lag (M : ℕ) (w : List Bool) := M+(M+M)*w.length
def delay (M : ℕ) (w : List Bool) := lag M w+M
def duration (M : ℕ) (w : List Bool) := delay M w+delay M w+M

theorem front_rest (w : List Bool) :
    front M A w ++ Physical.rest M = spread M M A (true::w) := by
  have e (v : List Bool) :
      v.flatMap (fun b => Physical.rest M ++ bit M A b) ++ Physical.rest M =
        Physical.rest M ++ spread M M A v := by
    induction v with
    | nil => simp [spread]
    | cons b v ih =>
      rw [List.flatMap_cons,List.append_assoc,ih]
      simp [spread]
  rw [front,List.append_assoc,e]
  exact (List.append_assoc _ _ _).symm

lemma front_length (len : A.length=M) (w : List Bool) :
    (front M A w).length=lag M w := by
  have e := congrArg List.length (front_rest (M:=M) (A:=A) w)
  rw [List.length_append,Physical.rest_length,spread_length len,List.length_cons,Nat.mul_succ] at e
  unfold lag
  omega

lemma cross_length (la : A.length=M) (lb : B.length=M) (w : List Bool) :
    (cross M A B w).length=duration M w := by
  rw [cross,List.length_append,List.length_append,List.length_append,front_length la,la,lb,
    spread_length lb,List.length_append]
  simp only [duration,delay,lag,List.length_singleton,Nat.mul_succ]
  ring

lemma cross_live (v : Live A) (B : Tape) (M : ℕ) (w : List Bool) : Live (cross M A B w) :=
  (((v.left _).left _).left _).left _

lemma front_cancel (a : ℕ → G) (len : A.length=M)
    (e : play a (spread M M A (true::(w++[true])))=1) :
    play a (front M A w)=(play (turn (delay M w) a) A)⁻¹ := by
  have eq : spread M M A (true::(w++[true])) =
      (front M A w++Physical.rest M)++(A++Physical.rest M) := by
    rw [front_rest,← List.cons_append,spread,List.flatMap_append]
    simp [spread,bit]
  rw [eq,play_append,play_append,play_append,play_rest,play_rest,mul_one,mul_one,
    List.length_append,front_length len,Physical.rest_length] at e
  exact eq_inv_of_mul_eq_one_left e

lemma back_cancel (a : ℕ → G) (len : B.length=M)
    (e : play a (spread M M B (true::(w++[true])))=1) :
    play (turn (M+M) a) (spread M M B (w++[true]))=(play a B)⁻¹ := by
  change play a ((B++Physical.rest M)++spread M M B (w++[true]))=1 at e
  rw [play_append,play_append,play_rest,mul_one,List.length_append,len,Physical.rest_length] at e
  exact eq_inv_of_mul_eq_one_right e

theorem cross_value (a : ℕ → G) (la : A.length=M) (lb : B.length=M)
    (x : play a (spread M M A (true::(w++[true])))=1)
    (y : play (turn (lag M w) a) (spread M M B (true::(w++[true])))=1) :
    play a (cross M A B w)=⁅(play (turn (delay M w) a) A)⁻¹,play (turn (lag M w) a) B⁆ := by
  have e := back_cancel _ lb y
  rw [turn_add,← add_assoc] at e
  rw [cross,play_append,play_append,play_append,front_cancel _ la x,
    List.length_append,List.length_append,List.length_append,front_length la,la,lb,e,
    commutatorElement_def,inv_inv]
  rfl

def Zero (m k : ℕ) (w : List Bool) :=
  ∀ (U : Type) [CommGroup U] (v : ℕ → U),
    (∀ x : U, x^m=1) → Delta.run (Delta.prescription k k) v=1 →
    Delta.mask v 0 (true::(w++[true]))=1

theorem Zero.periodic (z : Zero m k w) (a : ℕ → G) (p : Repeats a h)
    (pos : 0<h) (le : h≤k*k) (ex : ∀ x : G, x^m=1) (len : A.length=M)
    (comm : ∀ i j, Commute (play (turn i a) A) (play (turn j a) A)) :
    play a (spread M M A (true::(w++[true])))=1 := by
  let u := pulse a A (M+M)
  let H := Subgroup.closure (Set.range u)
  have hc : ∀ x∈Set.range u, ∀ y∈Set.range u, x*y=y*x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (comm _ _).eq
  letI : CommGroup H := Subgroup.closureCommGroupOfComm hc
  let v : ℕ → H := fun i => ⟨u i,Subgroup.subset_closure ⟨i,rfl⟩⟩
  have per (i) : v (i+h)=v i := by
    apply Subtype.ext
    change play (turn ((M+M)*(i+h)) a) A=play (turn ((M+M)*i) a) A
    rw [Nat.mul_add,← turn_add,show turn ((M+M)*h) (turn ((M+M)*i) a)=_ from
      (p.turn _).mult (dvd_mul_left h (M+M))]
  have power (x : H) : x^m=1 := Subtype.ext (by rw [Subgroup.coe_pow,ex]; rfl)
  have r := z H v power (Delta.periodic_run pos le per)
  rw [spread_first a len]
  exact (Delta.mask_map H.subtype v 0 _).symm.trans ((congrArg H.subtype r).trans (map_one _))

end
end DFA.Deep
