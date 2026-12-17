import DFA.PeriodicTapes

/-!
# A common, positive leaf schedule

An inverse is replaced by m-1 positive occurrences. An extra m copies
of offset zero guarantee a genuine mark even for the identity request.
Every block starts at a multiple of every period at this leaf.
-/
namespace DFA.Deep
noncomputable section
open Classical Inverting Physical Splitting Resilient

variable {r D E n l h b : ℕ} {G : Type} [Group G] [Fintype G]

def forwards (m : ℕ) (w : Signed (Positions r)) : List (Positions r) :=
  List.replicate m 0 ++ expand (fun i => List.replicate (m-1) i) w

lemma forward_len {m : ℕ} (pos : 0<m) (w : Signed (Positions r)) :
    (forwards m w).length ≤ (1+w.length)*m := by
  have k : Within (fun _ => 1) m (fun i : Positions r => List.replicate (m-1) i) :=
    ⟨fun _ => pos,fun _ => by rw [mass_one,List.length_replicate]; omega⟩
  have g := expand_cost k w
  rw [mass_one] at g
  rw [forwards,List.length_append,List.length_replicate,add_mul,one_mul]
  exact Nat.add_le_add_left g _

lemma forward_value (s : Section D G) (v : Positions r → G) (w : Signed (Positions r)) :
    NormalWords.val v (forwards D.factorial w) = eval v w := by
  have pos := Nat.factorial_pos D
  have correct : Correct v (fun i => List.replicate (D.factorial-1) i) := by
    intro i
    rw [NormalWords.val_replicate,← mul_eq_one_iff_eq_inv,← pow_succ,Nat.sub_add_cancel pos,s.pow]
  rw [forwards,NormalWords.val_append,NormalWords.val_replicate,s.pow,one_mul,expansion correct]
  rfl

def markAt (l : ℕ) (i : Positions r) : Tape := padTo l (rest i.val ++ [some ()])
def lay (l : ℕ) (u : List (Positions r)) : Tape := u.flatMap (markAt l)

lemma mark_length (big : 4*2^r<l) (i : Positions r) : (markAt l i).length=l := by
  refine pad_length ?_
  rw [List.length_append,rest_length,List.length_singleton]
  have hi : i.val<4*2^r+1 := i.isLt
  omega

omit [Fintype G] in
lemma mark_value (a : ℕ → G) (l : ℕ) (i : Positions r) : play a (markAt l i)=a i.val := by
  rw [markAt,play_pad,play_append,play_rest,one_mul,rest_length]
  simp [play,turn,slot]

lemma lay_live {m : ℕ} (pos : 0<m) (w : Signed (Positions r)) (l : ℕ) :
    Live (lay l (forwards m w)) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [forwards,List.replicate_succ,List.cons_append,lay,List.flatMap_cons]
    exact Live.left (Live.pad (Live.right (w:=[some ()]) List.mem_cons_self _) _) _

lemma lay_length (big : 4*2^r<l) (u : List (Positions r)) :
    (lay l u).length=u.length*l := by
  induction u with
  | nil => simp [lay]
  | cons i u ih =>
    rw [show lay l (i::u)=markAt l i++lay l u from rfl,List.length_append,
      mark_length big,ih,List.length_cons,Nat.succ_mul,add_comm]

omit [Fintype G] in
lemma lay_value {a : ℕ → G} (big : 4*2^r<l) (p : Repeats a h) (dv : h∣l)
    (u : List (Positions r)) :
    play a (lay l u)=NormalWords.val (sample (2^r) a) u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [show lay l (i::u)=markAt l i++lay l u from rfl,play_append,mark_value,mark_length big,
      show turn l a=a from p.mult dv,ih,NormalWords.val_cons]
    rfl

def leafBits (r E : ℕ) := signedBits r E+1+E+(8*r+(r+3))

theorem leaf {P : Finset Key} (c : Config D r E)
    (good : Leaf r (P.image Prod.fst)) : Solves D r P (2^leafBits r E) := by
  obtain ⟨u,pos,cap,dv⟩ := good
  let l := u*(4*2^r+1)
  have big : 4*2^r<l := Nat.le_mul_of_pos_left _ pos
  have small : l ≤ 2^(8*r+(r+3)) := by
    rw [pow_add]
    apply Nat.mul_le_mul cap
    rw [pow_add]
    have := Nat.one_le_two_pow (n:=r)
    omega
  intro W legal
  obtain ⟨w,len,read⟩ := signed_requests c W legal
  let p := forwards D.factorial w
  have fit : (lay l p).length ≤ 2^leafBits r E := by
    rw [lay_length big,leafBits,pow_add,pow_add 2 (signedBits r E+1)]
    refine Nat.mul_le_mul ((forward_len (Nat.factorial_pos D) w).trans (Nat.mul_le_mul ?_ c.cap)) small
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=signedBits r E)
    omega
  refine ⟨padTo _ (lay l p),pad_length fit,(lay_live (Nat.factorial_pos D) w l).pad _,?_⟩
  intro t mem a show' j
  have d : t.h∣l := dvd_mul_of_dvd_left (dv _ (Finset.mem_image.mpr ⟨_,mem,rfl⟩)) _
  rw [play_pad,lay_value big (show'.exact_period.rep.turn _) d,show p=forwards _ w from rfl,
    forward_value t.section_of,read t mem a show' j]

end
end DFA.Deep
