import SWP.S05SimpleGroups.Compression
import SWP.S03GroupWords.Permutations.AlternatingTable
import SWP.S06FactorActions.Orbits.OrbitAction

/-! # Finite orbits and short signed transports -/

namespace SWP.Transport
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Support (Action Injective)
open SWP.Powers (Span span_subgroup)
open SWP.Probability.StopLaw (Atom)
open SWP.Probability (sumFin sumFin_delta sumFin_congr)
variable {m d r a j b : Nat} {G : FinGroup m} {A : Action G d} {S : Fin a → Fin m} {u v y : Fin d}
  {w : PositiveWord a}

def Orbit (A : Action G d) (S : Fin a → Fin m) (x y : Fin d) :=
  ∃ g, Span G S g ∧ A.act g x = y

instance orbitDec (A : Action G d) (S : Fin a → Fin m) (x y : Fin d) :
    Decidable (Orbit A S x y) :=
  Counting.existsDec (fun g => Span G S g ∧ A.act g x = y)

theorem Orbit.next (h : Orbit A S u v) (p : PositiveWord a) :
    Orbit A S (A.act (evalPositive G S p) u) v := by
  obtain ⟨g,hg,rfl⟩ := h
  have e : Span G S (evalPositive G S p) := ⟨_,evalPositive_asSigned G S p⟩
  exact ⟨_,(span_subgroup G S).2.1 _ _ hg ((span_subgroup G S).2.2 _ e),
    by rw [A.mul,A.undo]⟩

theorem Orbit.short (h : Orbit A S u v) :
    ∃ p : SignedWord a, p.length ≤ d ∧ A.act (evalWord G S p) u = v := by
  obtain ⟨_,⟨w,rfl⟩,rfl⟩ := h
  have cos : CosetWords.RightCosets G (fun g => A.act g u = u)
      (fun g => A.act (G.inv g) u) := Extract.preimage A u
  obtain ⟨p,eq,_,le⟩ := CosetWords.simple_path G S cos (CosetWords.inverse w)
  refine ⟨CosetWords.inverse p,?_,?_⟩
  · rw [CosetWords.inverse_length]
    exact Nat.le_trans le (Nat.sub_le _ _)
  · rw [CosetWords.eval_inverse,inv_inv] at eq
    rw [CosetWords.eval_inverse,eq]

/-! ## A maximal endpoint and translation to any point in its orbit -/

theorem scale (pos : 0 < d) {W X Y : Nat} (heavy : W ≤ d*X)
    (close : X*(2*d*(2*d)) ≤ Y*(2*d*(2*d))+2*W*d) : W ≤ 2*d*Y := by
  have a : (W+W)*(2*d) ≤ X*(2*d*(2*d)) := by
    rw [← Nat.two_mul,← Nat.mul_assoc X,Nat.mul_comm X,Nat.mul_assoc 2 d X]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ heavy)
  apply Nat.le_of_add_le_add_right (b :=W)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) pos)
  rw [Nat.add_mul (2*d*Y) W,
    Nat.mul_comm (2*d) Y,Nat.mul_assoc Y,← Nat.mul_assoc W 2,Nat.mul_comm W 2]
  exact Nat.le_trans a close

def atPoint (A : Action G d) (u y : Fin d) (g : Fin m) := A.act g u = y

instance pointDec (A : Action G d) (u y : Fin d) : DecidablePred (atPoint A u y) :=
  fun g => inferInstanceAs (Decidable (A.act g u = y))

theorem partition (A : Action G d) (u : Fin d) (μ : Fin m → Nat) :
    sumFin d (fun y => eventMass μ (atPoint A u y)) = sumFin m μ := by
  unfold eventMass atPoint
  rw [Probability.sumFin_swap]
  exact sumFin_congr fun g => sumFin_delta _ _

theorem compare (μ : Fin m → Nat) (tol : Tolerates G S μ 1 b) (hu : Orbit A S u y)
    (hv : Orbit A S u v) :
    eventMass μ (atPoint A u y)*b ≤ eventMass μ (atPoint A u v)*b+2*sumFin m μ*d := by
  obtain ⟨x,hx,rfl⟩ := hu
  have reach : Orbit A S (A.act x u) v := by
    obtain ⟨g,hg,rfl⟩ := hv
    exact ⟨_,(span_subgroup G S).2.1 _ _ hg ((span_subgroup G S).2.2 _ hx),
      by rw [A.mul,A.undo]⟩
  obtain ⟨p,len,eq⟩ := reach.short
  let z := evalWord G S p
  have move : eventMass (translate G z μ) (atPoint A u v) =
      eventMass μ (atPoint A u (A.act x u)) := by
    rw [eventMass_translate]
    apply sumFin_congr
    intro g
    by_cases e : A.act g u = A.act x u
    · have hit : translateEvent G z (atPoint A u v) g := by
        unfold translateEvent atPoint
        rw [A.mul,e]
        exact eq
      rw [ite_eq_left hit,ite_eq_left (show atPoint A u (A.act x u) g from e)]
    · have miss : ¬translateEvent G z (atPoint A u v) g := by
        intro hit
        unfold translateEvent atPoint at hit
        rw [A.mul] at hit
        exact e (A.inj z _ _ (hit.trans eq.symm))
      rw [ite_eq_right miss,ite_eq_right (show ¬atPoint A u (A.act x u) g from e)]
  have bound := translate_eval_le G S μ 1 b tol z p rfl
  rw [Nat.mul_one] at bound
  rw [← move]
  apply Nat.le_trans (Nat.mul_le_mul_right b (eventMass_le _ _ _))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans bound (Nat.mul_le_mul_left _ len)) _

/-! ## One common walk with a uniform endpoint bound -/

def need (A : Action G d) (S : Fin a → Fin m) (u v : Fin d) (x : Atom a) : Bool :=
  if Orbit A S u v then if A.act (evalPositive G S x.1) u = v then true else false
  else true

theorem endpoint (xs : List (Atom a)) (A : Action G d) (S : Fin a → Fin m)
    (total : sumFin m (ShortLaw.values xs G S) = wsum Prod.snd xs)
    (tol : Tolerates G S (ShortLaw.values xs G S) 1 (2*d*(2*d))) (u v : Fin d) :
    wsum Prod.snd xs ≤ 2*d * masked Prod.snd (need A S u v) xs := by
  have pd := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have one := Nat.mul_pos (by decide : 0 < 2) pd
  by_cases hv : Orbit A S u v
  · let μ := ShortLaw.values xs G S
    let wt := fun y => eventMass μ (atPoint A u y)
    obtain ⟨y,top⟩ := Extract.max_at wt u
    have high : sumFin m μ ≤ d*wt y := by
      rw [← partition A u μ]
      exact Probability.sumFin_const_le top
    rw [← total]
    have eq : masked Prod.snd (need A S u v) xs = wt v := by
      unfold wt μ
      rw [Compression.pullback]
      apply wsum_congr
      intro x _
      unfold maskWeight need
      rw [ite_eq_left hv]
      by_cases e : A.act (evalPositive G S x.1) u = v
      · rw [ite_eq_left e,ite_eq_left (show atPoint A u v (evalPositive G S x.1) from e)]
      · rw [ite_eq_right e,ite_eq_right (show ¬atPoint A u v (evalPositive G S x.1) from e)]
    rw [eq]
    by_cases hy : Orbit A S u y
    · exact scale pd high (Transport.compare μ tol hy hv)
    have empty : wt y = 0 := by
      unfold wt μ
      rw [Compression.pullback]
      have zero : wsum (fun _ => 0) xs = 0 := by rw [wsum_const,Nat.zero_mul]
      apply Eq.trans _ zero
      apply wsum_congr
      intro x _
      have miss : ¬atPoint A u y (evalPositive G S x.1) :=
        fun hit => hy ⟨_,⟨_,evalPositive_asSigned G S x.1⟩,hit⟩
      rw [ite_eq_right miss]
    rw [empty,Nat.mul_zero] at high
    exact Nat.le_trans high (Nat.zero_le _)
  have eq : masked Prod.snd (need A S u v) xs = wsum Prod.snd xs := by
    apply wsum_congr
    intro x _
    unfold maskWeight need
    rw [ite_eq_right hv]
  rw [eq]
  exact Nat.le_mul_of_pos_left _ one

section
variable {X Y : Type}

/-! ## Enumerating action tables without identifying functions by extensionality -/

def cart : List X → List Y → List (X × Y)
  | [],_ => []
  | x::xs,ys => ys.map (Prod.mk x) ++ cart xs ys

theorem size (xs : List X) (ys : List Y) : (cart xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [cart,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem pair {xs : List X} {ys : List Y} {x : X} {y : Y} (hx : x ∈ xs) (hy : y ∈ ys) :
    (x,y) ∈ cart xs ys := by
  induction hx with
  | head => exact Sampling.mem_append_left (Sweep.mem_map_of hy (Prod.mk _)) _
  | tail z _ ih => exact mem_append_right _ ih

theorem parts {xs : List X} {ys : List Y} {z : X × Y} (hz : z ∈ cart xs ys) :
    z.1 ∈ xs ∧ z.2 ∈ ys := by
  induction xs with
  | nil => exact (List.not_mem_nil hz).elim
  | cons x xs ih =>
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨y,hy,rfl⟩ := Sweep.mem_map_cases h
      exact ⟨List.Mem.head _,hy⟩
    exact ⟨List.Mem.tail _ (ih h).1,(ih h).2⟩

abbrev Query (a m d : Nat) := (Fin a → Fin m) × Fin d × Fin d

def tables (a m d : Nat) : List (Query a m d) :=
  cart (Catalog.vectors (Catalog.points m) a) (cart (Catalog.points d) (Catalog.points d))

def bits (a d : Nat) := d^2*a+(d+d)

theorem count (a d : Nat) (bound : m ≤ 2^(d^2)) :
    (tables a m d).length ≤ 2^bits a d := by
  rw [tables,size,size,catalog_vectors_length,catalog_points_length,catalog_points_length,
    bits,Nat.pow_add,Nat.pow_add 2 d,Nat.pow_mul]
  have small : d ≤ 2^d := Nat.le_of_lt Nat.lt_two_pow_self
  exact Nat.mul_le_mul (Nat.pow_le_pow_left bound _) (Nat.mul_le_mul small small)

theorem enumerate (S : Fin a → Fin m) (u v : Fin d) :
    ∃ T, (T,u,v) ∈ tables a m d ∧ ∀ i, T i = S i := by
  obtain ⟨T,mem,e⟩ := Catalog.vector (fun i => Catalog.point i) S
  exact ⟨T,pair mem (pair (Catalog.point u) (Catalog.point v)),e⟩

end

/-! ## A single transport list in the permutation group -/

theorem Orbit.change {T : Fin a → Fin m} (h : Orbit A S u v) (e : ∀ i, T i = S i) :
    Orbit A T u v := by
  obtain ⟨g,⟨p,rfl⟩,h⟩ := h
  exact ⟨_,⟨p,CosetWords.map_eval G G id (fun _ _ => rfl) T S e p⟩,h⟩

theorem value {T : Fin a → Fin m} (G : FinGroup m) (e : ∀ i, T i = S i) (p : PositiveWord a) :
    evalPositive G T p = evalPositive G S p := by
  rw [← evalPositive_asSigned,← evalPositive_asSigned]
  exact CosetWords.map_eval G G id (fun _ _ => rfl) T S e _

def trials (a d : Nat) := 2*d*(bits a d+1)

def horizon (a d : Nat) := 2*(a+1)*(d^2+1)*((2*d*(2*d))*(2*d*(2*d)))

def Supplies (A : Action G d) (L : List (PositiveWord a)) :=
  ∀ (S : Fin a → Fin m) u v, Orbit A S u v → ∃ p ∈ L, A.act (evalPositive G S p) u = v

theorem extra (le : j ≤ 2^b) : j < 2^(b+1) := by
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))

theorem common (a : Nat) (A : Action G d) (pd : 0 < d) (bound : m ≤ 2^(d^2)) :
    ∃ L : List (PositiveWord a), L.length = trials a d ∧
      (∀ p ∈ L, p.length < horizon a d) ∧ Supplies A L := by
  have pos := Nat.mul_pos (by decide : 0 < 2) pd
  obtain ⟨xs,mass,len,law⟩ := short_positive_word_law a (d^2) (by decide : 0 < 1)
    (Nat.mul_pos pos pos)
  let test := fun q : Query a m d => need A q.1 q.2.1 q.2.2
  let rs := (tables a m d).map test
  have big : 2 ≤ 2*d := Nat.le_mul_of_pos_right _ pd
  have few : rs.length < 2^(bits a d+1) := by
    unfold rs
    rw [List.length_map]
    exact extra (count a d bound)
  have enough : ∀ f ∈ rs, wsum Prod.snd xs ≤ 2*d*masked Prod.snd f xs := by
    intro f hf
    obtain ⟨q,_,rfl⟩ := Sweep.mem_map_cases hf
    obtain ⟨total,tol⟩ := law m G q.1 bound
    exact endpoint xs A q.1 total tol _ _
  obtain ⟨ys,sz,sub,cov,_⟩ := weighted_cover Prod.snd xs rs _ _ big mass enough few
  refine ⟨ys.map Prod.fst,(List.length_map _).trans sz,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Sweep.mem_map_cases hp
    have lt := (len x (sub x hx)).1
    rw [Nat.mul_one] at lt
    exact lt
  intro S u v h
  obtain ⟨T,mem,e⟩ := enumerate S u v
  obtain ⟨x,hx,good⟩ := cov _ (Sweep.mem_map_of mem test)
  refine ⟨x.1,Sweep.mem_map_of hx _,?_⟩
  change need A T u v x = true at good
  rw [need,ite_eq_left (h.change e)] at good
  rw [← value G e]
  by_cases hit : A.act (evalPositive G T x.1) u = v
  · exact hit
  rw [ite_eq_right hit] at good
  cases good

section

/-! ## Embedding arbitrary permutation tables by fixed points -/

abbrev Table (a r : Nat) := Fin a → Fin r → Fin r

variable {T : Table a r} {x y z : Fin r}

def Permutes (T : Table a r) := ∀ i, Injective (T i)

/-- Undirected connectivity includes both orientations of every labeled edge. -/
inductive Reach (T : Table a r) (x : Fin r) : Fin r → Prop where
  | start : Reach T x x
  | step {y : Fin r} (i : Fin a) : Reach T x y → Reach T x (T i y)
  | back {y : Fin r} (i : Fin a) : Reach T x (T i y) → Reach T x y

def run (T : Table a r) (x : Fin r) : PositiveWord a → Fin r
  | [] => x
  | i::p => run T (T i x) p

theorem reachable (T : Table a r) (x : Fin r) (p : PositiveWord a) : Reach T x (run T x p) := by
  suffices h : ∀ y, Reach T x y → Reach T x (run T y p) from h x .start
  induction p with
  | nil => exact fun _ h => h
  | cons i p ih => exact fun y h => ih _ (.step i h)

def pad (le : r ≤ d) (f : Fin r → Fin r) (z : Fin d) : Fin d :=
  if h : z.val < r then Fin.castLE le (f ⟨z.val,h⟩) else z

theorem pad_inj (le : r ≤ d) {f : Fin r → Fin r} (inj : Injective f) : Injective (pad le f) := by
  intro x y e
  unfold pad at e
  by_cases hx : x.val < r
  · rw [dite_eq_left hx] at e
    by_cases hy : y.val < r
    · rw [dite_eq_left hy] at e
      exact Fin.ext (congrArg (@Fin.val r) (inj ⟨x.val,hx⟩ ⟨y.val,hy⟩ (Fin.ext (congrArg (@Fin.val d) e))))
    rw [dite_eq_right hy] at e
    exact (hy (e ▸ (show (Fin.castLE le (f ⟨x.val,hx⟩)).val < r from (f _).isLt))).elim
  rw [dite_eq_right hx] at e
  by_cases hy : y.val < r
  · rw [dite_eq_left hy] at e
    exact (hx (e.symm ▸ (show (Fin.castLE le (f ⟨y.val,hy⟩)).val < r from (f _).isLt))).elim
  rw [dite_eq_right hy] at e
  exact e

def Full (A : Action G d) := ∀ f : Fin d → Fin d, Injective f → ∃ g, ∀ i, A.act g i = f i

theorem symmetric (d) : ∃ m, ∃ (G : FinGroup m) (A : Action G d), Full A ∧ m ≤ 2^(d^2) := by
  obtain ⟨m,G,A,inj,full⟩ := Gain.symmetric d
  have faith : Faithful A CosetWords.Whole :=
    fun g _ h => inj g G.one fun i => (h i).trans (A.one i).symm
  exact ⟨m,G,A,full,Nat.le_trans (Primitive.faith_order faith) (OrbitAction.factorial d)⟩

def Acts (A : Action G d) (S : Fin a → Fin m) (T : Table a r) (le : r ≤ d) :=
  ∀ i x, A.act (S i) (Fin.castLE le x) = Fin.castLE le (T i x)

theorem Full.realize (full : Full A) (le : r ≤ d) (ok : Permutes T) :
    ∃ S, Acts A S T le := by
  apply CosetWords.finite_selection
    (fun i g => ∀ x, A.act g (Fin.castLE le x) = Fin.castLE le (T i x))
  intro i
  obtain ⟨g,h⟩ := full _ (pad_inj le (ok i))
  refine ⟨g,fun x => ?_⟩
  rw [h,pad,dite_eq_left (show (Fin.castLE le x).val < r from x.isLt)]
  rfl

theorem Acts.orbit {le : r ≤ d} (h : Acts A S T le) (p : Reach T x y) :
    Orbit A S (Fin.castLE le x) (Fin.castLE le y) := by
  induction p with
  | start => exact ⟨_,(span_subgroup G S).1,A.one _⟩
  | step i _ ih =>
    obtain ⟨g,hg,eq⟩ := ih
    exact ⟨_,(span_subgroup G S).2.1 _ _ (Powers.in_span G S i) hg,by rw [A.mul,eq,h]⟩
  | back i _ ih =>
    obtain ⟨g,hg,eq⟩ := ih
    exact ⟨_,(span_subgroup G S).2.1 _ _
      ((span_subgroup G S).2.2 _ (Powers.in_span G S i)) hg,by rw [A.mul,eq,← h,A.undo]⟩

end

section
variable {T : Table a r} {x y : Fin r} {le : r ≤ d}

/-! ## Lemma 6.21, uniform transports in path order -/

def rev : PositiveWord a → PositiveWord a
  | [] => []
  | i::p => rev p ++ [i]

theorem cost (p : PositiveWord a) : (rev p).length = p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [rev,List.length_append,ih]; rfl

theorem assoc (p q z : PositiveWord a) : (p++q)++z = p++(q++z) := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (List.cons i) ih

theorem tail (p : PositiveWord a) : p ++ [] = p := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (List.cons i) ih

theorem flip (p q : PositiveWord a) : rev (p++q) = rev q ++ rev p := by
  induction p with
  | nil => exact (tail _).symm
  | cons i p ih => rw [List.cons_append,rev,ih,assoc,rev]

theorem walk (T : Table a r) (x : Fin r) (p q : PositiveWord a) :
    run T x (p++q) = run T (run T x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih => exact ih (T i x)

theorem Acts.path (h : Acts A S T le) (p : PositiveWord a) (x : Fin r) :
    A.act (evalPositive G S p) (Fin.castLE le x) = Fin.castLE le (run T x (rev p)) := by
  induction p with
  | nil => exact A.one _
  | cons i p ih =>
    rw [evalPositive,A.mul,ih,h,rev,walk]
    rfl

theorem reflect {le : r ≤ d} (h : Fin.castLE le x = Fin.castLE le y) : x = y :=
  Fin.ext (congrArg (@Fin.val d) h)

def Uniform (d : Nat) (L : List (PositiveWord a)) :=
  ∀ (r : Nat) (T : Table a r), r ≤ d → Permutes T →
    ∀ x y, Reach T x y → ∃ p ∈ L, run T x p = y

theorem transports (a : Nat) (pd : 0 < d) :
    ∃ L : List (PositiveWord a), L.length = trials a d ∧
      (∀ p ∈ L, p.length < horizon a d) ∧ Uniform d L := by
  obtain ⟨m,G,A,full,bound⟩ := symmetric d
  obtain ⟨L,len,short,good⟩ := common a A pd bound
  refine ⟨L.map rev,(List.length_map _).trans len,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Sweep.mem_map_cases hp
    rw [cost]
    exact short q hq
  intro r T le ok x y h
  obtain ⟨S,act⟩ := full.realize le ok
  obtain ⟨p,hp,e⟩ := good S _ _ (act.orbit h)
  rw [act.path] at e
  exact ⟨_,Sweep.mem_map_of hp _,reflect e⟩

end

end SWP.Transport
