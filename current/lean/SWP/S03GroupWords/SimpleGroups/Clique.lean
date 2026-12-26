import SWP.S03GroupWords.SimpleGroups.CliqueLift

/-! # The window is generated using only shifted three-cycles and the identity -/

namespace SWP.Clique
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Counting
open SWP.Support (Action)
open SWP.Interval (B Tuple Realizes Full Image)
open SWP.Affine (gp gp_add gp_one gp_mul)
variable {n m b a k l u v t d s r D j : Nat} {G : FinGroup n} {H : FinGroup m} {A : Action G d}
  {E : Fin n → Fin m → Fin n} {T : Fin 5 → Fin d} {S : Fin a → Fin n} {x y z : Fin n} {g h : Fin m}

abbrev window (H : FinGroup m) (A : Action G d) (T : Fin 5 → Fin d)
    (E : Fin n → Fin m → Fin n) (t : Nat) :=
  Interval.generators H (Image G E (Letter A T)) 1 (1+t)

theorem window_group (e : Tuple H G E) (real : Realizes G E (localGroup A T))
    (full : Full H (Image G E (localGroup A T))) (size : m ≤ 2^t) :
    CosetWords.SignedGenerates H (window H A T E t) := by
  obtain ⟨s,shift⟩ := e.restrict real full
  intro g
  apply Interval.least (Powers.span_subgroup H (window H A T E t)) _ g
    (Interval.generation shift full size 1 g)
  intro j lt h hit
  let i := Interval.move 1 j
  obtain ⟨z,⟨w,rfl⟩,hz⟩ := hit
  obtain ⟨D,hd⟩ := CosetWords.finite_selection
    (fun b v => ∀ x, E x v = B G i (pick A T b) x)
    (fun b => real i _ (pick_letter A T b).member)
  have mem (b) : Powers.Span H (window H A T E t) (D b) :=
    Interval.adjoin H lt _ ⟨pick A T b,pick_letter A T b,hd b⟩
  have eq : evalWord H D w = h := by
    apply e.inj
    intro x
    rw [CosetWords.map_eval H G _ (e.mul x) D (fun b => B G i (pick A T b) x)
      (fun b => hd b x),hz]
    exact (CosetWords.map_eval G G _ (conjugate_product G (Interval.power G x i)) (pick A T) _
      (fun _ => rfl) w).symm
  rw [← eq]
  exact Powers.word_in (Powers.span_subgroup H _) mem w

theorem window_hit {i : Int} {p : Nat} (lt : p < 1+t) (ei : i = Interval.move 1 p)
    (hit : Image G E (Letter A T) i g) : window H A T E t g = g := by
  apply ite_eq_left
  refine ⟨⟨p,lt⟩,?_⟩
  rw [Nat.zero_add]
  rw [ei] at hit
  exact hit

theorem window_entry (e : Tuple H G E) (A : Action G d) (T : Fin 5 → Fin d) (t : Nat) (h) :
    ∃ p : Fin (1+t), Image G E (Letter A T) (Interval.move 1 p.val) (window H A T E t h) := by
  unfold window Interval.generators
  by_cases mem : Interval.Union (Interval.series (Image G E (Letter A T)) 1) 0 (1+t) h
  · rw [ite_eq_left mem]
    obtain ⟨j,hj⟩ := mem
    rw [Nat.zero_add] at hj
    exact ⟨j,hj⟩
  · rw [ite_eq_right mem]
    exact ⟨⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _)⟩,
      G.one,.inl rfl,fun x => (e.one x).trans (conjugate_identity G _).symm⟩

theorem window_unit (e : Tuple H G E) (A : Action G d) (T : Fin 5 → Fin d) (t : Nat) (x) :
    projected (window H A T E t) (E x) G.one := by
  have image : Image G E (Letter A T) 1 H.one :=
    ⟨G.one,.inl rfl,fun i => (e.one i).trans (conjugate_identity G _).symm⟩
  have lt : 0 < 1+t := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _)
  exact ⟨H.one,by rw [window_hit lt rfl image,e.one]⟩

/-! ## A polynomial signed diameter on a generating window -/

def shiftedFrame (A : Action G d) (T : Fin 5 → Fin d) (y : Fin n) (i : Fin 5) :=
  A.act y (T i)

theorem Frame.shift (t : Frame T) (A : Action G d) (y : Fin n) : Frame (shiftedFrame A T y) :=
  fun i j h => t i j (A.inj y _ _ h)

theorem faces (real : Realizes G E (localGroup A T))
    (alt : Alternating A) (frame : Frame T) (H : FinGroup m)
    (p : Fin (1+t)) (x : Fin n) (c) : ∃ z,
      projected (window H A T E t) (E x) z ∧
      Face A (shiftedFrame A T (Interval.power G x (Interval.move 1 p.val))) c z := by
  obtain ⟨z,hz,act⟩ := makes alt frame c
  obtain ⟨h,val⟩ := real (Interval.move 1 p.val) _ hz.member
  have img : Image G E (Letter A T) (Interval.move 1 p.val) h := ⟨_,hz,val⟩
  refine ⟨E x h,⟨h,by rw [window_hit p.isLt rfl img]⟩,?_⟩
  rw [val]
  exact act_conjugate (x:=Interval.power G x _) act

theorem pieces (e : Tuple H G E) (real : Realizes G E (localGroup A T))
    (alt : Alternating A) (frame : Frame T) (t : Nat) (x : Fin n) (j) :
    Piece A (projected (window H A T E t) (E x)) (E x (window H A T E t j)) := by
  obtain ⟨p,z,hz,v⟩ := window_entry e A T t j
  rw [v x]
  rcases hz with rfl|⟨i,k,l,tri,act⟩
  · exact .inl (conjugate_identity G _)
  · let y := Interval.power G x (Interval.move 1 p.val)
    have f := frame.shift A y
    exact .inr ⟨_,f,clique f (window_unit e A T t x) (faces real alt frame H p x),
      ⟨i,k,l,tri⟩,act_conjugate (x:=y) act⟩

def reach (d : Nat) := d*cycleCost d

theorem window_width (e : Tuple H G E) (real : Realizes G E (localGroup A T))
    (full : Full H (Image G E (localGroup A T)))
    (alt : Alternating A) (frame : Frame T) (size : m ≤ 2^t) (g) :
    ∃ w : SignedWord m, w.length ≤ diameter d t (reach d) ∧
      evalWord H (window H A T E t) w = g := by
  have gen := window_group e real full size
  apply width gen _ size g
  intro h ne
  rcases casesOf (fun x => E x h ≠ G.one) with ⟨x,hx⟩|none
  · obtain ⟨i,mv⟩ := Pure.moves alt hx
    exact detect (tuple_hom e x) gen (pieces e real alt frame t x) mv
  exact (ne (e.inj _ _ (fun x => (Decidable.byContradiction (none x)).trans (e.one x).symm))).elim

/-! ## Consecutive ordered positions for an arbitrary shifted local letter -/

def translate (X : Fin l → Fin m) (w : SignedWord l) : SignedWord m :=
  w.map fun i => (X i.1,i.2)

theorem translate_eval (H : FinGroup m) (X : Fin l → Fin m) (w : SignedWord l) :
    evalWord H id (translate X w) = evalWord H X w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change H.mul (evalLetter H X a) (evalWord H id (translate X w)) = _
    rw [ih]
    rfl

theorem allowed (e : Tuple H G E) (A : Action G d) (T : Fin 5 → Fin d) (t : Nat)
    (w : SignedWord m) (i) (hi : i ∈ translate (window H A T E t) w) :
    Interval.Union (Interval.series (Image G E (localGroup A T)) 1) 0 (1+t) i.1 := by
  obtain ⟨j,_,rfl⟩ := Sweep.mem_map_cases hi
  obtain ⟨p,z,hz,val⟩ := window_entry e A T t j.1
  refine ⟨p,?_⟩
  rw [Nat.zero_add]
  exact ⟨z,hz.member,val⟩

theorem price (e : Tuple H G E) (real : Realizes G E (localGroup A T))
    (full : Full H (Image G E (localGroup A T)))
    (alt : Alternating A) (frame : Frame T) (size : m ≤ 2^t) :
    Interval.Width H (Interval.Union (Interval.series (Image G E (localGroup A T)) 1) 0 (1+t))
      (diameter d t (reach d)+1) := by
  intro g
  obtain ⟨w,len,val⟩ := window_width e real full alt frame size g
  refine ⟨translate (window H A T E t) w,?_,allowed e _ _ _ w,(translate_eval _ _ _).trans val⟩
  rw [translate,List.length_map]
  exact Nat.le_succ_of_le len

def interval (d : Nat) := 4*(diameter d (height d) (reach d)+1)*(1+height d)^2

theorem prescribe_in (alt : Alternating A) (frame : Frame T) (hz : Letter A T z) (i j : Int) :
    ∃ c : Fin (interval d) → Fin n, ∀ x, Interval.ordered G i _ c x = B G j z x := by
  obtain ⟨m,H,E,e,real,full⟩ := generated G (localGroup A T)
  have size := order e full alt (localized _ _)
  obtain ⟨c,_,val⟩ := Interval.orbit e (Powers.span_subgroup G (pick A T)) real full
    (Nat.succ_pos _) size (price e real full alt frame size) i j z hz.member
  exact ⟨c,val⟩

/-! ## One interval length works for the entire alternating alphabet -/

def initial (big : 5 ≤ d) (i : Fin 5) : Fin d := ⟨i.val,Nat.lt_of_lt_of_le i.isLt big⟩

theorem initial_frame (big : 5 ≤ d) : Frame (initial big) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val d) h)

theorem contains (big : 5 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) (i) :
    ∃ T, Frame T ∧ Letter A T (S i) := by
  rcases list.only i with h|⟨c,h⟩
  · exact ⟨_,initial_frame big,.inl h⟩
  let t : Cycles.Three 5 := ⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,
    by decide,by decide,by decide⟩
  obtain ⟨f,hf,u,v,w⟩ := triple_transitive big ((initial_frame big).map t) c.ok
  obtain ⟨g,act⟩ := alt.full f hf
  refine ⟨_,(initial_frame big).shift A g,.inr ⟨t.a,t.b,t.c,t.ok,?_⟩⟩
  intro j
  rw [shiftedFrame,shiftedFrame,shiftedFrame,act,act,act,u,v,w]
  exact h j

theorem prescribe (big : 5 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    Mixed.Prescribe G S (interval d) := by
  intro i j z
  obtain ⟨T,frame,hz⟩ := contains big alt list z
  exact prescribe_in alt frame hz i j

section
set_option exponentiation.threshold 500
open SWP.Integer (sum_le product_le)

/-! ## Explicit polynomial bounds on the interval and mixed-identity threshold -/

theorem exponent_bound {p q : Nat} (h : u ≤ d^p) : u^q ≤ d^(p*q) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h q

theorem interval_price (big : 10 ≤ d) : interval d ≤ d^328 := by
  have two : 2 ≤ d := Nat.le_trans (by decide) big
  have one : 1 ≤ d^0 := Nat.le_refl _
  have base : d ≤ d^1 := Nat.le_of_eq (Nat.pow_one _).symm
  have ten := Nat.le_trans big base
  have pair := Nat.le_trans two base
  have four := Nat.le_trans (by decide : 4 ≤ 10) ten
  have eight := Nat.le_trans (by decide : 8 ≤ 10) ten
  have twelve : 12 ≤ d^2 := Nat.le_trans (by decide : 12 ≤ 10^2) (Nat.pow_le_pow_left big _)
  have add := sum_le two base one
  have row : rows d ≤ d^12 := product_le add (exponent_bound (q:=5) add)
  have recs : records d ≤ d^60 := exponent_bound (q:=5) row
  have h : height d ≤ d^62 := product_le (product_le base base) recs
  have cycle : cycleCost d ≤ d^6 := product_le
    (sum_le two (product_le pair (Nat.le_refl (d^3))) eight) pair
  have r : reach d ≤ d^7 := product_le base cycle
  have w : witnessCost (height d) (reach d) ≤ d^135 :=
    product_le (sum_le two one (product_le ten (exponent_bound (q:=2) h)))
      (sum_le two (product_le pair r) one)
  have step : stepCost d (height d) (reach d) ≤ d^138 :=
    product_le (product_le twelve base) w
  have diam : diameter d (height d) (reach d) ≤ d^200 := product_le h step
  exact product_le (product_le four (sum_le two diam one))
    (exponent_bound (q:=2) (sum_le two one h))

theorem mixed_limit (big : 10 ≤ d) (len : u ≤ d^Alt.readerCost) :
    u*interval d < d^395 := by
  have h : u*interval d ≤ d^394 := product_le len (interval_price big)
  apply Nat.lt_of_le_of_lt h
  have pos : 0 < d := Nat.lt_of_lt_of_le (by decide) big
  rw [Nat.pow_succ d 394]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 2 ≤ 10) big))
  rw [Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos pos)

end

section
set_option exponentiation.threshold 500

/-! ## Complete alternating reader data with polynomial parameter -/

theorem returns (alt : Alternating A) (list : Cycles.Listing A S) (big : 4 ≤ b) :
    ∃ k, b ≤ k ∧ k ≤ 2*b ∧ ∀ i, gp G (S i) k = S i := by
  obtain ⟨q,r,e,lt⟩ := Affine.remainder (by decide : 0 < 3) b
  have le : 3*q ≤ b := Nat.le_trans (Nat.le_add_right _ r) (Nat.le_of_eq e.symm)
  refine ⟨3*(q+1)+1,?_,?_,?_⟩
  · rw [Nat.mul_succ,Nat.add_assoc,e]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_succ _)) _
  · rw [Nat.mul_succ,Nat.add_assoc,Nat.two_mul]
    exact Nat.add_le_add le big
  intro i
  have cube : gp G (S i) 3 = G.one := by
    rw [gp_add G _ 1 2,gp_add G _ 1 1,gp_one]
    exact list.third alt i
  rw [gp_add,gp_mul,cube,Mixed.gp_unit,G.one_mul,gp_one]

/-- Proposition 3.18 with a single ordering and a single common parameter. -/
theorem data (big : 10 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    Mixed.Data G S (d^395) := by
  have five := Nat.le_trans (by decide : 5 ≤ 10) big
  have two := Nat.le_trans (by decide : 2 ≤ 10) big
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 10) big
  have base : d ≤ d^1 := Nat.le_of_eq (Nat.pow_one _).symm
  have le := Nat.le_trans base (Nat.pow_le_pow_right pos (by decide : 1 ≤ 395))
  have cap : a ≤ d^395 := by
    have h : d*d*d+1 ≤ d^4 := Integer.sum_le two
      (Integer.product_le (Integer.product_le base base) base) (Nat.le_refl (d^0))
    exact Nat.le_trans (list.count alt) (Nat.le_trans h (Nat.pow_le_pow_right pos (by decide)))
  have size : n ≤ 2^(d^395) := by
    have nle : n ≤ d^d := injection A.act alt.faithful
    have h := Nat.le_trans nle (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) d)
    rw [← Nat.pow_mul,← Nat.pow_two] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right pos (by decide)))
  obtain ⟨w,len,reader⟩ := Alt.reader big alt list
  refine ⟨list.distinct,list.unit,list.inv alt,list.conjugation alt,Nat.le_trans two le,size,cap,
    ?_,list.comm alt five,⟨w,Nat.le_trans len (Nat.pow_le_pow_right pos (by decide)),reader⟩,
    ?_,returns alt list (Nat.le_trans (by decide) (Nat.le_trans big le))⟩
  · intro x
    obtain ⟨u,lu,val⟩ := Cycles.spell alt list x
    exact ⟨u,Nat.le_trans lu le,val⟩
  · intro b low
    exact Mixed.mixed (list.inv alt) (prescribe five alt list) reader
      (Nat.lt_of_lt_of_le (mixed_limit big len) low)

theorem alternating_data (big : 10 ≤ d) (alt : Alternating A) :
    ∃ a, ∃ S : Fin a → Fin n, Cycles.Listing A S ∧ Mixed.Data G S (d^395) := by
  obtain ⟨a,S,list⟩ := Cycles.list_exists alt
  exact ⟨a,S,list,data big alt list⟩

end

end SWP.Clique
