import SWP.S03GroupWords.Classical.CosetReader

/-! # Matrix subspaces and pointwise matrix equalities -/

namespace SWP.MatrixReader
open SWP.Pairing
open SWP.Rank (Rows tr mv mm Independent)
open SWP.Restriction (Subspace Commute IsScalar HasEigen Irreducible)
open SWP.CosetWords (Whole)
variable {a b d e f h i j k l m n p q r s t u v : Nat} {R : Type} [Field R] {A B C D : Mat R r}
  {U : Mat R r → Prop} {X : Fin a → Mat R r} {x y z : Vec R r}

def Same (A B : Mat R r) := ∀ i j, A i j = B i j

def zero (R : Type) [Field R] (r : Nat) : Mat R r := fun _ _ => 0

def blend (s : R) (A B : Mat R r) : Mat R r := fun i => combine s (A i) (B i)

structure MatSpace (U : Mat R r → Prop) : Prop where
  nil : U (zero R r)
  same : ∀ {A B}, Same A B → U A → U B
  add : ∀ {A B}, ∀ s, U A → U B → U (blend s A B)

structure Left (X : Fin a → Mat R r) (U : Mat R r → Prop) : Prop extends MatSpace U where
  mul : ∀ {A}, ∀ i, U A → U (mm (X i) A)

theorem same_mul (p : Same A B) (q : Same C D) : Same (mm A C) (mm B D) :=
  fun i j => dot_congr (p i) (fun k => q k j)

theorem same_mv (p : Same A B) (u) (i) : mv A u i = mv B u i :=
  dot_congr (p i) (fun _ => rfl)

theorem mv_zero (u : Vec R r) (i) : mv (zero R r) u i = 0 := Rank.dot_zero _

theorem mv_blend (s : R) (A B : Mat R r) (u) (i) :
    mv (blend s A B) u i = s * mv A u i + mv B u i := Rank.dot_combine _ _ _ _

theorem mm_blend (s : R) (A B C : Mat R r) :
    Same (mm C (blend s A B)) (blend s (mm C A) (mm C B)) :=
  fun i j => Rank.mv_linear C s (tr A j) (tr B j) i

theorem mm_left (A : Mat R r) : Same (mm (eye R r) A) A :=
  fun i j => unit_dot (tr A j) i

theorem mm_right (A : Mat R r) : Same (mm A (eye R r)) A :=
  fun _i j => (dot_congr (fun _ => rfl) (fun k => eye_at k j)).trans (dot_unit _ _)

theorem mm_assoc (A B C : Mat R r) : Same (mm (mm A B) C) (mm A (mm B C)) :=
  fun i j => Rank.mv_mm A B (tr C j) i

def killed (U : Mat R r → Prop) (l : List (Fin r)) (A : Mat R r) :=
  U A ∧ ∀ j ∈ l, ∀ i, mv A (unit j) i = 0

theorem Left.killed (p : Left X U) (l : List (Fin r)) : Left X (killed U l) := by
  refine ⟨⟨⟨p.nil,fun _ _ => mv_zero _⟩,?_,?_⟩,?_⟩
  · intro A B e h
    exact ⟨p.same e h.1,fun j hj i => (same_mv e _ i).symm.trans (h.2 j hj i)⟩
  · intro A B s f g
    refine ⟨p.add s f.1 g.1,?_⟩
    intro j hj i
    rw [mv_blend,f.2 j hj i,g.2 j hj i,mul_zero,add_zero]
  intro A t h
  refine ⟨p.mul t h.1,?_⟩
  intro j hj i
  rw [Rank.mv_mm,Rank.mv_congr _ (h.2 j hj),Rank.mv_zeros]

def Image (U : Mat R r → Prop) (x y : Vec R r) := ∃ A, U A ∧ ∀ i, mv A x i = y i

theorem Left.image (p : Left X U) (x) : Restriction.Module X Whole (Image U x) := by
  refine ⟨⟨⟨_,p.nil,mv_zero _⟩,?_,?_⟩,?_⟩
  · rintro _ _ e ⟨A,h,g⟩
    exact ⟨A,h,fun i => (g i).trans (e i)⟩
  · rintro _ _ s ⟨A,h,e⟩ ⟨B,g,f⟩
    exact ⟨_,p.add s h g,fun i => by rw [mv_blend,e,f,combine]⟩
  rintro t _ _ ⟨A,h,e⟩
  exact ⟨_,p.mul t h,fun i => (Rank.mv_mm _ _ _ _).trans (Rank.mv_congr _ e _)⟩

/-! ## Intertwiners arising from the kernel of an evaluation -/

def Relation (U : Mat R r → Prop) (x y : Vec R r) :=
  ∀ A, U A → (∀ i, mv A x i = 0) → ∀ i, mv A y i = 0

def Graph (U : Mat R r → Prop) (x y : Vec R r) (B : Mat R r) (v : Vec R r) :=
  ∃ A, U A ∧ (∀ i, mv A x i = v i) ∧ ∀ i, mv A y i = mv B v i

theorem MatSpace.graph (p : MatSpace U) (x y B) : Subspace (Graph U x y B) := by
  refine ⟨⟨_,p.nil,mv_zero _,fun i => (mv_zero _ i).trans (Rank.mv_zeros B i).symm⟩,?_,?_⟩
  · rintro u v e ⟨A,h,f,g⟩
    exact ⟨_,h,fun i => (f i).trans (e i),fun i => (g i).trans (Rank.mv_congr _ e i)⟩
  rintro u v s ⟨A,h,f,g⟩ ⟨D,l,a,b⟩
  refine ⟨_,p.add s h l,?_,?_⟩
  · intro i
    rw [mv_blend,f,a,combine]
  intro i
  rw [mv_blend,g,b,Rank.mv_linear]

theorem Relation.unique (rel : Relation U x y) (p : MatSpace U) (ha : U A) (hb : U B)
    (e : ∀ i, mv A x i = mv B x i) (i) : mv A y i = mv B y i := by
  have step (z : Vec R r) (j) : mv (blend (-1) B A) z j = mv A z j + -(mv B z j) := by
    rw [mv_blend,neg_mul,one_mul,add_comm]
  have k := rel _ (p.add (-1) hb ha) (fun j => (step x j).trans (Rank.sub_zero.mpr (e j))) i
  exact Rank.sub_zero.mp ((step y i).symm.trans k)

theorem Relation.force (rel : Relation U x y) (p : MatSpace U)
    (all : ∀ v, Graph U x y B v) (ha : U A) (i) :
    mv A y i = mv B (mv A x) i := by
  obtain ⟨D,h,e,f⟩ := all (mv A x)
  exact (rel.unique p ha h (fun i => (e i).symm) i).trans (f i)

theorem Relation.comm (rel : Relation U x y) (p : Left X U)
    (all : ∀ v, Graph U x y B v) (j) : Restriction.Commute B (X j) := by
  intro v i
  obtain ⟨D,h,e,f⟩ := all v
  have a := rel.force p.toMatSpace all (p.mul j h) i
  have l := fun t => (Rank.mv_mm (X j) D x t).trans (Rank.mv_congr _ e t)
  exact (Rank.mv_congr _ l i).symm.trans (a.symm.trans
    ((Rank.mv_mm _ _ _ i).trans (Rank.mv_congr _ f i)))

theorem MatSpace.interpolate (p : MatSpace U) (x y : Vec R r)
    (onto : ∀ j, ¬¬Image U x (unit j)) (k : ∀ B, (∀ v, Graph U x y B v) → False) :
    False := by
  apply Restriction.finite_cases
    (X:=fun j : Fin r => {A : Mat R r // U A ∧ ∀ i, mv A x i = unit j i})
  · intro j no
    exact onto j (fun ⟨A,h,e⟩ => no ⟨A,h,e⟩)
  intro a
  let B : Mat R r := fun i j => mv (a j).val y i
  have sub := p.graph x y B
  have col (i) : Graph U x y B (unit i) :=
    ⟨_,(a i).property.1,(a i).property.2,fun j => (Rank.mv_unit B i j).symm⟩
  apply k B
  intro v
  exact sub.same (Rank.mv_eye v) (sub.weighted (F:=eye R r)
    (fun i => sub.same (fun j => (eye_at j i).symm) (col i)) v)

/-! ## Density on independent columns without choosing an infinite basis -/

structure Absolute (X : Fin a → Mat R r) : Prop where
  irr : Irreducible X Whole
  scalar : ∀ B, (∀ i, Restriction.Commute B (X i)) → IsScalar B

theorem schur [DecidableEq R] (irr : Irreducible X Whole)
    (ev : ∀ B, (∀ i, Restriction.Commute B (X i)) → HasEigen B) : Absolute X :=
  ⟨irr,fun B p => Restriction.schur irr (ev B p) (fun i _ => p i)⟩

theorem killed_cons {l : List (Fin r)} {j : Fin r} (a : killed U l A)
    (h : ∀ i, mv A (unit j) i = 0) : killed U (j::l) A := by
  refine ⟨a.1,?_⟩
  intro t mem
  cases mem with
  | head => exact h
  | tail _ m => exact a.2 _ m

theorem dense [DecidableEq R] (irr : Irreducible X Whole) (p : Left X U)
    (h : ¬∀ A, U A → ∀ i, mv A x i = 0) (v) : ¬¬Image U x v := by
  intro no
  apply h
  intro A ha i
  apply Decidable.byContradiction
  intro ne
  exact irr _ (p.image x) ⟨mv A x,⟨A,ha,fun _ => rfl⟩,fun z => ne (z i)⟩ v no

/-- After killing any list of standard basis vectors, there is
still a nonzero image of every vector outside their coordinate span. -/
theorem survives [DecidableEq R] (abs : Absolute X) (p : Left X U) (one : U (eye R r))
    (l : List (Fin r)) (j : Fin r) (out : j ∉ l) (nz : x j ≠ 0) :
    ¬∀ A, killed U l A → ∀ i, mv A x i = 0 := by
  induction l generalizing x j with
  | nil =>
    intro no
    exact nz ((Rank.mv_eye x j).symm.trans (no _ ⟨one,fun _ h => (nomatch h)⟩ j))
  | cons i l ih =>
    have ne : j ≠ i := by
      intro e
      subst i
      exact out (.head _)
    have old : j ∉ l := fun e => out (.tail _ e)
    intro no
    have rel : Relation (killed U l) (unit i) x :=
      fun _ a h => no _ (killed_cons a h)
    apply Restriction.split (i ∈ l)
    intro branch
    cases branch with
    | isTrue mem => exact ih j old nz (fun A ha => rel A ha (ha.2 _ mem))
    | isFalse mem =>
      have live := ih (x:=unit i) i mem (fun e => zero_ne_one (e.symm.trans (unit_eq _)))
      have q := p.killed l
      apply q.toMatSpace.interpolate (unit i) x (fun t => dense abs.irr q live _)
      intro B all
      obtain ⟨s,g⟩ := abs.scalar B (rel.comm q all)
      have hz : combine (-s) (unit i) x j ≠ 0 := by
        rw [combine,unit_ne ne,mul_zero,zero_add]
        exact nz
      apply ih j old hz
      intro A h t
      rw [Rank.mv_linear,neg_mul,rel.force q.toMatSpace all h,g _ t,neg_add_cancel]

/-! ## Isolating a single column and obtaining the matrix units -/

def matrixUnit (R : Type) [Field R] (i j : Fin r) : Mat R r :=
  fun k l => if l = j then unit i k else 0

theorem exclude (j : Fin r) (xs : List (Fin r)) :
    ∃ l : List (Fin r), j ∉ l ∧ ∀ i ∈ xs, i ≠ j → i ∈ l := by
  induction xs with
  | nil => exact ⟨[],fun h => (nomatch h),fun _ h => (nomatch h)⟩
  | cons i xs ih =>
    obtain ⟨l,p,q⟩ := ih
    by_cases e : i = j
    · subst i
      refine ⟨l,p,?_⟩
      intro t h ne
      cases h with
      | head => exact (ne rfl).elim
      | tail _ a => exact q _ a ne
    refine ⟨i::l,?_,?_⟩
    · intro h
      cases h with
      | head => exact e rfl
      | tail _ a => exact p a
    intro t h n
    cases h with
    | head => exact .head _
    | tail _ a => exact .tail _ (q _ a n)

theorem units [DecidableEq R] (abs : Absolute X) (p : Left X U)
    (one : U (eye R r)) (i j : Fin r) : ¬¬U (matrixUnit R i j) := by
  obtain ⟨l,no,all⟩ := exclude j (Catalog.points r)
  have live := survives abs p one l j no (x:=unit j)
    (fun e => zero_ne_one (e.symm.trans (unit_eq _)))
  intro ne
  apply dense abs.irr (p.killed l) live (unit i)
  rintro ⟨A,h,e⟩
  apply ne
  apply p.same _ h.1
  intro k t
  rw [← Rank.mv_unit A t k,matrixUnit]
  by_cases q : t = j
  · subst t
    rw [ite_eq_left rfl,e]
  rw [ite_eq_right q]
  exact h.2 _ (all t (Catalog.point t) q) k

theorem unit_eval (i : Fin r) (x : Vec R r) (j l : Fin r) :
    mv (matrixUnit R i j) x l = unit i l * x j := by
  unfold mv dot
  rw [total_one j]
  · rw [matrixUnit,ite_eq_left rfl]
  intro t ne
  rw [matrixUnit,ite_eq_right ne,zero_mul]

section
open SimultaneousLinear (pack unpack)

/-! ## Coordinates for all matrix entries -/

theorem decode (z : Fin (b*a)) : ∃ i : Fin a, ∃ j : Fin b, pack i j = z := by
  induction a with
  | zero => exact Fin.elim0 (Fin.cast (Nat.mul_zero b) z)
  | succ a ih =>
    by_cases h : z.val < b*a
    · obtain ⟨i,j,e⟩ := ih ⟨z.val,h⟩
      have a := congrArg Fin.val e
      exact ⟨i.castSucc,j,Fin.ext a⟩
    obtain ⟨d,e⟩ := SWP.gap (Nat.le_of_not_gt h)
    have t := z.isLt
    rw [← e,Nat.mul_succ] at t
    exact ⟨⟨a,Nat.lt_succ_self _⟩,⟨d,Nat.lt_of_add_lt_add_left t⟩,Fin.ext e⟩

set_option genInjectivity false in
structure Index (r : Nat) where
  row : Fin (r*r) → Fin r
  col : Fin (r*r) → Fin r
  recover : ∀ z, pack (row z) (col z) = z

theorem numbered (r : Nat) : Nonempty (Index r) := by
  obtain ⟨f,p⟩ := CosetWords.finite_selection (fun z : Fin (r*r) =>
    fun i : Fin r × Fin r => pack i.1 i.2 = z) (by
      intro z
      obtain ⟨i,j,e⟩ := decode z
      exact ⟨(i,j),e⟩)
  exact ⟨⟨fun z => (f z).1,fun z => (f z).2,p⟩⟩

variable (L : Index r) {W : Fin d → Mat R r}

def Index.vec (M : Mat R r) : Vec R (r*r) := fun z => M (L.row z) (L.col z)
def array (z : Vec R (r*r)) : Mat R r := fun i j => z (pack i j)
def Index.frame (W : Fin d → Mat R r) : Rows R (r*r) d := tr (fun i => L.vec (W i))

omit [Field R] in
theorem Index.at (A : Mat R r) (i j) : L.vec A (pack i j) = A i j := by
  unfold Index.vec
  have e := unpack (L.recover (pack i j))
  rw [e.1,e.2]

theorem Index.test (t z : Fin (r*r)) : L.vec (matrixUnit R (L.row t) (L.col t)) z =
    unit t z := by
  by_cases e : z = t
  · subst z
    rw [Index.vec,matrixUnit,ite_eq_left rfl,unit_eq,unit_eq]
  rw [unit_ne e,Index.vec,matrixUnit]
  by_cases h : L.col z = L.col t
  · rw [ite_eq_left h,unit_ne]
    exact fun p => e ((L.recover z).symm.trans (by rw [p,h,L.recover]))
  rw [ite_eq_right h]

def Spanned (W : Fin d → Mat R r) (A : Mat R r) :=
  ∀ U, MatSpace U → (∀ i, U (W i)) → U A

theorem span_space (W : Fin d → Mat R r) : MatSpace (Spanned W) :=
  ⟨fun _ p _ => p.nil,fun h e _ p q => p.same h (e _ p q),
    fun s a b _ p q => p.add s (a _ p q) (b _ p q)⟩

theorem inverse (p : MatSpace U) :
    Subspace (fun z => U (array z)) :=
  ⟨p.nil,fun e h => p.same (fun i j => e (pack i j)) h,fun s a b => p.add s a b⟩

theorem Index.span (a : Rank.Range (L.frame W) (L.vec A)) : Spanned W A := by
  intro U p q
  have b (i) : U (array (tr (L.frame W) i)) := p.same (fun j k => (L.at _ j k).symm) (q i)
  have z := (inverse p).in_range (F:=L.frame W) b a
  exact p.same (L.at A) z

end

section
variable {W : Fin d → Mat R r}

/-! ## A stable list containing the identity has full dimension -/

theorem MatSpace.pre (p : MatSpace U) (A : Mat R r) :
    MatSpace (fun M => U (mm A M)) := by
  refine ⟨?_,?_,?_⟩
  · exact p.same (fun i _ => (Rank.mv_zeros A i).symm) p.nil
  · exact fun h e => p.same (same_mul (fun _ _ => rfl) h) e
  exact fun s a b => p.same (fun i j => (mm_blend s _ _ _ i j).symm) (p.add s a b)

theorem span_left (stable : ∀ i j, Spanned W (mm (X i) (W j))) :
    Left X (Spanned W) :=
  ⟨span_space W,fun {_} i h => h _ ((span_space W).pre _) (stable i)⟩

theorem orthogonal (L : Index r) (v : Vec R (r*r)) :
    MatSpace (fun A => dot (L.vec A) v = 0) := by
  refine ⟨Rank.dot_zero _,?_,?_⟩
  · intro A B e p
    exact (dot_congr (fun i => (e (L.row i) (L.col i)).symm) (fun _ => rfl)).trans p
  intro A B s p q
  exact (Rank.dot_combine s (L.vec A) (L.vec B) v).trans (by rw [p,q,mul_zero,add_zero])

theorem full_dimension [DecidableEq R] (abs : Absolute X)
    (one : Spanned W (eye R r)) (stable : ∀ i j, Spanned W (mm (X i) (W j))) :
    r*r ≤ d := by
  obtain ⟨L⟩ := numbered r
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨v,k,j,ne⟩ := Rank.null_vector (tr (L.frame W)) lt
  apply units abs (span_left stable) one (L.row j) (L.col j)
  intro z
  have p := z _ (orthogonal L v) k
  have e := dot_congr (L.test j) (fun _ => rfl) (y:=v)
  exact ne ((unit_dot v j).symm.trans (e.symm.trans p))

variable {E : Type} [Field E] {ι : R → E}

def cast (ι : R → E) (A : Mat R r) : Mat E r := fun i j => ι (A i j)

theorem cast_space (f : SimultaneousLinear.Embedding ι) {V : Mat E r → Prop}
    (p : MatSpace V) : MatSpace (fun A => V (cast ι A)) := by
  refine ⟨?_,?_,?_⟩
  · exact p.same (fun _ _ => f.zero.symm) p.nil
  · exact fun h a => p.same (fun i j => congrArg ι (h i j)) a
  intro A B s h g
  apply p.same _ (p.add (ι s) h g)
  intro i j
  change ι s * ι (A i j) + ι (B i j) = ι (s * A i j + B i j)
  rw [f.add,f.mul]

theorem cast_span (f : SimultaneousLinear.Embedding ι) (h : Spanned W A) :
    Spanned (fun i => cast ι (W i)) (cast ι A) :=
  fun _ p e => h _ (cast_space f p) e

theorem cast_eye (f : SimultaneousLinear.Embedding ι) (r) : Same (cast ι (eye R r)) (eye E r) := by
  intro i j
  unfold cast eye
  by_cases e : j = i
  · subst j
    rw [unit_eq,unit_eq,f.one]
  rw [unit_ne e,unit_ne e,f.zero]

theorem spanning [DecidableEq E] (f : SimultaneousLinear.Embedding ι)
    (abs : Absolute (fun i => cast ι (X i)))
    (one : Spanned W (eye R r)) (stable : ∀ i j, Spanned W (mm (X i) (W j))) :
    r*r ≤ d := by
  let Y := fun j => cast ι (W j)
  have p := span_space Y
  apply full_dimension abs (W:=Y) (p.same (cast_eye f r) (cast_span f one))
  intro i j
  exact p.same (f.product (fun _ _ => rfl) (fun _ _ => rfl)) (cast_span f (stable i j))

end

section
variable {E : Type} [Field E] {ι : R → E} {L : Index r} {F : Rows R b d} {W : Fin d → List (Fin a)}

/-! ## Extending a linearly independent list by a single short product -/

def word (X : Fin a → Mat R r) : List (Fin a) → Mat R r
  | [] => eye R r
  | i::l => mm (X i) (word X l)

def Frame (L : Index r) (X : Fin a → Mat R r) (W : Fin d → List (Fin a)) :=
  L.frame (fun j => word X (W j))

def More (L : Index r) (X : Fin a → Mat R r) (W : Fin d → List (Fin a))
    (l : List (Fin a)) :=
  Independent (Restriction.extend (L.vec (word X l)) (Frame L X W))

theorem independent_cases [DecidableEq R] (F : Rows R b d) : Independent F ∨ ¬Independent F := by
  obtain ⟨k,u,⟨D⟩⟩ := Rank.resolve F
  cases k with
  | zero =>
    left
    intro v e
    obtain ⟨x,h⟩ := (D.basis.span v).mp e
    exact fun i => (h i).symm.trans (Restriction.columns_zero _ _ _)
  | succ k =>
    right
    intro ind
    let i := Rank.first k
    have z := ind _ (Restriction.cols D.basis i)
    have eq := D.basis.indep (unit i) (fun j => (Rank.mv_unit _ _ j).trans (z j)) i
    exact zero_ne_one (eq.symm.trans (unit_eq _))

theorem enough [DecidableEq R] (h : Independent (Frame L X W)) {l}
    (none : ¬More L X W l) : Spanned (fun j => word X (W j)) (word X l) :=
  L.span (Restriction.range_closed h _ (fun no => none (Restriction.extend_indep h no)))

theorem longer [DecidableEq R] [DecidableEq E] (f : SimultaneousLinear.Embedding ι)
    (abs : Absolute (fun i => cast ι (X i))) (le : d < r*r)
    (h : Independent (Frame L X W)) (short : ∀ i, (W i).length ≤ d) :
    ∃ l, l.length ≤ d+1 ∧ More L X W l := by
  have test (l) : More L X W l ∨ ¬More L X W l := independent_cases _
  rcases test [] with a|s
  · exact ⟨[],Nat.zero_le _,a⟩
  have inner (i) : (∃ j, More L X W (i::W j)) ∨ ¬∃ j, More L X W (i::W j) := by
    rcases Rank.finite (P:=fun j => More L X W (i::W j)) (fun _ => test _) with p|q
    · exact .inl p
    exact .inr (fun ⟨j,v⟩ => q j v)
  rcases Rank.finite inner with ⟨i,j,p⟩|no
  · exact ⟨i::W j,Nat.succ_le_succ (short j),p⟩
  exact (Nat.not_le_of_lt le (spanning f abs (enough h s)
    (fun i j => enough h (l:=i::W j) (fun p => no i ⟨j,p⟩)))).elim

theorem more_cons {l} (h : More L X W l) :
    Independent (Frame L X (Rank.cons l W)) := by
  intro x e
  apply h
  intro i
  have p : ∀ j, Restriction.extend (L.vec (word X l)) (Frame L X W) i j =
      Frame L X (Rank.cons l W) i j := Rank.allRows rfl (fun _ => rfl)
  exact (dot_congr p (fun _ => rfl)).trans (e i)

theorem basis [DecidableEq R] [DecidableEq E] (f : SimultaneousLinear.Embedding ι)
    (abs : Absolute (fun i => cast ι (X i))) (L : Index r) (le : d ≤ r*r) :
    ∃ W : Fin d → List (Fin a), Independent (Frame L X W) ∧ ∀ i, (W i).length ≤ d := by
  induction d with
  | zero => exact ⟨fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨W,h,short⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨l,a,p⟩ := longer f abs le h short
    exact ⟨_,more_cons p,Rank.allRows a (fun i => Nat.le_succ_of_le (short i))⟩

end

end SWP.MatrixReader
