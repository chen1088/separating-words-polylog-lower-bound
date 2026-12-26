import SWP.S03GroupWords.SimpleGroups.AlternatingReader
import SWP.S03GroupWords.Permutations.AlternatingTable

/-! # Spelling commutators using only conjugates of a listed error -/

namespace SWP.Error
open SWP.PositiveWalk SWP.Sampling SWP.Pure
open SWP.Support (Action)
open SWP.KernelTests (comm)
variable {n a b l d u v r j k f : Nat} {G : FinGroup n} {A : Action G d} {Y : Fin a → Fin n}
  {X : Fin b → Fin n} {E : Fin f → Fin n} {x y z : Fin n}

def Cost (G : FinGroup n) (X : Fin b → Fin n) (k : Nat) (x : Fin n) :=
  ∃ w : SignedWord b, w.length ≤ k ∧ evalWord G X w = x

theorem Cost.unit (G : FinGroup n) (X : Fin b → Fin n) (k : Nat) : Cost G X k G.one :=
  ⟨[],Nat.zero_le _,rfl⟩

theorem Cost.letter (G : FinGroup n) (X : Fin b → Fin n) (i) : Cost G X 1 (X i) :=
  ⟨[(i,true)],Nat.le_refl _,CosetWords.eval_single _ _ _⟩

theorem Cost.mono (p : Cost G X u x) (le : u ≤ v) : Cost G X v x := by
  obtain ⟨w,len,e⟩ := p
  exact ⟨w,Nat.le_trans len le,e⟩

theorem Cost.mul (p : Cost G X u x) (q : Cost G X v y) :
    Cost G X (u+v) (G.mul x y) := by
  obtain ⟨a,la,rfl⟩ := p
  obtain ⟨b,lb,rfl⟩ := q
  exact ⟨a++b,by rw [List.length_append]; exact Nat.add_le_add la lb,KernelTests.eval_append _ _ _ _⟩

theorem Cost.inv (p : Cost G X u x) : Cost G X u (G.inv x) := by
  obtain ⟨w,len,rfl⟩ := p
  refine ⟨KernelTests.inverse w,?_,KernelTests.eval_inverse _ _ _⟩
  rw [← Coord.unit_cost,KernelTests.cost_inverse KernelTests.nat_cost_laws,Coord.unit_cost]
  exact len

/-- After any conjugation of radius r the resulting element costs at most k. -/
def Around (G : FinGroup n) (Y : Fin a → Fin n) (X : Fin b → Fin n) (r k : Nat) (x : Fin n) :=
  ∀ h, Cost G Y r h → Cost G X k (conjugate G h x)

theorem Around.weaken (p : Around G Y X r u x) (rad : j ≤ r) (len : u ≤ v) :
    Around G Y X j v x := fun h c => (p h (c.mono rad)).mono len

theorem comm_eq (G : FinGroup n) (x y) :
    comm G x y = G.mul x (G.inv (conjugate G y x)) := by
  unfold KernelTests.comm conjugate
  rw [inv_mul_rev,inv_mul_rev,inv_inv,G.mul_assoc,G.mul_assoc]

theorem Around.step (p : Around G Y X (r+1) k x) (i : Fin a) :
    Around G Y X r (k+k) (comm G x (Y i)) := by
  intro h c
  have hom : KernelTests.Hom G G (conjugate G h) := conjugate_product G h
  rw [comm_eq,hom,hom.inv,← conjugate_mul]
  exact (p h (c.mono (Nat.le_succ _))).mul (p _ (c.mul (Cost.letter _ _ _))).inv

def Contains (G : FinGroup n) (Y : Fin a → Fin n) (E : Fin f → Fin n) (X : Fin b → Fin n) :=
  ∀ i (w : SignedWord a), w.length ≤ 5 → ∃ j, X j = conjugate G (evalWord G Y w) (E i)

theorem Contains.full (h : Contains G Y E X) (i : Fin f) : Around G Y X 5 1 (E i) := by
  rintro g ⟨w,len,rfl⟩
  obtain ⟨j,e⟩ := h i w len
  rw [← e]
  exact Cost.letter G X j

/-! ## At most two commutators reach a three-cycle -/

def Covers (A : Action G d) (Y : Fin a → Fin n) :=
  ∀ c : Cycles.Three d, ∃ i, ∀ j, A.act (Y i) j = c.act j

def Found (A : Action G d) (Y : Fin a → Fin n) (X : Fin b → Fin n) :=
  ∃ y, Around G Y X 3 4 y ∧ ∃ c : Cycles.Three d, ∀ i, A.act y i = c.act i

theorem finish (cover : Covers A Y) (p : Around G Y X 4 2 x) (ok : Ready (A.act x)) :
    Found A Y X := by
  obtain ⟨a,b,c,h,u,v,w,t,e⟩ := ok.finish
  obtain ⟨i,hi⟩ := cover ⟨a,b,c,h⟩
  exact ⟨_,p.step i,⟨u,v,w,t⟩,fun j => (act_comm (A:=A) (x:=x) (y:=Y i)
    (a:=a) (b:=b) (c:=c) (fun _ => rfl) hi j).trans (e j)⟩

theorem first (big : 5 ≤ d) (alt : Alternating A) (cover : Covers A Y)
    (p : Around G Y X 5 1 x) (ne : x ≠ G.one) : Found A Y X := by
  obtain ⟨j,mv⟩ := moves alt ne
  rcases prepare big (A.inj x) mv with ready|⟨a,b,c,h,ready⟩
  · exact finish cover (p.weaken (by decide) (by decide)) ready
  obtain ⟨i,hi⟩ := cover ⟨a,b,c,h⟩
  have e := act_comm (A:=A) (x:=x) (y:=Y i) (a:=a) (b:=b) (c:=c) (fun _ => rfl) hi
  apply finish cover (p.step i)
  rcases ready with ⟨a,b,c,t,x,y,z⟩|⟨a,b,c,r,t,u,v,w,x,y,z⟩
  · exact .inl ⟨a,b,c,t,(e _).trans x,(e _).trans y,(e _).trans z⟩
  · exact .inr ⟨a,b,c,r,t,u,v,w,(e _).trans x,(e _).trans y,(e _).trans z⟩

/-! ## Transport to any ordered triple using at most three further letters -/

theorem send (big : 5 ≤ d) (cover : Covers A Y) (a b u v : Fin d) :
    ∃ g, Cost G Y 1 g ∧ A.act g a = b ∧
      (u ≠ a → u ≠ b → A.act g u = u) ∧ (v ≠ a → v ≠ b → A.act g v = v) := by
  by_cases h : a = b
  · exact ⟨G.one,Cost.unit _ _ _,(A.one a).trans h,fun _ _ => A.one u,fun _ _ => A.one v⟩
  obtain ⟨c,ca,cb,cu,cv⟩ := outside_four big a b u v
  have t : Triple a b c := ⟨h,ca.symm,cb.symm⟩
  obtain ⟨i,e⟩ := cover ⟨a,b,c,t⟩
  exact ⟨Y i,Cost.letter _ _ _,(e a).trans (cycle_a t),
    fun l r => (e u).trans (cycle_fixed l r cu.symm),
    fun l r => (e v).trans (cycle_fixed l r cv.symm)⟩

theorem align (big : 5 ≤ d) (cover : Covers A Y) {a b c i j k : Fin d}
    (u : Triple a b c) (v : Triple i j k) : ∃ g, Cost G Y 3 g ∧
      A.act g a = i ∧ A.act g b = j ∧ A.act g c = k := by
  obtain ⟨p,cp,pa,_⟩ := send big cover a i a a
  obtain ⟨q,cq,qb,fix,_⟩ := send big cover (A.act p b) j i i
  have ea : A.act (G.mul q p) a = i := by
    rw [A.mul,pa,fix (fun e => u.1 (A.inj p _ _ (pa.trans e))) v.1]
  have eb : A.act (G.mul q p) b = j := (A.mul _ _ _).trans qb
  obtain ⟨r,cr,rc,ra,rb⟩ := send big cover (A.act (G.mul q p) c) k i j
  refine ⟨_,cr.mul (cq.mul cp),?_,?_,(A.mul _ _ _).trans rc⟩
  · rw [A.mul,ea]
    exact ra (fun e => u.2.1 (A.inj _ _ _ (ea.trans e))) v.2.1
  · rw [A.mul,eb]
    exact rb (fun e => u.2.2 (A.inj _ _ _ (eb.trans e))) v.2.2

theorem Found.any (h : Found A Y X) (big : 5 ≤ d) (cover : Covers A Y) (c : Cycles.Three d) :
    ∃ g, Cost G X 4 g ∧ ∀ i, A.act g i = c.act i := by
  obtain ⟨x,p,f,e⟩ := h
  obtain ⟨g,hg,h1,h2,h3⟩ := align big cover f.ok c.ok
  refine ⟨_,p g hg,?_⟩
  intro i
  unfold Cycles.Three.act at *
  rw [act_conjugate e,h1,h2,h3]

/-! ## The two diameter bounds for any list containing the required conjugates -/

theorem Found.product (h : Found A Y X) (big : 5 ≤ d) (cover : Covers A Y)
    (xs : List (Cycles.Three d)) :
    ∃ g, Cost G X (4*xs.length) g ∧ ∀ i, A.act g i = Cycles.product xs i := by
  induction xs with
  | nil => exact ⟨_,Cost.unit _ _ _,A.one⟩
  | cons c cs ih =>
    obtain ⟨x,px,ex⟩ := h.any big cover c
    obtain ⟨y,py,ey⟩ := ih
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact ⟨_,px.mul py,fun i => by rw [A.mul,ey,ex]; rfl⟩

theorem alternating (h : Contains G Y E X) (live : ∃ i, E i ≠ G.one)
    (big : 5 ≤ d) (alt : Alternating A) (cover : Covers A Y) :
    SignedDiameterLe G X (4*d) := by
  obtain ⟨i,hi⟩ := live
  have found := first big alt cover (h.full i) hi
  intro g
  obtain ⟨xs,len,eq⟩ := Cycles.width (alt.even g)
  obtain ⟨z,p,e⟩ := found.product big cover xs
  have same := alt.faithful z g (fun j => (e j).trans (eq j))
  rw [← same]
  exact p.mono (Nat.mul_le_mul_left _ len)

theorem order (h : Contains G Y E X) (live : ∃ i, E i ≠ G.one)
    (simple : SimpleQuotients.NonabelianSimple G) (cover : ∀ x, ∃ i, Y i = x) :
    SignedDiameterLe G X (n-1) := by
  obtain ⟨i,hi⟩ := live
  obtain ⟨v,hv⟩ := CosetWords.finite_selection (fun x (w : SignedWord b) =>
    w.length ≤ 1 ∧ evalWord G X w = conjugate G x (E i)) (by
      intro x
      obtain ⟨j,rfl⟩ := cover x
      exact h.full i _ ((Cost.letter _ _ _).mono (by decide)))
  intro g
  obtain ⟨w,len,eq⟩ := Powers.cayley_short (Powers.conjugates_generate simple.2 hi) g
  refine ⟨CosetWords.lift v w,?_,?_⟩
  · have le := CosetWords.lift_length v (fun x => (hv x).1) w
    rw [Nat.mul_one] at le
    exact Nat.le_trans le len
  · rw [CosetWords.lift_eval]
    exact (CosetWords.map_eval G G id (fun _ _ => rfl) _ _ (fun x => (hv x).2) w).trans eq

section
open SWP.Extract (pack)

/-! ## A fixed polynomial list of signed conjugators, including the empty one -/

def stride (a : Nat) := 2*a+1

def sign (i : Fin 2) := if i.val = 0 then false else true

theorem sign_onto (p : Bool) : ∃ i, sign i = p := by
  cases p with
  | false => exact ⟨⟨0,by decide⟩,rfl⟩
  | true => exact ⟨⟨1,by decide⟩,rfl⟩

theorem slots (a : Nat) : ∃ F : Fin (stride a) → SignedWord a,
    (∀ i, (F i).length ≤ 1) ∧ (∃ i, F i = []) ∧ ∀ l, ∃ i, F i = [l] := by
  obtain ⟨P⟩ := Gain.pairs 2 a
  let F := fun j => [(P.right j,sign (P.left j))]
  refine ⟨Coord.extend F [],?_,⟨_,Coord.extend_last _ _⟩,?_⟩
  · intro i
    rcases Coord.split i with rfl|⟨j,rfl⟩
    · rw [Coord.extend_last]; exact Nat.zero_le _
    · simp [Coord.extend_old, F]
  · rintro ⟨i,p⟩
    obtain ⟨j,rfl⟩ := sign_onto p
    refine ⟨(pack j i).castSucc,?_⟩
    rw [Coord.extend_old]
    unfold F
    rw [P.fst,P.snd]

theorem words (a k : Nat) : ∃ W : Fin ((stride a)^k) → SignedWord a,
    (∀ i, (W i).length ≤ k) ∧ ∀ w : SignedWord a, w.length ≤ k → ∃ i, W i = w := by
  induction k with
  | zero =>
    refine ⟨fun _ => [],fun _ => Nat.le_refl _,?_⟩
    intro w len
    cases w with
    | nil => exact ⟨⟨0,Nat.zero_lt_one⟩,rfl⟩
    | cons _ _ => exact (Nat.not_lt_zero _ len).elim
  | succ k ih =>
    obtain ⟨W,sw,all⟩ := ih
    obtain ⟨F,sf,⟨e,empty⟩,letters⟩ := slots a
    obtain ⟨P⟩ := Gain.pairs ((stride a)^k) (stride a)
    refine ⟨fun i => F (P.right i) ++ W (P.left i),?_,?_⟩
    · intro i
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add (sw _) (sf _)
    · intro w len
      cases w with
      | nil =>
        obtain ⟨j,hj⟩ := all [] (Nat.zero_le _)
        refine ⟨pack j e,?_⟩
        dsimp only
        rw [P.fst,P.snd,empty,hj]; rfl
      | cons l w =>
        obtain ⟨j,hj⟩ := all w (Nat.le_of_succ_le_succ len)
        obtain ⟨i,hi⟩ := letters l
        refine ⟨pack j i,?_⟩
        dsimp only
        rw [P.fst,P.snd,hj,hi]; rfl

def count (a f : Nat) := (stride a)^5*f

set_option genInjectivity false in
structure Catalogue (a f : Nat) where
  word : Fin (count a f) → SignedWord a
  source : Fin (count a f) → Fin f
  short : ∀ i, (word i).length ≤ 5
  all : ∀ i (w : SignedWord a), w.length ≤ 5 → ∃ j, source j = i ∧ word j = w

theorem catalogue (a f : Nat) : Nonempty (Catalogue a f) := by
  obtain ⟨W,len,all⟩ := words a 5
  obtain ⟨P⟩ := Gain.pairs ((stride a)^5) f
  refine ⟨⟨fun j => W (P.left j),P.right,fun _ => len _,?_⟩⟩
  intro i w le
  obtain ⟨j,rfl⟩ := all w le
  exact ⟨pack j i,P.snd _ _,congrArg W (P.fst _ _)⟩

end

/-! ## Polynomial diameter for the fixed list of conjugated errors -/

def Catalogue.values (c : Catalogue a f) (G : FinGroup n) (Y : Fin a → Fin n)
    (E : Fin f → Fin n) (i) := conjugate G (evalWord G Y (c.word i)) (E (c.source i))

theorem Catalogue.contains (c : Catalogue a f) (G : FinGroup n) (Y : Fin a → Fin n)
    (E : Fin f → Fin n) : Contains G Y E (c.values G Y E) := by
  intro i w le
  obtain ⟨j,p,q⟩ := c.all i w le
  exact ⟨j,by rw [values,p,q]⟩

def Catalogue.fill (c : Catalogue a f) (V : Fin a → SignedWord l)
    (W : Fin f → SignedWord l) (i) :=
  KernelTests.conjugateWord (CosetWords.lift V (c.word i)) (W (c.source i))

theorem Catalogue.evaluate (c : Catalogue a f) (G : FinGroup n) (S : Fin l → Fin n)
    (V : Fin a → SignedWord l) (W : Fin f → SignedWord l) (i) :
    evalWord G S (c.fill V W i) =
      c.values G (fun j => evalWord G S (V j)) (fun j => evalWord G S (W j)) i := by
  rw [fill,KernelTests.eval_conjugate,CosetWords.lift_eval]; rfl

theorem Catalogue.price (c : Catalogue a f) {V : Fin a → SignedWord l}
    {W : Fin f → SignedWord l} (small : ∀ i, (V i).length ≤ u)
    (errors : ∀ i, (W i).length ≤ v) (i) :
    (c.fill V W i).length ≤ 5*u+v+5*u := by
  have len := Nat.le_trans (CosetWords.lift_length V small (c.word i)) (Nat.mul_le_mul_right _ (c.short i))
  rw [fill,← Coord.unit_cost,KernelTests.cost_conjugate KernelTests.nat_cost_laws,Coord.unit_cost,Coord.unit_cost]
  exact Nat.add_le_add (Nat.add_le_add len (errors _)) len

def Setting (G : FinGroup n) (Y : Fin a → Fin n) (Q : Nat) :=
  (SimpleQuotients.NonabelianSimple G ∧ n ≤ Q ∧ ∀ x, ∃ i, Y i = x) ∨
    ∃ d, ∃ A : Action G d, 5 ≤ d ∧ d ≤ Q ∧ Alternating A ∧ Covers A Y

/-- Lemma 5.3. The stronger bounds are n−1 and 4d respectively. -/
theorem diameter {Q : Nat} (input : Setting G Y Q) (live : ∃ i, E i ≠ G.one)
    (h : Contains G Y E X) : SignedDiameterLe G X (4*Q) := by
  intro x
  rcases input with ⟨simple,size,cover⟩|⟨d,A,big,size,alt,cover⟩
  · have p : Cost G X (n-1) x := order h live simple cover x
    exact p.mono (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans size
      (Nat.le_mul_of_pos_left _ (by decide))))
  · have p : Cost G X (4*d) x := alternating h live big alt cover x
    exact p.mono (Nat.mul_le_mul_left _ size)

theorem Catalogue.diameter {Q : Nat} (c : Catalogue a f)
    (input : Setting G Y Q) (live : ∃ i, E i ≠ G.one) :
    SignedDiameterLe G (c.values G Y E) (4*Q) :=
  Error.diameter input live (c.contains _ _ _)

end SWP.Error
