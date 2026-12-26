import SWP.S08OrbitComparisons.Classical.OfferedCopy

/-! # The change of a paired element depends only on its two input blocks -/

namespace SWP.Offered
open SWP.PositiveWalk SWP.Pairing SWP.Counting
variable {n m d e q a b k r l h : Nat} {G : FinGroup n} {T : FinGroup m} {x y g f : Fin n}
  {K : Fin n → Prop} {π : Fin n → Fin m} {R : Type} [Field R] {H : Ambient G R d e} {z : R}
  {i j : Fin d}
set_option exponentiation.threshold 1000

section
open SWP.Rank (origin mix_congr zero_linear)
variable {u v w : Space R d e}

omit [Field R] in
theorem Match.replace {u' v' : Space R d e} (h : Match u v) (a : Same u' u)
    (b : Same v' v) : Match u' v' :=
  ⟨fun i => (a.x i).trans ((h.1 i).trans (b.x i).symm),
    fun i => (a.y i).trans ((h.2 i).trans (b.y i).symm)⟩

theorem match_act (hx : Copy H Pairing.Prime x) (h : Match u v) :
    Match (H.act x u) (H.act x v) := by
  apply hx.apply (prime R) (P:=fun g => Match (H.act g u) (H.act g v))
    (h.replace (H.one _) (H.one _))
  intro i j t y _ _ b z hz
  have eq : Match (block i j t (H.act z u)) (block i j t (H.act z v)) :=
    ⟨move_congr hz.1 _ _ _,move_congr hz.2 _ _ _⟩
  exact eq.replace ((H.mul _ _ _).trans (b _)) ((H.mul _ _ _).trans (b _))

theorem complementary (lin : Linear (H.act x)) (hx : Copy H Pairing.Prime x) (i : Fin e) :
    Same (H.act x (outside i)) (outside i) := by
  have h : Match (outside (R:=R) (d:=d) i) (origin R d e) := ⟨fun _ => rfl,fun _ => rfl⟩
  have a := (match_act hx h).replace (Same.refl _) (zero_linear lin)
  exact ⟨a.1,a.2,fixed_rest hx _⟩

def delta (u v : Space R d e) := mix (-1) u v

theorem cancel_delta (h : Same (delta u v) (delta u w)) : Same v w :=
  ⟨fun i => add_left_cancel (h.x i),fun i => add_left_cancel (h.y i),fun i => add_left_cancel (h.rest i)⟩

theorem delta_rest (hx : Copy H Pairing.Prime x) (u) (i) :
    (delta u (H.act x u)).rest i = 0 := by
  change (-1)*u.rest i + (H.act x u).rest i = 0
  rw [fixed_rest hx,neg_mul,one_mul,neg_add_cancel]

theorem delta_match (hx : Copy H Pairing.Prime x) (h : Match u v) :
    Same (delta u (H.act x u)) (delta v (H.act x v)) := by
  have eq := match_act hx h
  constructor
  · intro i
    dsimp only [delta,mix,combine]
    rw [h.1,eq.1]
  · intro i
    dsimp only [delta,mix,combine]
    rw [h.2,eq.2]
  exact fun i => (delta_rest hx _ _).trans (delta_rest hx _ _).symm

/-! ## Two short tables determine the whole conjugated copy -/

def ActsLinearly (H : Ambient G R d e) := ∀ g, Linear (H.act g)

theorem from_columns (lin : ActsLinearly H) (hx : Copy H Pairing.Prime x) (hy : Copy H Pairing.Prime y)
    (c : Columns (H.act x) (H.act y)) : x = y :=
  H.faithful _ _ ((agreement (lin _) (lin _)).span c.1 c.2
    (fun i => (complementary (lin _) hx i).trans (complementary (lin _) hy i).symm))

theorem delta_conjugate (lin : ActsLinearly H) (g x : Fin n) (u : Space R d e) :
    Same (H.act g (delta (H.act (G.inv g) u) (H.act x (H.act (G.inv g) u))))
      (delta u (H.act (conjugate G g x) u)) := by
  have a := H.mul g (G.inv g) u
  rw [G.mul_inv] at a
  have eq := a.symm.trans (H.one u)
  exact ((lin g).2 (-1) _ _).trans (mix_congr _ eq
    ((Rank.conjugate_act H g x (H.act (G.inv g) u)).symm.trans ((lin _).1 _ _ eq)))

theorem conjugate_same (lin : ActsLinearly H) (hx : Copy H Pairing.Prime x)
    (c : Columns (H.act g) (H.act f)) (r : Rows (H.act (G.inv g)) (H.act (G.inv f))) :
    conjugate G g x = conjugate G f x := by
  apply H.faithful
  intro v
  have h := delta_match hx (r.matching (lin _) (lin _) v)
  apply cancel_delta (u:=v)
  exact (delta_conjugate lin g x v).symm.trans
    ((c.same (lin _) (lin _) (delta_rest hx _)).trans
      (((lin f).1 _ _ h).trans (delta_conjugate lin f x v)))

theorem same_projection {D E : Fin m → Prop} (lin : ActsLinearly H)
    (a : Lift G (Copy H Pairing.Prime) K π D g) (b : Lift G (Copy H Pairing.Prime) K π E f)
    (c : Columns (H.act g) (H.act f)) (r : Rows (H.act (G.inv g)) (H.act (G.inv f))) :
    ∀ t, D t ↔ E t := by
  intro t
  apply Iff.trans (a.onto t).symm
  apply Iff.trans _ (b.onto t)
  constructor
  · rintro ⟨y,⟨x,hx,eq⟩,e⟩
    exact ⟨y,⟨x,hx,(conjugate_same lin hx c r).symm.trans eq⟩,e⟩
  rintro ⟨y,⟨x,hx,eq⟩,e⟩
  exact ⟨y,⟨x,hx,(conjugate_same lin hx c r).trans eq⟩,e⟩

end

section
open SWP.SimultaneousLinear (Alphabet pack unpack)
variable {label : R → Fin q} {A B : Space R d e → Space R d e} {u v : Space R d e}

/-! ## Short finite names for coordinate tables -/

def join (i : Fin (q^a)) (j : Fin (q^b)) : Fin (q^(a+b)) :=
  Fin.cast (Nat.pow_add _ _ _).symm (pack j i)

theorem split_join {i k : Fin (q^a)} {j l : Fin (q^b)} (h : join i j = join k l) :
    i = k ∧ j = l := by
  have e := congrArg Fin.val h
  have p : pack j i = pack l k := Fin.ext e
  exact ⟨(unpack p).2,(unpack p).1⟩

def many (x : Fin b → Fin (q^a)) : Fin (q^(a*b)) :=
  Fin.cast (Nat.pow_mul _ _ _).symm (SimultaneousLinear.code _ _ x)

theorem split_many {x y : Fin b → Fin (q^a)} (h : many x = many y) : ∀ i, x i = y i := by
  have e := congrArg Fin.val h
  exact SimultaneousLinear.read (show SimultaneousLinear.code _ _ x = SimultaneousLinear.code _ _ y from Fin.ext e)

def namePair (label : R → Fin q) (u : Space R d e) : Fin (q^(d+d)) :=
  join (SimultaneousLinear.code _ _ (fun i => label (u.x i))) (SimultaneousLinear.code _ _ (fun i => label (u.y i)))

def nameAll (label : R → Fin q) (u : Space R d e) : Fin (q^(d+d+e)) :=
  join (namePair label u) (SimultaneousLinear.code _ _ (fun i => label (u.rest i)))

omit [Field R] in
theorem read_pair (a : Alphabet R q label) (h : namePair label u = namePair label v) :
    Match u v := by
  obtain ⟨x,y⟩ := split_join h
  exact ⟨fun i => a.inj _ _ (SimultaneousLinear.read x i),fun i => a.inj _ _ (SimultaneousLinear.read y i)⟩

omit [Field R] in
theorem read_all (a : Alphabet R q label) (h : nameAll label u = nameAll label v) :
    Same u v := by
  obtain ⟨x,y⟩ := split_join h
  have eq := read_pair a x
  exact ⟨eq.1,eq.2,fun i => a.inj _ _ (SimultaneousLinear.read y i)⟩

/-! ## Encoding the columns and the inverse rows in twice the support times the dimension -/

def nameCols (label : R → Fin q) (A : Space R d e → Space R d e) :
    Fin (q^((d+d+e)*(d+d))) :=
  Fin.cast (congrArg (fun t => q^t) (Nat.mul_add _ _ _).symm)
    (join (many (fun i => nameAll label (A (left i)))) (many (fun i => nameAll label (A (right i)))))

def nameRows (label : R → Fin q) (A : Space R d e → Space R d e) :
    Fin (q^((d+d)*(d+d+e))) :=
  Fin.cast (congrArg (fun t => q^t) (show (d+d)*d+(d+d)*d+(d+d)*e = (d+d)*(d+d+e)
    from by rw [Nat.mul_add _ (d+d),Nat.mul_add]))
    (join (join (many (fun i => namePair label (A (left i))))
      (many (fun i => namePair label (A (right i))))) (many (fun i => namePair label (A (outside i)))))

theorem uncast {u v : Fin a} {h : a = b} (eq : Fin.cast h u = Fin.cast h v) : u = v := by
  have e := congrArg Fin.val eq
  exact Fin.ext e

theorem read_cols (a : Alphabet R q label) (eq : nameCols label A = nameCols label B) :
    Columns A B := by
  unfold nameCols at eq
  obtain ⟨l,r⟩ := split_join (uncast eq)
  exact ⟨fun i => read_all a (split_many l i),fun i => read_all a (split_many r i)⟩

theorem read_rows (a : Alphabet R q label) (eq : nameRows label A = nameRows label B) :
    Rows A B := by
  unfold nameRows at eq
  obtain ⟨z,o⟩ := split_join (uncast eq)
  obtain ⟨l,r⟩ := split_join z
  exact ⟨fun i => read_pair a (split_many l i),fun i => read_pair a (split_many r i),
    fun i => read_pair a (split_many o i)⟩

end

section
open SWP.SimultaneousLinear (Alphabet pack unpack)
variable {label : R → Fin q} {A B : Space R d e → Space R d e} {u v : Space R d e}
variable {D : Fin k → Fin m → Prop}

/-! ## Bounding the number of distinct images and the size of each image -/

def Distinct (D : Fin k → Fin m → Prop) :=
  ∀ i j, (∀ t, D i t ↔ D j t) → i = j

theorem count_copies (alpha : Alphabet R q label) (lin : ActsLinearly H)
    (dist : Distinct D) (lifts : ∀ i, ∃ g, Lift G (Copy H Pairing.Prime) K π (D i) g) :
    k ≤ q^((d+d+e)*(d+d)+(d+d)*(d+d+e)) := by
  obtain ⟨p,hp⟩ := CosetWords.finite_selection (fun i g => Lift G (Copy H Pairing.Prime) K π (D i) g) lifts
  apply SimultaneousLinear.count (fun i => join (nameCols label (H.act (p i)))
    (nameRows label (H.act (G.inv (p i)))))
  intro i j eq
  obtain ⟨c,r⟩ := split_join eq
  exact dist i j (same_projection lin (hp i) (hp j) (read_cols alpha c) (read_rows alpha r))

theorem count_elements {E : Fin m → Prop} [DecidablePred E] (alpha : Alphabet R q label)
    (lin : ActsLinearly H) (l : Lift G (Copy H Pairing.Prime) K π E g) :
    coreCard E ≤ q^((d+d+e)*(d+d)) := by
  have mem := (l.onto (π G.one)).mp ⟨_,l.group.1,rfl⟩
  obtain ⟨p,r,hp⟩ := Section.number E mem
  have name (i) : ∃ x, Copy H Pairing.Prime x ∧ π (conjugate G g x) = p i := by
    obtain ⟨_,⟨x,hx,rfl⟩,a⟩ := (l.onto _).mpr (hp.valid i)
    exact ⟨_,hx,a⟩
  obtain ⟨c,hc⟩ := CosetWords.finite_selection
    (fun i x => Copy H Pairing.Prime x ∧ π (conjugate G g x) = p i) name
  apply SimultaneousLinear.count (fun i => nameCols label (H.act (c i)))
  intro i j eq
  have a := from_columns lin (hc i).1 (hc j).1 (read_cols alpha eq)
  apply hp.inj
  rw [← (hc i).2,← (hc j).2,a]

end

section
open SWP.SimultaneousLinear (Alphabet)
variable {label : R → Fin q} {D : Fin k → Fin m → Prop} [dec : ∀ i, DecidablePred (D i)]

/-! ## Total size of distinct offered copies in dimension 128 + e -/

theorem total_size (alpha : Alphabet R q label) (lin : ActsLinearly H)
    (dist : Distinct D) (lifts : ∀ i, ∃ g, Lift G (Copy H Pairing.Prime) K π (D i) g) :
    Probability.sumFin k (fun i => coreCard (D i)) ≤ q^((d+d+(d+d)+(d+d))*(d+d+e)) := by
  let c := (d+d+e)*(d+d)
  have bound (i) : coreCard (D i) ≤ q^c := by
    obtain ⟨g,l⟩ := lifts i
    exact count_elements alpha lin l
  have b := Probability.sumFin_mono (g:=fun _ => q^c) bound
  rw [Probability.sumFin_const] at b
  have z := Nat.le_trans b (Nat.mul_le_mul_right _ (count_copies alpha lin dist lifts))
  unfold c at z
  rw [← Nat.pow_add,Nat.mul_comm (d+d+e) (d+d),← Nat.add_mul,← Nat.add_mul] at z
  exact z

/-- 8.26. The two support blocks have combined dimension 128.
A whole copy has a 256r-entry name. Its elements need at most 128r
additional entries each. This bound is uniform in the number of automorphisms. -/
theorem offered_size {H : Ambient G R 64 e} [DecidableEq R]
    {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
    (p : Projection H K T π) (rank : 160 ≤ 128 + e)
    (full : Full H) (det : Volume Δ) (rest : Compatible form)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver G K (Isometry H kind σ form))
    (cmp : Comparison H K T π) (alpha : Alphabet R q label) (lin : ActsLinearly H)
    (dist : Distinct D) (offered : ∀ i, IsOffered H T π Δ (D i)) :
    Probability.sumFin k (fun i => coreCard (D i)) ≤ q^(384 * (128+e)) :=
  total_size alpha lin dist
    (fun i => classical_lift p rank full det rest law chain cmp (offered i))

end

end SWP.Offered
