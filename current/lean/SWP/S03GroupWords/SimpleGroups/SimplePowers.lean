import SWP.S03GroupWords.Permutations.Alternating

/-! # Diameter bounds for powers of a simple group -/

namespace SWP.Powers

open SWP.PositiveWalk

section

open SWP.CosetWords (SignedGenerates)
variable {m a : Nat} {T : FinGroup m} {S : Fin a → Fin m} {t : Fin m}

def Simple (T : FinGroup m) : Prop :=
  ∀ N : Fin m → Prop, SimpleQuotients.Normal T N → (∃ x, N x ∧ x ≠ T.one) → ∀ x, N x

def Abelian (T : FinGroup m) : Prop := ∀ x y, T.mul x y = T.mul y x

def Span (T : FinGroup m) (S : Fin a → Fin m) (x : Fin m) : Prop :=
  ∃ w : SignedWord a, evalWord T S w = x

theorem span_subgroup (T : FinGroup m) (S : Fin a → Fin m) :
    FiniteSubgroup T (Span T S) := by
  refine ⟨⟨[],rfl⟩,?_,?_⟩
  · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u++v,CosetWords.eval_append T S u v⟩
  · rintro x ⟨u,rfl⟩
    exact ⟨CosetWords.inverse u,CosetWords.eval_inverse T S u⟩

theorem in_span (T : FinGroup m) (S : Fin a → Fin m) (i : Fin a) : Span T S (S i) :=
  ⟨[(i,true)],T.mul_one _⟩

theorem word_in {N : Fin m → Prop} (h : FiniteSubgroup T N) (mem : ∀ i, N (S i))
    (w : SignedWord a) : N (evalWord T S w) := by
  induction w with
  | nil => exact h.1
  | cons l w ih =>
    apply h.2.1 _ _ _ ih
    obtain ⟨i,b⟩ := l
    cases b with
    | true => exact mem i
    | false => exact h.2.2 _ (mem i)

theorem cayley_short (gen : SignedGenerates T S) (z : Fin m) :
    ∃ w : SignedWord a, w.length ≤ m-1 ∧ evalWord T S w = z := by
  obtain ⟨w,e⟩ := gen z
  have cos : CosetWords.RightCosets T (fun x => x = T.one) (fun x => x) :=
    fun x y => (SimpleQuotients.ratio_one T x y).symm
  obtain ⟨v,eq,_,le⟩ := CosetWords.simple_path T S cos w
  exact ⟨v,le,eq.trans e⟩

theorem conjugates_generate (hs : Simple T) (ne : t ≠ T.one) :
    SignedGenerates T (fun x => conjugate T x t) := by
  let F := fun x => conjugate T x t
  have norm : SimpleQuotients.Normal T (Span T F) := by
    apply SimpleQuotients.normal_of_closed _ _ (span_subgroup T F)
    rintro g y ⟨w,rfl⟩
    rw [CosetWords.map_eval T T (conjugate T g) (conjugate_product T g) F
      (fun i => F (T.mul g i)) (fun i => (conjugate_mul T g i t).symm)]
    exact word_in (span_subgroup T F) (fun i => in_span T F (T.mul g i)) w
  have mem : Span T F t := by
    have h := in_span T F T.one
    change Span T F (conjugate T T.one t) at h
    rwa [conjugate_one] at h
  exact hs _ norm ⟨t,mem,ne⟩

theorem noncommuting_or_abelian (T : FinGroup m) :
    (∃ x y, T.mul x y ≠ T.mul y x) ∨ Abelian T := by
  have dec (x : Fin m) : (∃ y, T.mul x y ≠ T.mul y x) ∨ ¬∃ y, T.mul x y ≠ T.mul y x := by
    rcases Coord.finite_cases (fun y => T.mul x y ≠ T.mul y x)
        (fun _ => Decidable.em _) with yes | no
    · exact .inl yes
    · exact .inr (fun ⟨y,h⟩ => no y h)
  rcases Coord.finite_cases _ dec with yes | no
  · exact .inl yes
  · right
    intro x y
    by_cases eq : T.mul x y = T.mul y x
    · exact eq
    · exact (no x ⟨y,eq⟩).elim

end

section

variable {m a b : Nat} {T : FinGroup m}

theorem trivial_row {X : Fin a → Fin m} (ones : ∀ i, X i = T.one) (u : SignedWord a) :
    evalWord T X u = T.one := by
  induction u with
  | nil => rfl
  | cons l w ih =>
    have h : evalLetter T X l = T.one := by
      obtain ⟨i,t⟩ := l
      cases t with
      | true => exact ones _
      | false => exact (congrArg T.inv (ones _)).trans (inv_one T)
    rw [evalWord_cons,h,T.one_mul,ih]

end

section

open SWP.CosetWords (diam SignedGenerates)
open SWP.SimpleQuotients (Epi Normal NonabelianSimple)
variable {n m a b d : Nat} {G : FinGroup n} {T : FinGroup m} {S : Fin a → Fin n}
  {A : Support.Action T d} {π : Fin b → Fin n → Fin m}

def FactorBound (T : FinGroup m) (k : Nat) : Prop :=
  ∀ {n a : Nat} {G : FinGroup n} {π : Fin n → Fin m} {S : Fin a → Fin n}
    {N : Fin n → Prop} {w : Nat}, Epi G T π → Normal G N →
    (∀ t, ∃ y : SignedWord a, y.length ≤ w ∧ π (evalWord G S y) = t) →
    (∃ x : SignedWord a, N (evalWord G S x) ∧ π (evalWord G S x) ≠ T.one ∧ x.length ≤ w) →
    ∀ t, ∃ v : SignedWord a, N (evalWord G S v) ∧ π (evalWord G S v) = t ∧ v.length ≤ k*w

theorem general_factor (hs : Simple T) : FactorBound T (3*m) := by
  intro n a G π S N w ep normal lift witness t
  obtain ⟨x,hx,ne,le⟩ := witness
  let u := evalWord G S x
  obtain ⟨R,hR⟩ := CosetWords.finite_selection
    (fun z y => List.length y ≤ w ∧ π (evalWord G S y) = z) lift
  let D := fun z => KernelTests.conjugateWord (R z) x
  have hd (z : Fin m) : N (evalWord G S (D z)) := by
    unfold D
    rw [KernelTests.eval_conjugate]
    exact (normal.2 _ _).mpr hx
  have eq (z : Fin m) : π (evalWord G S (D z)) = conjugate T z (π u) := by
    unfold D
    rw [KernelTests.eval_conjugate,ep.conj,(hR z).2]
  have bound (z : Fin m) : (D z).length ≤ 3*w := by
    unfold D
    rw [← Coord.unit_cost, KernelTests.cost_conjugate KernelTests.nat_cost_laws,Coord.unit_cost,
      Coord.unit_cost, Nat.succ_mul 2,Nat.two_mul]
    exact Nat.add_le_add (Nat.add_le_add (hR z).1 le) (hR z).1
  obtain ⟨v,hv,ev⟩ := cayley_short (conjugates_generate hs ne) t
  refine ⟨CosetWords.lift D v,?_,?_,?_⟩
  · rw [CosetWords.lift_eval]; exact word_in normal.1 hd v
  · rw [CosetWords.lift_eval,CosetWords.map_eval G T π ep.map_mul _ _ eq]; exact ev
  · have p := Nat.le_trans (CosetWords.lift_length D bound v)
      (Nat.mul_le_mul_right (3*w) (Nat.le_trans hv (Nat.sub_le m 1)))
    rw [← Nat.mul_assoc,Nat.mul_comm m 3] at p
    exact p

theorem alternating_factor (hd : 5 ≤ d) (alt : Pure.Alternating A) :
    FactorBound T (12*d) := by
  intro n a G π S N w ep normal lift witness t
  have whole : KernelTests.Normal G (fun _ => True) :=
    ⟨⟨trivial,fun _ _ _ _ => trivial,fun _ _ => trivial⟩,fun _ _ => Iff.rfl⟩
  obtain ⟨x,hx,ne,le⟩ := witness
  have cheap : ∀ z, ∃ y : SignedWord a, True ∧ KernelTests.cost (fun _ => 1) y ≤ w ∧
      π (evalWord G S y) = z := by
    intro z
    obtain ⟨y,ly,ey⟩ := lift z
    exact ⟨y,trivial,by rw [Coord.unit_cost]; exact ly,ey⟩
  obtain ⟨v,mem,_,eq,len⟩ := Pure.pure_projection KernelTests.nat_cost_laws hd alt ep.map_mul
    (Nat.zero_le w) normal whole ⟨x,hx,by rw [Coord.unit_cost];exact le,ne⟩ cheap t
  rw [Coord.unit_cost,KernelTests.times_nat] at len
  exact ⟨v,mem,eq,len⟩

theorem alternating_noncommuting (hd : 5 ≤ d) (alt : Pure.Alternating A) :
    ∃ x y, T.mul x y ≠ T.mul y x := by
  let i : Fin d := ⟨0,Nat.lt_of_lt_of_le (by decide) hd⟩
  obtain ⟨j,ji,_,_,_⟩ := Pure.outside_four hd i i i i
  obtain ⟨k,ki,kj,_,_⟩ := Pure.outside_four hd i j j j
  obtain ⟨l,li,lj,lk,_⟩ := Pure.outside_four hd i j k k
  have left : Pure.Triple i j k := ⟨Ne.symm ji,Ne.symm ki,Ne.symm kj⟩
  have right : Pure.Triple i j l := ⟨Ne.symm ji,Ne.symm li,Ne.symm lj⟩
  obtain ⟨x,ex⟩ := alt.full _ (Pure.cycle_even left)
  obtain ⟨y,ey⟩ := alt.full _ (Pure.cycle_even right)
  refine ⟨x,y,?_⟩
  intro e
  have h := congrArg (fun g => A.act g i) e
  change A.act (T.mul x y) i = A.act (T.mul y x) i at h
  rw [A.mul,A.mul,ey i,ex i,Pure.cycle_a left,Pure.cycle_a right,
    ex j,ey j,Pure.cycle_b,Pure.cycle_b] at h
  exact lk h.symm

theorem realize_coordinate {k : Nat} (hs : NonabelianSimple T)
    (ep : ∀ i, Epi G T (π i)) (dis : Coord.Distinct T π)
    (gen : SignedGenerates G S) (price : FactorBound T k) (i : Fin b) (t : Fin m) :
    ∃ x : SignedWord a, Coord.Supported T π i (evalWord G S x) ∧
      π i (evalWord G S x) = t ∧ x.length ≤ k*(30*b^2*diam T) := by
  apply price (ep i) (Coord.supported_normal ep i) _ (Coord.isolate hs ep dis gen i) t
  intro z
  obtain ⟨y,le,hy⟩ := Coord.short_lift (ep i) gen z
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h : 0 < 30*b^2 := Nat.mul_pos (by decide) (Nat.pow_pos pos)
  have bound := Nat.mul_le_mul_right (diam T) h
  rw [Nat.one_mul] at bound
  exact ⟨y,Nat.le_trans le bound,hy⟩

end

section

open SWP.CosetWords (diam SignedGenerates)
open SWP.SimpleQuotients (Epi NonabelianSimple)
variable {n m a b d k : Nat} {G : FinGroup n} {T : FinGroup m} {S : Fin a → Fin n}
  {π : Fin b → Fin n → Fin m}

theorem assemble (ep : ∀ i, Epi G T (π i))
    (ready : ∀ i t, ∃ x : SignedWord a, Coord.Supported T π i (evalWord G S x) ∧
      π i (evalWord G S x) = t ∧ x.length ≤ k)
    (z : Fin b → Fin m) :
    ∃ x : SignedWord a, x.length ≤ b*k ∧ ∀ i, π i (evalWord G S x) = z i := by
  induction b with
  | zero => exact ⟨[],Nat.zero_le _,fun i => i.elim0⟩
  | succ b ih =>
    have lower (i : Fin b) (t : Fin m) :
        ∃ x : SignedWord a, Coord.Supported T (fun j : Fin b => π j.castSucc) i
          (evalWord G S x) ∧ π i.castSucc (evalWord G S x) = t ∧ x.length ≤ k := by
      obtain ⟨x,mem,e,le⟩ := ready i.castSucc t
      refine ⟨x,?_,e,le⟩
      intro j ne
      exact mem j.castSucc (fun h => ne (Fin.ext (congrArg (fun v : Fin (b+1) => v.val) h)))
    obtain ⟨x,hx,ex⟩ := ih (π:=fun i => π i.castSucc) (fun _ => ep _) lower
      (fun i => z i.castSucc)
    let j := Fin.last b
    obtain ⟨y,m,ey,hy⟩ := ready j (T.mul (T.inv (π j (evalWord G S x))) (z j))
    refine ⟨x++y,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]; exact Nat.add_le_add hx hy
    intro i
    rw [CosetWords.eval_append,(ep i).map_mul]
    rcases Coord.split i with e | ⟨q,e⟩
    · change i = j at e
      rw [e,ey,← T.mul_assoc,T.mul_inv,T.one_mul]
    · have ne : q.castSucc ≠ j := fun h => Nat.ne_of_lt q.isLt (congrArg Fin.val h)
      rw [e,m q.castSucc ne,T.mul_one]
      exact ex q

theorem combine_bound (k b D : Nat) : b*(k*(30*b^2*D)) = k*30*b^3*D := by
  rw [Nat.mul_left_comm b k,← Nat.mul_assoc b,Nat.mul_left_comm b 30,
    Nat.mul_comm b (b^2),← Nat.pow_succ,← Nat.mul_assoc k,
    ← Nat.mul_assoc k 30]

theorem product_bound (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (sep : Coord.Separates G T π) (price : FactorBound T k) :
    diam G ≤ k*30*b^3*diam T := by
  obtain ⟨r,le,f,_,minimal⟩ := Coord.select_minimal hs ep sep
  let q := fun i => π (f i)
  have eq : ∀ i, Epi G T (q i) := fun i => ep _
  apply (CosetWords.diam_spec G _).mpr
  intro a S gen x
  obtain ⟨v,hv,ev⟩ := assemble eq
    (realize_coordinate hs eq minimal.distinct gen price) (fun i => q i x)
  rw [combine_bound] at hv
  exact ⟨v,Nat.le_trans hv (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))),minimal.1.eq eq ev⟩

end

section

open SWP.CosetWords (diam)
open SWP.SimpleQuotients (Epi NonabelianSimple)
variable {n m b d : Nat} {G : FinGroup n} {T : FinGroup m} {A : Support.Action T d}
  {π : Fin b → Fin n → Fin m}

theorem simple_power (hs : NonabelianSimple T) (ep : ∀ i, Epi G T (π i))
    (sep : Coord.Separates G T π) : diam G ≤ 90*m*b^3*diam T := by
  have h := product_bound hs ep sep (general_factor hs.2)
  rw [Nat.mul_right_comm 3 m 30] at h
  exact h

end

end SWP.Powers

namespace SWP.Factors

open SWP.PositiveWalk
open SWP.SimpleQuotients
variable {m d r : Nat} {T : FinGroup m} {A : Support.Action T d}

/-- The complete alphabet needs no generating assumption. -/
theorem alternating_simple (hd : 5 ≤ d) (alt : Pure.Alternating A) :
    NonabelianSimple T := by
  refine ⟨Powers.alternating_noncommuting hd alt,?_⟩
  rintro N norm ⟨x,hx,nx⟩ y
  have epi : Epi T T id := ⟨fun _ _ => rfl,fun t => ⟨t,rfl⟩⟩
  have e (a : Fin m) : evalWord T id [(a,true)] = a := T.mul_one a
  have lift : ∀ a, ∃ v : SignedWord m, v.length ≤ 1 ∧ id (evalWord T id v) = a :=
    fun a => ⟨[(a,true)],Nat.le_refl _,e a⟩
  obtain ⟨v,hv,eq,_⟩ := Powers.alternating_factor hd alt epi norm lift
    ⟨[(x,true)],by rw [e]; exact hx,by rw [e]; exact nx,Nat.le_refl _⟩ y
  exact (show evalWord T id v = y from eq) ▸ hv

variable {sizes : Fin r → Nat} {N : Tuple sizes → Prop}

end SWP.Factors
