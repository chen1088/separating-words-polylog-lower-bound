import DFA.CubicLength

/-!
# A transitive action costs a product of alternating diameters

The small-order part of the primitive reduction now uses composition
length. The product of the degrees on the list is at most the degree
of the transitive group. There is no cost for a repeated diagonal.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Function Equiv Perm Socle Descent Verification
variable {N n m d r : ℕ} {U : Subgroup (Perm (Fin n))}

def allowance (N n : ℕ) := 20300*bits N*Nat.log 2 n

def Priced (N n : ℕ) (T : Type) [Group T] (r : ℕ) : Prop :=
  ∃ L : List ℕ, (∀ d ∈ L, 5 ≤ d) ∧ L.prod ≤ n ∧
    CoordinateBound T r (2^allowance N n*(L.map worst).prod)

lemma combine_allowance (hd : 0 < d) (hm : 0 < m) (N : ℕ) :
    allowance N d + allowance N m ≤ allowance N (d*m) := by
  unfold allowance
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (log_product hd hm)

lemma natural_cost (lo : 2 ≤ n) (N : ℕ) :
    20200*bits N*Nat.log 2 n + 32*bits N ≤ allowance N n := by
  have e := Nat.le_mul_of_pos_right (bits N) (log_pos lo)
  unfold allowance
  linarith [Nat.zero_le (bits N)]

lemma alternating_price (h : AlternatingPieces U m)
    (le : n ≤ N) (cap : r*n ≤ N) (length : ∃ c ≤ 4*(Nat.log 2 n+1), Factors U c) :
    Priced N n U r := by
  refine ⟨[m],by simpa using (le_trans (by decide : 5 ≤ 9) h.lo),by simpa using h.degree,?_⟩
  let q := arrange U
  have size := (Nat.card_le_card_of_injective _ q.range.subtype_injective).trans
    (perm_count (Fintype.card (Pieces U)))
  have k : Nat.card q.range ≤ 2^(10000*(Nat.log 2 n)^2) := size.trans
    (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_left h.count 2).trans
      (by linarith [Nat.zero_le (Nat.log 2 n ^ 2)])))
  have lo : 2 ≤ n := by have := h.big; omega
  have rn := (Nat.le_mul_of_pos_right r (show 0<n by omega)).trans cap
  have sub : Below ⊤ q.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top.mpr q.rangeRestrict_surjective]; exact .same
  have v : CoordinateBound q.rangeRestrict.ker r (2^(32*bits N)*worst m) := by
    rw [q.ker_rangeRestrict]
    exact h.power cap (sym_price (h.degree.trans le) h.lo)
  obtain ⟨i,len,s⟩ := length
  obtain ⟨j,hj,t⟩ := s.image q.rangeRestrict q.rangeRestrict_surjective
  have w := small_charge rn lo le k ⟨j,hj.trans len,t⟩
  apply (CoordinateBound.extension _ sub w v).weaken
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [←mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (natural_cost lo N))

theorem price_primitive (k : Reference.Kohl) (data : DegreeBound 16)
    (length : PrimitiveLength) (lo : 2 ≤ n) (le : n ≤ N) (cap : r*n ≤ N)
    (prim : Primitive U.subtype) : Priced N n U r := by
  have short := length n U lo prim
  rcases primitive_orders k data lo prim with small|⟨m,h⟩
  · have rn := (Nat.le_mul_of_pos_right r (show 0<n by omega)).trans cap
    refine ⟨[],by simp,by simpa using show 1 ≤ n by omega,?_⟩
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact (small_charge rn lo le small short).weaken (Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right _ _).trans (natural_cost lo N)))
  exact alternating_price h le cap short

lemma priced_tiny (n : ℕ) (lo : 1 ≤ n) (hi : n < 2)
    (U : Subgroup (Perm (Fin n))) (N r : ℕ) : Priced N n U r := by
  refine ⟨[],by simp,lo,?_⟩
  rw [List.map_nil,List.prod_nil,mul_one]
  intro G _ _ S gen I _ size p _
  apply ((Covers.top S).weaken (Nat.two_pow_pos _)).enlarge
  intro x _
  apply ker_coords.mpr
  intro i
  apply Subtype.ext
  apply Perm.ext
  intro z
  exact Fin.ext (by omega)

end
end DFA.DiameterProof.Cubic

namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Function Equiv Perm Socle Descent Verification
variable {N n d r : ℕ} {G : Type} [Group G] {u : G →* Sym n} {p : G →* Sym d}
  {b : Fin n → Fin d}


lemma price_blocks (eq : Commutes u p b) (tr : Transitive u) (inj : Injective u)
    (onto : Surjective b) (i : Fin d) (hd : 0<d) (hm : 0<piece b i)
    (up : Priced N d p.range r)
    (inside : Priced N (piece b i) (onBlock eq i).range (r*d)) :
    Priced N (d*piece b i) G r := by
  obtain ⟨L,a,s,h⟩ := up
  obtain ⟨M,c,t,k⟩ := inside
  refine ⟨L++M,?_,?_,?_⟩
  · intro j hj
    exact (List.mem_append.mp hj).elim (a j) (c j)
  · rw [List.prod_append]
    exact Nat.mul_le_mul s t
  · have sub : Below ⊤ p.rangeRestrict.range := by
      rw [MonoidHom.range_eq_top.mpr p.rangeRestrict_surjective]; exact .same
    have v := all_blocks eq tr inj onto i k
    rw [← p.ker_rangeRestrict] at v
    apply (CoordinateBound.extension _ sub h v).weaken
    rw [List.map_append,List.prod_append,mul_mul_mul_comm,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (combine_allowance hd hm N))

theorem price_transitive (k : Reference.Kohl) (data : DegreeBound 16) (length : PrimitiveLength) (lo : 1≤n)
    (le : n≤N) (cap : r*n≤N) {U : Subgroup (Perm (Fin n))} (tr : Transitive U.subtype)
    : Priced N n U r := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases two : 2≤n
    · by_cases blk : HasBlocks U.subtype
      · obtain ⟨d,hd,lt,p,b,onto,eq⟩ := blk
        let i : Fin d := ⟨0,by omega⟩
        have size := pieces tr onto eq i
        have hm : 1<piece b i := by
          by_contra! a
          have h := Nat.mul_le_mul_left d a
          omega
        have dm : 2*d≤n := by nlinarith
        have md : 2*piece b i≤n := by nlinarith
        have f := ih d lt (r:=r) (by omega) (by omega)
          ((Nat.mul_le_mul_left r lt.le).trans cap)
          (range_transitive (quotient_transitive eq onto tr))
        have g := ih (piece b i) (by omega) (r:=r*d) (by omega) (by omega)
          (by rw [mul_assoc,size]; exact cap)
          (onBlock_transitive eq tr i)
        have w := price_blocks eq tr U.subtype_injective onto i (by omega) (by omega) f g
        rwa [size] at w
      · exact price_primitive k data length two le cap ⟨tr,blk⟩
    · exact priced_tiny n lo (by omega) U N r

/-- The exact transitive estimate used by the recursion. -/
theorem transitive (k : Reference.Kohl) (data : DegreeBound 16) (length : PrimitiveLength)
    {F : Type} [Fintype F] [DecidableEq F] {P : Set (Perm F)}
    (pos : 0 < Fintype.card F) (le : Fintype.card F ≤ N) (tr : Connects P) :
    ∃ L : List ℕ, (∀ d ∈ L, 5 ≤ d) ∧ L.prod ≤ Fintype.card F ∧
      Within P (2^(20300 * bits N ^ 2)*(L.map worst).prod) := by
  let T := Subgroup.closure P
  let q := rename (Fintype.equivFin F)
  let f := number T.subtype
  have inj : Injective f.rangeRestrict := by
    intro x y e
    apply T.subtype_injective
    apply q.injective
    exact congrArg (fun t : f.range => t.val) e
  have act : Transitive f.range.subtype := by
    apply range_transitive
    apply transitive_image
    intro x y
    obtain ⟨g,h,e⟩ := tr x y
    exact ⟨⟨_,h⟩,e⟩
  obtain ⟨L,d,s,h⟩ := price_transitive k data length pos le
    (by simpa using le : 1*Fintype.card F≤N) act
  refine ⟨L,d,s,?_⟩
  have sub : Below ⊤ f.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective]; exact .same
  apply CoordinateBound.single
  apply (h.pull _ inj sub).weaken
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance
  rw [sq,←mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (bits_mono le))

end
end DFA.DiameterProof.Cubic
