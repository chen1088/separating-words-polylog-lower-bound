import SWP.S05SimpleGroups.Inverse
import SWP.S03GroupWords.Classical.MatrixReader
import SWP.S06FactorActions.Models.ModelBounds

/-! # Faithful matrix representations and block extension over a fixed field -/

namespace SWP.Bands
open SWP.PositiveWalk SWP.Counting
open SWP.WordMerge (Candidate Succeeds Coefficients ShortCoefficients arity)
open SWP.Inverse (Inputs Common Short Good)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Gate (Bound)
open SWP.CosetWords (Whole)
variable {a b d e f h k j l m n p q r s t u v D L Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin a → Fin n} {ord : Fin b → Nat} {M : ∀ i, FinGroup (ord i)}

section
set_option exponentiation.threshold 1000
open SWP.Pairing (Mat unit eye)
open SWP.Rank (mm mv extend)
open SWP.MatrixReader (Same same_mul mm_left mm_right mm_assoc)
variable {R : Type} [Field R] {A B C : Mat R d} {Z : Fin n → Mat R d}

structure Linear (G : FinGroup n) (Z : Fin n → Mat R d) : Prop where
  rep : Restriction.Rep G Whole Z
  inj : ∀ x, (∀ v i, mv (Z x) v i = v i) → x = G.one

def SectionOf (R : Type) [Field R] (T : FinGroup m) (d : Nat) :=
  ∃ n, ∃ G : FinGroup n, ∃ Z : Fin n → Mat R d, Linear G Z ∧ ∃ π, SimpleQuotients.Epi G T π

theorem Linear.one (z : Linear G Z) : Same (Z G.one) (eye R d) := by
  intro i j
  rw [← Rank.mv_unit (Z G.one) j i,z.rep.one]
  exact (Pairing.eye_at i j).symm

theorem Linear.mul (z : Linear G Z) (g h) : Same (Z (G.mul g h)) (mm (Z g) (Z h)) := by
  intro i j
  rw [← Rank.mv_unit (Z (G.mul g h)) j i,← Rank.mv_unit (mm (Z g) (Z h)) j i,
    z.rep.mul trivial trivial,Rank.mv_mm]

theorem Linear.extend (z : Linear G Z) : Linear G (fun x => Rank.extend (Z x)) := by
  refine ⟨⟨CosetWords.whole_subgroup G,?_,?_⟩,?_⟩
  · intro v
    apply Rank.allRows
    · exact Rank.extend_head _ _
    exact fun i => (Rank.extend_tail _ v i).trans (z.rep.one _ _)
  · intro x y _ _ v
    apply Rank.allRows
    · rw [Rank.extend_head,Rank.extend_head,Rank.extend_head]
    intro i
    rw [Rank.extend_tail,Rank.extend_tail,z.rep.mul trivial trivial]
    exact Rank.mv_congr _ (fun j => (Rank.extend_tail (Z y) v j).symm) _
  intro x h
  apply z.inj x
  intro v i
  exact (Rank.extend_tail (Z x) (Rank.cons 0 v) i).symm.trans (h _ i.succ)

theorem SectionOf.pad (h : SectionOf R T d) (le : d ≤ D) : SectionOf R T D := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨n,G,Z,z,ep⟩ := ih
    exact ⟨_,_,_,z.extend,ep⟩

/-! ## Right-invertible matrices and free left translations -/

def UnitMat (A : Mat R d) := ∃ B, Same (mm A B) (eye R d)

omit [Field R] in
theorem chain (e : Same A B) (h : Same B C) : Same A C := fun i j => (e i j).trans (h i j)

omit [Field R] in
theorem back (e : Same A B) : Same B A := fun i j => (e i j).symm

omit [Field R] in
theorem self (A : Mat R d) : Same A A := fun _ _ => rfl

theorem UnitMat.to (u : UnitMat A) (h : Same A B) : UnitMat B := by
  obtain ⟨C,e⟩ := u
  exact ⟨_,chain (same_mul (back h) (self C)) e⟩

theorem UnitMat.mul (u : UnitMat A) (v : UnitMat B) : UnitMat (mm A B) := by
  obtain ⟨U,e⟩ := u
  obtain ⟨V,f⟩ := v
  have z := chain (back (mm_assoc B V U)) (chain (same_mul f (self U)) (mm_left U))
  exact ⟨mm V U,chain (mm_assoc A B _) (chain (same_mul (self A) z) e)⟩

theorem UnitMat.cancel (u : UnitMat A) (h : Same (mm B A) A) : Same B (eye R d) := by
  obtain ⟨U,e⟩ := u
  exact chain (back (mm_right B)) (chain (same_mul (self B) (back e))
    (chain (back (mm_assoc B A U)) (chain (same_mul h (self U)) e)))

theorem Linear.units (z : Linear G Z) (g) : UnitMat (Z g) := by
  refine ⟨Z (G.inv g),chain (back (z.mul _ _)) ?_⟩
  rw [G.mul_inv]
  exact z.one

theorem Linear.free (z : Linear G Z) (u : UnitMat A) {g} (h : Same (mm (Z g) A) A) :
    g = G.one := by
  apply z.inj
  intro v i
  exact (MatrixReader.same_mv (u.cancel h) _ i).trans (Rank.mv_eye v i)

structure Listing (U : Fin m → Mat R d) : Prop where
  inj : ∀ i j, Same (U i) (U j) → i = j
  onto : ∀ A, ∃ i, Same (U i) A

theorem matrices (q d : Nat) [Field (Fin q)] :
    ∃ m, ∃ U : Fin m → Mat (Fin q) d, Listing U ∧ m ≤ q^(d*d) := by
  obtain ⟨n,V,vi,vo⟩ := Gain.vectors q d
  obtain ⟨m,B,bi,bo⟩ := Gain.vectors n d
  let U : Fin m → Mat (Fin q) d := fun z i => V (B z i)
  have inj : ∀ i j, Same (U i) (U j) → i = j := fun i j e =>
    bi i j (fun k => vi _ _ (e k))
  refine ⟨m,U,⟨inj,?_⟩,?_⟩
  · intro A
    obtain ⟨s,e⟩ := CosetWords.finite_selection (fun i z => ∀ j, V z j = A i j) (fun i => vo (A i))
    obtain ⟨u,f⟩ := bo s
    refine ⟨u,?_⟩
    intro i j
    dsimp only [U]
    rw [f,e]
  rw [Nat.pow_mul]
  apply SimultaneousLinear.count (fun i => SimultaneousLinear.record id (U i))
  exact fun i j e => inj i j (SimultaneousLinear.read_record (R:=Fin q)
    (label:=id) ⟨fun _ _ h => h⟩ e)

end

section
set_option exponentiation.threshold 1000
open SWP.Pairing (Mat unit eye)
open SWP.Rank (mm mv extend)
open SWP.MatrixReader (Same same_mul mm_left mm_right mm_assoc)
variable {R : Type} [Field R] {A B C : Mat R d} {Z : Fin n → Mat R d}
variable {U : Fin m → Mat R d}

/-! ## One positive order multiple for all linear sections over a field -/

theorem Listing.act (all : Listing U) (z : Linear G Z) :
    ∃ F : Support.Action G m, ∀ g i, Same (U (F.act g i)) (mm (Z g) (U i)) := by
  obtain ⟨act,e⟩ := CosetWords.finite_selection (fun g (f : Fin m → Fin m) =>
    ∀ i, Same (U (f i)) (mm (Z g) (U i)))
    (fun g => CosetWords.finite_selection _ (fun i => all.onto (mm (Z g) (U i))))
  refine ⟨⟨act,?_,?_⟩,e⟩
  · intro i
    exact all.inj _ _ (chain (e _ _) (chain (same_mul z.one (self _)) (mm_left _)))
  intro g h i
  apply all.inj
  exact chain (e _ _) (chain (same_mul (z.mul _ _) (self _))
    (chain (mm_assoc _ _ _) (back (chain (e _ _) (same_mul (self _) (e h i))))))

theorem Listing.divides (all : Listing U) {P : Fin m → Prop} [DecidablePred P]
    (test : ∀ i, P i ↔ UnitMat (U i)) (z : Linear G Z) : n ∣ coreCard P := by
  obtain ⟨F,e⟩ := all.act z
  have stable : Stable F Whole P := by
    intro g _ i hi
    exact (test _).mpr (((z.units g).mul ((test i).mp hi)).to (back (e g i)))
  have single (i) (hi : P i) : coreCard (Stab F Whole i) ∣ 1 := by
    have eq : coreCard (Stab F Whole i) = 1 := by
      apply card_single G.one
      intro x
      constructor
      · intro h
        have f := e x i
        rw [h.2] at f
        exact z.free ((test i).mp hi) (back f)
      intro h
      exact ⟨trivial,h.symm ▸ F.one i⟩
    rw [eq]
  have h := orbit_divides F (CosetWords.whole_subgroup _) P stable single
  rw [card_full (P:=Whole) (fun _ => trivial),Nat.one_mul] at h
  exact h

theorem quotient {π : Fin n → Fin m} (ep : SimpleQuotients.Epi G T π) : m ∣ n := by
  have onto : Onto G Whole T π :=
    ⟨fun x y _ _ => ep.map_mul x y,fun y => by
      obtain ⟨x,e⟩ := ep.onto y
      exact ⟨x,trivial,e⟩⟩
  have h := quotient_dvd (CosetWords.whole_subgroup _) onto
  rwa [card_full (P:=Whole) (fun _ => trivial)] at h

/-- Count the right-invertible matrices. No product formula for the order of GL is needed. -/
theorem field (q D : Nat) [Field (Fin q)] :
    ∃ e, 0 < e ∧ e ≤ q^(D*D) ∧
      ∀ m (T : FinGroup m) d, d ≤ D → SectionOf (Fin q) T d → m ∣ e := by
  obtain ⟨b,U,all,size⟩ := matrices q D
  let P := fun i => ∃ j, ∀ x y, mm (U i) (U j) x y = eye (Fin q) D x y
  let dec : DecidablePred P := fun i => existsDec (fun j => ∀ x y,
    mm (U i) (U j) x y = eye (Fin q) D x y)
  have test (i) : P i ↔ UnitMat (U i) := by
    constructor
    · rintro ⟨j,h⟩
      exact ⟨_,h⟩
    rintro ⟨A,h⟩
    obtain ⟨j,e⟩ := all.onto A
    exact ⟨j,chain (same_mul (self _) e) h⟩
  refine ⟨coreCard P,?_,?_,?_⟩
  · obtain ⟨i,e⟩ := all.onto (eye _ _)
    have unit : UnitMat (eye (Fin q) D) := ⟨_,mm_left _⟩
    exact card_pos ((test i).mpr (unit.to (back e)))
  · have h := card_mono (P:=P) (Q:=Whole) (fun _ _ => trivial)
    rw [card_full (P:=Whole) (fun _ => trivial)] at h
    exact Nat.le_trans h size
  intro m T d le h
  obtain ⟨n,G,Z,z,π,ep⟩ := h.pad le
  exact Nat.dvd_trans (quotient ep) (all.divides test z)

end

section
set_option exponentiation.threshold 1000

/-! ## Integer band endpoints and order estimates -/

/-- The coefficient field, when present, is fixed for every model over that field size q. -/
abbrev Fields := ∀ q, Option (Field (Fin q))

variable {Φ : Fields}

def Fits (Φ : Fields) (L q n : Nat) :=
  ∃ d, 0 < d ∧ q^d ≤ 2^L ∧ ∃ R, Φ q = some R ∧
    ∃ G : FinGroup n, @SectionOf n (Fin q) R G d

def Above (Φ : Fields) (L v n : Nat) := ∃ q, 2^v ≤ q ∧ Fits Φ L q n
def Band (Φ : Fields) (L v n : Nat) := ∃ q, 2^v ≤ q ∧ q < 2^(v+v) ∧ Fits Φ L q n
def bits (L t : Nat) := (L+L)*t

theorem dimension (pos : 0 < v) (scale : v*t = L) (lo : 2^v ≤ q) (fit : q^d ≤ 2^L) :
    d ≤ t := by
  have le := Nat.le_trans (Nat.pow_le_pow_left lo d) fit
  rw [← Nat.pow_mul,← scale] at le
  exact Nat.le_of_not_gt (fun h => Nat.not_le_of_lt
    (Nat.mul_lt_mul_of_pos_left h pos) (Outer.exp_cancel le))

theorem Fits.small (p : Fits Φ L q n) : q ≤ 2^L := by
  obtain ⟨d,pd,fit,_⟩ := p
  rcases Nat.eq_zero_or_pos q with rfl|pq
  · exact Nat.zero_le _
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.pow_one q).symm)
    (Nat.pow_le_pow_right pq pd)) fit

theorem order (pos : 0 < v) (scale : v*t = L) (p : Above Φ L v n) : n ≤ 2^bits L t := by
  obtain ⟨q,lo,d,_,fit,R,_,G,H⟩ := p
  let _ := R
  obtain ⟨e,pe,le,all⟩ := field q d
  have bound := Nat.le_trans (Nat.le_of_dvd pe (all _ G d (Nat.le_refl _) H)) le
  rw [Nat.pow_mul] at bound
  have h := Nat.le_trans bound (Nat.pow_le_pow_left fit d)
  rw [← Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.le_add_right _ _) (dimension pos scale lo fit)))

theorem field_multiple (Φ : Fields) (pos : 0 < v) (scale : v*t = L)
    (q) (hi : q < 2^(v+v)) : ∃ e, 0 < e ∧ e ≤ 2^bits L t ∧
      ∀ n, 2^v ≤ q → Fits Φ L q n → n ∣ e := by
  cases eq : Φ q with
  | none =>
    refine ⟨1,Nat.succ_pos _,Nat.pow_pos (by decide),?_⟩
    rintro n _ ⟨_,_,_,R,h,_⟩
    rw [eq] at h
    cases h
  | some R =>
    let _ := R
    obtain ⟨e,pe,le,all⟩ := field q t
    refine ⟨e,pe,?_,?_⟩
    · have h := Nat.le_trans le (Nat.pow_le_pow_left (Nat.le_of_lt hi) _)
      rw [← Nat.pow_mul,← Nat.mul_assoc,Nat.add_mul,scale] at h
      exact h
    rintro n lo ⟨d,_,fit,R',h,G,H⟩
    rw [eq] at h
    cases h
    exact all _ G d (dimension pos scale lo fit) H

end

section
set_option exponentiation.threshold 1000

/-! ## Coefficients for every subfamily below a common order bound -/

structure Source (a L : Nat) (M : ∀ i, FinGroup (ord i)) : Prop where
  pos : 0 < L
  letters : a ≤ 2^L
  few : b ≤ 2^L
  simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)
  two : ∀ i, Readout.Two (M i)
  ore : ∀ i, Mixed.Ore (M i)

def Limited (a : Nat) (M : ∀ i, FinGroup (ord i)) (k : Nat) : Inputs a :=
  fun n G S => Inverse.Order a M n G S ∧ n ≤ 2^k

def fee := Inverse.step 10 (Inverse.orderExp 1)

structure Names (F : Inputs a) (k : Nat) (C : Coefficients a) (s : Nat) : Prop where
  live : 0 < a
  short : ShortCoefficients C s
  good : Good F C
  cost : Inverse.factor (arity C) s ≤ 2^(fee*k)

theorem Source.filter (src : Source a L M) (le : L ≤ k) :
    ∃ d, ∃ f : Fin d → Fin b, Readout.Models (fun i => M (f i)) (2^k) ∧
      ∀ n G S, Limited a M k n G S → Inverse.Order a (fun i => M (f i)) n G S := by
  obtain ⟨f,t⟩ := Section.enumerate (fun i => ord i ≤ 2^k)
  refine ⟨_,f,⟨Nat.pow_pos (by decide),?_,t.valid,fun i => src.two _⟩,?_⟩
  · exact Nat.le_trans (SimultaneousLinear.count f t.inj)
      (Nat.le_trans src.few (Nat.pow_le_pow_right (by decide) le))
  rintro n G S ⟨⟨⟨i,π,ep,inj⟩,simple,gen⟩,size⟩
  have fit := Nat.le_trans (Nat.le_of_dvd (Nat.lt_of_le_of_lt
    (Nat.zero_le _) G.one.isLt) (quotient ep)) size
  obtain ⟨j,rfl⟩ := t.cover i fit
  exact ⟨⟨j,π,ep,inj⟩,simple,gen⟩

theorem Source.big (src : Source a L M) (le : L ≤ k) : 2 ≤ 2^k :=
  Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans src.pos le))

theorem Source.width (src : Source a L M) (le : L ≤ k) : a ≤ (2^k)^1 := by
  rw [Nat.pow_one]
  exact Nat.le_trans src.letters (Nat.pow_le_pow_right (by decide) le)

theorem Source.names (src : Source a L M) (live : 0 < a) (le : L ≤ k) :
    ∃ C s, Names (Limited a M k) k C s := by
  obtain ⟨_,f,models,sub⟩ := src.filter le
  obtain ⟨C,len,short,good⟩ := Inverse.order_names models (fun i => src.simple (f i))
    (fun i => src.ore (f i)) (src.big le) live (src.width le)
  refine ⟨_,_,live,short,fun n G S h => good n G S (sub n G S h),?_⟩
  have ar : Bound (2^k) 10 (arity C) := ⟨Nat.le_of_eq len⟩
  have size : Bound (2^k) (Inverse.orderExp 1) ((2^k)^(Inverse.orderExp 1)) := ⟨Nat.le_refl _⟩
  have h := (Inverse.step_bound (src.big le) ar size).le
  rw [Nat.mul_comm fee k,Nat.pow_mul]
  exact h

end

section
variable {Φ : Fields}
set_option exponentiation.threshold 1000

/-! ## One inverse candidate per field size in the band -/

def spell (a j : Nat) : Candidate a := fun i => WordMerge.copies [i] j

theorem fixed (G : FinGroup n) (S : Fin a → Fin n) (div : n ∣ j+1) :
    Succeeds G S (spell a j) := by
  intro i
  rw [spell,Inverse.copies_eval,evalPositive,evalPositive,G.mul_one]
  calc
    _ = gp G (S i) (1+j) := by rw [gp_add,gp_one]
    _ = _ := by
      rw [Nat.add_comm 1 j]
      obtain ⟨k,e⟩ := div
      rw [e,gp_mul,Mixed.period,Mixed.gp_unit]

theorem field_word (Φ : Fields) (a : Nat) (pos : 0 < v) (scale : v*t = L)
    (q : Fin (2^(v+v))) :
    ∃ P : Candidate a, Short P (2^bits L t) ∧ ∀ n (G : FinGroup n) S,
      2^v ≤ q.val → Fits Φ L q.val n → Succeeds G S P := by
  obtain ⟨e,pe,le,all⟩ := field_multiple Φ pos scale q.val q.isLt
  obtain ⟨j,rfl⟩ := Inverse.split_pos pe
  refine ⟨spell a j,?_,fun n G S lo fit => fixed G S (all n lo fit)⟩
  intro i
  rw [spell,WordMerge.copies_length,List.length_singleton,Nat.mul_one]
  exact le

theorem candidates (Φ : Fields) (a : Nat) (pos : 0 < v) (scale : v*t = L) :
    ∃ xs : List (Candidate a), xs.length = 2^(v+v) ∧
      (∀ P ∈ xs, Short P (2^bits L t)) ∧ ∀ n (G : FinGroup n) S,
        Band Φ L v n → Inverse.SomeHit G S xs := by
  obtain ⟨F,e⟩ := CosetWords.finite_selection _ (field_word Φ a pos scale)
  refine ⟨(Catalog.points _).map F,?_,?_,?_⟩
  · rw [List.length_map,catalog_points_length]
  · intro P mem
    obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases mem
    exact (e i).1
  rintro n G S ⟨q,lo,hi,fit⟩
  let i : Fin (2^(v+v)) := ⟨q,hi⟩
  exact ⟨_,Sweep.mem_map_of (Catalog.point i) F,(e i).2 _ G S lo fit⟩

end

section
variable {Φ : Fields}
set_option exponentiation.threshold 1000
variable {F U V : Inputs a} {C : Coefficients a}

/-! ## Adding the cost of one common-length merge -/

def Solved (F : Inputs a) (k : Nat) := ∃ v, v+1 ≤ 2^k ∧ Common F v

theorem Solved.weaken (h : Solved F k) (le : k ≤ j) : Solved F j := by
  obtain ⟨v,u,p⟩ := h
  exact ⟨_,Nat.le_trans u (Nat.pow_le_pow_right (by decide) le),p⟩

theorem Solved.restrict (h : Solved F k) (sub : ∀ n G S, U n G S → F n G S) : Solved U k := by
  obtain ⟨v,u,p,len,e⟩ := h
  exact ⟨_,u,p,len,fun n G S h => e n G S (sub n G S h)⟩

theorem Names.restrict (h : Names F k C s) (sub : ∀ n G S, U n G S → F n G S) :
    Names U k C s :=
  ⟨h.live,h.short,fun n G S f => h.good n G S (sub _ _ _ f),h.cost⟩

theorem Names.join (h : Names F k C s) (left : Solved U j) (right : Solved V j)
    (cover : ∀ n G S, F n G S → U n G S ∨ V n G S) : Solved F (fee*k+j) := by
  obtain ⟨u,lu,P,sp,lp⟩ := left
  obtain ⟨v,lv,R,sr,rp⟩ := right
  have hp : Short P (2^j) := fun i => (sp i).symm ▸ lu
  have hr : Short R (2^j) := fun i => (sr i).symm ▸ lv
  have price := Inverse.merge_bound h.short hp hr (Nat.pow_pos (by decide)) ⟨0,h.live⟩
  rw [Inverse.exact_weight] at price
  refine ⟨Inverse.length C P R,?_,_,Inverse.exact_weight C P R,?_⟩
  · rw [Nat.pow_add]
    exact Nat.le_trans price (Nat.mul_le_mul_right _ h.cost)
  intro n G S f
  apply Inverse.success
  apply WordMerge.merge_succeeds G S C C P R (h.good _ _ _ f) (h.good _ _ _ f)
  rcases cover n G S f with l|r
  · left
    intro i
    rw [lp _ _ _ l,G.mul_inv]
  right
  intro i
  rw [rp _ _ _ r,G.mul_inv]

def Target (a : Nat) (M : ∀ i, FinGroup (ord i)) (P : Nat → Prop) : Inputs a :=
  fun n G S => Inverse.Order a M n G S ∧ P n

theorem Source.prepare (src : Source a L M) (live : 0 < a) (le : L ≤ k)
    {P : Nat → Prop} (cost : ∀ n, P n → n ≤ 2^k) :
    ∃ C s, Names (Target a M P) k C s := by
  obtain ⟨C,s,h⟩ := src.names live le
  exact ⟨_,_,h.restrict (fun n _ _ x => ⟨x.1,cost n x.2⟩)⟩

theorem Source.bottom (src : Source a L M) :
    Solved (Limited a M L) (Inverse.orderScale 1 * (L*L)) := by
  obtain ⟨_,f,models,sub⟩ := src.filter (Nat.le_refl L)
  have p := Inverse.order models (fun i => src.simple (f i)) (fun i => src.ore (f i))
    (src.big (Nat.le_refl _)) (src.width (Nat.le_refl _)) (Nat.le_refl _)
  exact p.restrict sub

end

end SWP.Bands
