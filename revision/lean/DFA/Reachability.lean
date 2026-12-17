import DFA.Products
import Mathlib.Data.Fintype.Prod

/-!
# Consecutive slots in a prescribed sequence of subgroups
-/

/-! A right boundary in a finite group. Small growth after one block
of allowed positive choices makes a dense translate of a controlled
group. All counts here are integral. -/
namespace DFA.Reach
noncomputable section
open Classical Finset Sampling
variable {G H : Type} [Group G] [Group H]
variable {U V : Finset G} {x y : G} {S : Set G} {d : ℕ}

def loss (U : Finset G) (x : G) := (U.filter (fun z => z*x∉U)).card
def kept (U : Finset G) (x : G) := (U.filter (fun z => z*x∈U)).card

lemma count (U : Finset G) (x : G) : kept U x + loss U x = U.card :=
  filter_card_add_filter_neg_card_eq_card _

lemma loss_inverse (U : Finset G) (x : G) : loss U x⁻¹ = loss U x := by
  have eq : kept U x⁻¹ = kept U x := by
    apply card_bij' (fun z _ => z*x⁻¹) (fun z _ => z*x)
    · intro z hz
      simp only [mem_filter] at *
      exact ⟨hz.2,by simpa using hz.1⟩
    · intro z hz
      simp only [mem_filter] at *
      exact ⟨hz.2,by simpa using hz.1⟩
    · intros; simp
    · intros; simp
  have a := count U x
  have b := count U x⁻¹
  omega

lemma loss_product (U : Finset G) (x y : G) : loss U (x*y) ≤ loss U x + loss U y := by
  let V := U.filter (fun z => z*(x*y)∉U)
  have split : (V.filter (fun z => z*x∈U)).card +
      (V.filter (fun z => z*x∉U)).card = V.card := filter_card_add_filter_neg_card_eq_card _
  have a : (V.filter (fun z => z*x∉U)).card ≤ loss U x := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  have b : (V.filter (fun z => z*x∈U)).card ≤ loss U y := by
    apply card_le_card_of_injOn (fun z => z*x)
    · intro z hz
      obtain ⟨hv,hu⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hu, by rw [mul_assoc]; exact (mem_filter.mp hv).2⟩
    exact fun _ _ _ _ eq => mul_right_cancel eq
  change V.card ≤ _
  omega

lemma loss_step (sub : U⊆V) (step : ∀ z∈U, z*x∈V) : loss U x ≤ V.card-U.card := by
  have eq : (V \ U).card = V.card-U.card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  rw [← eq]
  apply card_le_card_of_injOn (fun z => z*x)
  · intro z hz
    obtain ⟨hu,hx⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨step z hu,hx⟩
  exact fun _ _ _ _ eq => mul_right_cancel eq

lemma loss_word (sub : U⊆V) (step : ∀ x ∈ S, ∀ z∈U, z*x∈V)
    (word : Cost S d y) : loss U y ≤ d*(V.card-U.card) := by
  obtain ⟨w,rfl,le,ok⟩ := word
  apply le_trans _ (Nat.mul_le_mul_right _ le)
  clear le
  induction w with
  | nil =>
    simp [loss]
    ext z
    simp
  | cons t w ih =>
    have b : loss U t ≤ V.card-U.card := by
      rcases ok t (by simp) with h|h
      · exact loss_step sub (step _ h)
      rw [← loss_inverse]
      exact loss_step sub (step _ h)
    rw [List.prod_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (loss_product _ _ _).trans
      (Nat.add_le_add b (ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))))

variable [Fintype H]

def piece (f : H →* G) (U : Finset G) (x : G) : Finset H :=
  univ.filter (fun a => x*f a ∈ U)

lemma double_count (f : H →* G) (U : Finset G) :
    ∑ a : H, kept U (f a) = ∑ x ∈ U, (piece f U x).card := by
  simp only [kept,piece,card_filter]
  rw [sum_comm]

theorem dense (f : H →* G) (low : ∀ a : H, 2*loss U (f a) < U.card) :
    ∃ x : G, Fintype.card H < 2*(piece f U x).card := by
  by_contra! bad
  have big : (∑ _a : H, U.card) < ∑ a : H, 2*kept U (f a) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    have := low a
    have := count U (f a)
    omega
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,double_count,mul_sum] at big
  have small : (∑ x ∈ U, 2*(piece f U x).card) ≤ ∑ _x ∈ U, Fintype.card H :=
    sum_le_sum (fun x _ => bad x)
  rw [sum_const,nsmul_eq_mul,Nat.mul_comm] at small
  exact (Nat.not_lt_of_le small) big

end
end DFA.Reach

/-! Positive choices at prescribed positions. A slot may be left
blank. Neither inverses nor closure are required of its allowed set. -/
namespace DFA.Reach
noncomputable section
open Classical Finset
variable {G : Type} [Group G] {S : ℕ → Set G} {b n m : ℕ} {x y : G}

def Can (S : ℕ → Set G) (b : ℕ) : ℕ → G → Prop
  | 0, z => z=1
  | n+1, z => ∃ u v, Can S b n u ∧ v∈S (b+n) ∧ u*v=z

lemma end_step (h : Can S b n x) (hy : y ∈ S (b+n)) :
    Can S b (n+1) (x*y) := ⟨_,_,h,hy,rfl⟩

lemma can_blank (blank : ∀ t, 1∈S t) (b n : ℕ) : Can S b n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_,_,ih,blank _,one_mul _⟩

lemma extend (blank : ∀ t, 1∈S t) (a : Can S b n x) (le : n≤m) : Can S b m x := by
  induction m,le using Nat.le_induction with
  | base => exact a
  | succ m _ ih => exact ⟨_,_,ih,blank _,mul_one x⟩

lemma splice (a : Can S b n x) (c : Can S (b+n) m y) :
    Can S b (n+m) (x*y) := by
  induction m generalizing y with
  | zero =>
    have eq : y=1 := c
    rwa [Nat.add_zero,eq,mul_one]
  | succ m ih =>
    obtain ⟨u,v,p,hv,rfl⟩ := c
    rw [← Nat.add_assoc,← mul_assoc]
    exact end_step (ih p) (by rwa [← Nat.add_assoc])

lemma start_step (a : x∈S b) (c : Can S (b+1) n y) : Can S b (n+1) (x*y) := by
  have k : Can S b 1 x := ⟨1,x,rfl,a,one_mul _⟩
  rw [Nat.add_comm]
  exact splice k c

def reverseSets (S : ℕ → Set G) (t i : ℕ) : Set G := {x | x⁻¹∈S (t-1-i)}

lemma reverse_back (h : Can (reverseSets S (b+n)) 0 n x) : Can S b n x⁻¹ := by
  induction n generalizing b x with
  | zero =>
    have e : x=1 := h
    rw [e,inv_one]
    rfl
  | succ n ih =>
    obtain ⟨u,v,k,hv,rfl⟩ := h
    rw [mul_inv_rev]
    apply start_step
    · change v⁻¹∈S (b+(n+1)-1-(0+n)) at hv
      rwa [show b+(n+1)-1-(0+n)=b by omega] at hv
    apply ih
    rwa [show b+1+n=b+(n+1) by omega]

theorem realization (h : Can S b n x) :
    ∃ u : ℕ → G, (∀ i<n, u i∈S (b+i)) ∧ ((List.range n).map u).prod=x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 1,by simp,(show x=1 from h).symm⟩
  | succ n ih =>
    obtain ⟨a,t,k,ht,rfl⟩ := h
    obtain ⟨u,ok,val⟩ := ih k
    let v (i : ℕ) := if i=n then t else u i
    have e (i : ℕ) (hi : i<n) : v i=u i := if_neg hi.ne
    refine ⟨v,?_,?_⟩
    · intro i hi
      by_cases l : i=n
      · simpa only [v,l,if_true] using ht
      rw [e i (by omega)]
      exact ok _ (by omega)
    have eq : (List.range n).map v = (List.range n).map u :=
      List.map_congr_left (fun i hi => e i (List.mem_range.mp hi))
    rw [List.range_succ,List.map_append,List.prod_append,eq,val]
    simp [v]

variable [Fintype G]
def front (S : ℕ → Set G) (b n : ℕ) : Finset G := univ.filter (Can S b n)

@[simp] lemma visible : x∈front S b n ↔ Can S b n x :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma growing (blank : ∀ t, 1∈S t) (le : n≤m) :
    front S b n ⊆ front S b m :=
  fun _ hx => visible.mpr (extend blank (visible.mp hx) le)

def layer (S : ℕ → Set G) (b l : ℕ) := {v | ∃ j<l, v∈S (b+j)}

lemma add_one {l : ℕ} (blank : ∀ t, 1∈S t) (hy : y∈layer S (b+n) l) (hx : x∈front S b n) :
    x*y∈front S b (n+l) := by
  obtain ⟨j,lt,h⟩ := hy
  rw [Nat.add_assoc] at h
  exact visible.mpr (extend blank
    (end_step (extend blank (visible.mp hx) (Nat.le_add_right n j)) h) (by omega))

end
end DFA.Reach

/-! A small relative increase suffices. The time bound here uses only
one power of the relative diameter and one of the window length. -/
namespace DFA.Reach
noncomputable section
open Classical Finset Sampling

private lemma double {u : ℕ → ℕ} {d t : ℕ} (pos : 0<d) (inc : Monotone u)
    (fast : ∀ i<d, u (t+i) ≤ d*(u (t+i+1)-u (t+i))) :
    2*u t≤u (t+d) := by
  have steps (i : ℕ) (small : i≤d) : i*u t + d*u t ≤ d*u (t+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : d*u (t+i) ≤ d*u (t+i+1) := Nat.mul_le_mul_left d (inc (Nat.le_succ (t+i)))
      have gain := fast i small
      rw [Nat.mul_sub] at gain
      have early := inc (Nat.le_add_right t i)
      have := ih (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  have a := steps d le_rfl
  rw [← Nat.mul_two,show d*u t*2=d*(2*u t) by ring] at a
  exact Nat.le_of_mul_le_mul_left a pos

theorem slow {u : ℕ → ℕ} {d R : ℕ} (pos : 0<d) (inc : Monotone u)
    (start : 1≤u 0) (bound : u ((R+1)*d) ≤ 2^R) :
    ∃ i < (R+1)*d, d*(u (i+1)-u i)<u i := by
  by_contra! fast
  have growth (s : ℕ) (hs : s≤R+1) : 2^s ≤ u (s*d) := by
    induction s with
    | zero => simpa using start
    | succ s ih =>
      rw [Nat.succ_mul s d,pow_succ']
      apply (Nat.mul_le_mul_left 2 (ih (by omega))).trans
      apply double pos inc
      intro i hi
      apply fast
      have := Nat.mul_le_mul_right d hs
      rw [Nat.succ_mul] at this
      omega
  have rel := (growth _ le_rfl).trans bound
  rw [pow_succ] at rel
  have := Nat.two_pow_pos R
  omega

def span (R d l : ℕ) := (R+1)*(2*d)*l

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  {S : ℕ → Set G} {b R d l : ℕ}

def Covers (f : H →* G) (S : ℕ → Set G) (d l b n : ℕ) :=
  ∀ i, i+l≤n → ∀ a, Cost (layer S (b+i) l) d (f a)

theorem dense_interval (f : H →* G) (hc : Fintype.card G≤2^R)
    (pos : 0<d) (blank : ∀ i, 1∈S i) (ok : Covers f S d l b (span R d l)) :
    ∃ x : G, Fintype.card H < 2*(piece f (front S b (span R d l)) x).card := by
  let u (i : ℕ) := (front S b (i*l)).card
  have inc : Monotone u :=
    fun _ _ a => card_le_card (growing blank (Nat.mul_le_mul_right l a))
  have start : 1≤u 0 := card_pos.mpr ⟨1,visible.mpr (can_blank blank _ _)⟩
  obtain ⟨i,small,gain⟩ := slow (d:=2*d) (R:=R) (by omega) inc start
    ((card_le_univ _).trans hc)
  let t := i*l
  have room : t+l ≤ span R d l := by
    unfold span t
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right l small
  have eq : (i+1)*l=t+l := Nat.succ_mul _ _
  unfold u at gain
  rw [eq,Nat.mul_assoc] at gain
  have tiny (a : H) : 2*loss (front S b t) (f a)<(front S b t).card := by
    apply lt_of_le_of_lt _ gain
    exact Nat.mul_le_mul_left _ (loss_word (growing blank (Nat.le_add_right t l))
      (fun _ hx _ => add_one blank hx) (ok t room a))
  obtain ⟨x,big⟩ := dense f tiny
  refine ⟨x,big.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,growing blank (by omega : t≤span R d l)
    (mem_filter.mp ha).2⟩

end
end DFA.Reach

/-! Two intervals give a two-sided translate of the image. No normality
or injectivity hypothesis is needed. The application to a direct product
can prescribe the first coordinate while holding the second fixed. -/
namespace DFA.Reach
noncomputable section
open Classical Finset Sampling
variable {G H : Type} [Group G] [Group H]
variable {S : ℕ → Set G} {b n l d R : ℕ} {f : H →* G}

lemma Covers.backwards (ok : Covers f S d l b n) :
    Covers f (reverseSets S (b+n)) d l 0 n := by
  intro i hi a
  have rev (z : G) (hz : z∈layer S (b+(n-(i+l))) l) :
      z⁻¹∈layer (reverseSets S (b+n)) (0+i) l := by
    obtain ⟨j,hj,h⟩ := hz
    refine ⟨l-1-j,by omega,?_⟩
    change z⁻¹⁻¹∈S (b+n-1-(0+i+(l-1-j)))
    rw [inv_inv,show b+n-1-(0+i+(l-1-j))=b+(n-(i+l))+j by omega]
    exact h
  obtain ⟨w,e,sz,v⟩ := ok (n-(i+l)) (by omega) a
  refine ⟨w,e,sz,?_⟩
  intro z hz
  rcases v z hz with k|k
  · exact .inr (rev _ k)
  exact .inl (by simpa only [inv_inv] using rev _ k)

variable [Fintype H]
lemma dense_product (A B : Finset H) (left : Fintype.card H<2*A.card)
    (right : Fintype.card H<2*B.card) (t : H) :
    ∃ x∈A, ∃ y∈B, x*y⁻¹=t := by
  let C := B.image (fun b => t*b)
  have equal : C.card=B.card :=
    card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  have pos : 0<(A ∩ C).card := by
    have := card_inter_add_card_union A C
    have := card_le_univ (A ∪ C)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨a,c⟩ := mem_inter.mp hx
  obtain ⟨y,z,rfl⟩ := mem_image.mp c
  exact ⟨_,a,_,z,mul_inv_cancel_right _ _⟩

variable [Fintype G]

def width (R d l : ℕ) := span R d l + span R d l

theorem relative (f : H →* G) (hc : Fintype.card G≤2^R)
    (pos : 0<d) (blank : ∀ i, 1∈S i)
    (ok : Covers f S d l b (width R d l)) :
    ∃ x y : G, ∀ a : H, Can S b (width R d l) (x*f a*y) := by
  let t := span R d l
  have L : Covers f S d l b t :=
    fun i hi => ok _ (hi.trans (Nat.le_add_right t t))
  have T : Covers f S d l (b+t) t := by
    intro i hi a
    rw [Nat.add_assoc]
    exact ok (t+i) (by change t+i+l≤t+t; omega) a
  obtain ⟨x,lx⟩ := dense_interval f hc pos blank L
  have rev : ∀ i, 1∈reverseSets S (b+t+t) i := by
    intro i
    change (1:G)⁻¹∈S _
    rw [inv_one]
    exact blank _
  obtain ⟨y,ly⟩ := dense_interval f hc pos rev T.backwards
  refine ⟨x,y⁻¹,?_⟩
  intro a
  obtain ⟨u,hu,v,hv,rfl⟩ := dense_product _ _ lx ly a
  have p : Can S b t (x*f u) := visible.mp (mem_filter.mp hu).2
  have q : Can S (b+t) t (y*f v)⁻¹ := reverse_back (visible.mp (mem_filter.mp hv).2)
  have h := splice p q
  rwa [map_mul,map_inv,← mul_assoc,show x*f u*(f v)⁻¹*y⁻¹=x*f u*(y*f v)⁻¹ by
    rw [mul_inv_rev,mul_assoc (x*f u)]]

theorem all_values (hc : Fintype.card G≤2^R)
    (pos : 0<d) (blank : ∀ i, 1∈S i)
    (ok : ∀ i, i+l≤width R d l → Diameter (layer S (b+i) l) d) :
    ∀ a : G, Can S b (width R d l) a := by
  have cover : Covers (MonoidHom.id G) S d l b (width R d l) :=
    fun i hi a => ok i hi a
  obtain ⟨x,y,fill⟩ := relative _ hc pos blank cover
  intro a
  simpa only [MonoidHom.id_apply,mul_inv_cancel_left,inv_mul_cancel_right] using
    fill (x⁻¹*(a*y⁻¹))

end
end DFA.Reach

/-! Interface for words in consecutive subgroups. The reachability
proof uses 4*d*l*(R+1) positions. -/
namespace DFA.Sampling
noncomputable section

theorem quick_slots {G : Type} [Group G] [Fintype G] (H : ℕ → Subgroup G)
    (R d l : ℕ) (hd : 0<d) (hc : Fintype.card G≤2^R)
    (mark : ∀ s, Diameter (chunk H s l) d) (b : ℕ) (z : G) :
    ∃ f : ℕ → G, (∀ i<2*Reach.span R d l, f i ∈ H (b+i)) ∧
      ((List.range (2*Reach.span R d l)).map f).prod = z := by
  rw [two_mul]
  apply Reach.realization (S:=fun i => (H i : Set G))
  exact Reach.all_values (S:=fun i => (H i : Set G)) (l:=l) hc hd
    (fun i => (H i).one_mem) (fun i _ => mark (b+i)) z

end
end DFA.Sampling
