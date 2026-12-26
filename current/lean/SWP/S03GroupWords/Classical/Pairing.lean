import SWP.S03GroupWords.Classical.PairingSum

/-! # Determinant invariance from the normalized alternating multilinear form -/

namespace SWP.Pairing
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}
variable {H : Ambient G R d e} {B : R → Prop} {M N : Mat R d} {Δ : Mat R d → R} {f g : Fin n}

def replace (M : Mat R d) (i : Fin d) (x : Vec R d) : Mat R d :=
  fun j => if j = i then x else M j

omit [Field R] in
theorem replace_at (M : Mat R d) (i x) : replace M i x i = x := ite_eq_left rfl
omit [Field R] in
theorem replace_ne (ne : j ≠ i) (M : Mat R d) (x) : replace M i x j = M j :=
  ite_eq_right ne

/-- The determinant specified by its standard defining properties. -/
structure Volume (Δ : Mat R d → R) : Prop where
  congr : ∀ {M N : Mat R d}, (∀ i j, M i j = N i j) → Δ M = Δ N
  identity : Δ (eye R d) = 1
  alternating : ∀ {M : Mat R d} {i j}, i ≠ j → (∀ l, M i l = M j l) → Δ M = 0
  add : ∀ M i (x y : Vec R d),
    Δ (replace M i (fun l => x l+y l)) = Δ (replace M i x)+Δ (replace M i y)
  scale : ∀ M i (s : R) (x : Vec R d), Δ (replace M i (fun l => s*x l)) = s*Δ (replace M i x)

theorem Volume.same (det : Volume Δ) (M : Mat R d) (i) :
    Δ (replace M i (M i)) = Δ M := by
  apply det.congr
  intro k l
  by_cases eq : k = i
  · rw [eq,replace_at]
  · rw [replace_ne eq]

theorem Volume.shear (det : Volume Δ) (M : Mat R d) (ne : i ≠ j) (s : R) :
    Δ (Pairing.shear M i j s) = Δ M := by
  have e : Δ (Pairing.shear M i j s) = Δ (replace M i (fun l => M i l+s*M j l)) := by
    apply det.congr
    intro k l
    by_cases eq : k = i
    · rw [eq,shear_at,replace_at]
    · rw [shear_ne eq,replace_ne eq]
  have zero : Δ (replace M i (M j)) = 0 :=
    det.alternating ne (fun l => by rw [replace_at,replace_ne (Ne.symm ne)])
  rw [e,det.add M i (M i) (fun l => s*M j l),det.scale M i s (M j),zero,
    mul_zero,add_zero,det.same]

theorem Volume.diagonal (det : Volume Δ) (p : Fin d) (eq : ∀ i j, j ≠ p → M i j = unit j i)
    (off : ∀ i, i ≠ p → M i p = 0) : Δ M = M p p := by
  have e : Δ M = Δ (replace (eye R d) p (fun j => M p p * eye R d p j)) := by
    apply det.congr
    intro i j
    by_cases h : i = p
    · rw [h,replace_at,eye_at]
      by_cases b : j = p
      · rw [b,unit_eq,mul_one]
      · rw [eq _ _ b,unit_ne (Ne.symm b),mul_zero]
    · rw [replace_ne h,eye_at]
      by_cases b : j = p
      · rw [b,off _ h,unit_ne h]
      · exact eq _ _ b
  rw [e,det.scale _ _ _ (eye R d p),det.same,det.identity,mul_one]

/-! ## Determinant-one matrices and paired block coordinates -/

/-- The dual equation is Mᵀ y' = y, so it describes the inverse transpose
without choosing a second representation for matrix inverses. -/
structure Blocks (H : Ambient G R d e) (g : Fin n) (M : Mat R d) : Prop where
  first : ∀ u i, (H.act g u).x i = dot (M i) u.x
  second : ∀ u j, dot (col M j) (H.act g u).y = u.y j
  rest : ∀ u i, (H.act g u).rest i = u.rest i

def Special (H : Ambient G R d e) (B : R → Prop) (Δ : Mat R d → R) (g : Fin n) :=
  ∃ M, Blocks H g M ∧ entries B M ∧ Δ M = 1

theorem Blocks.one (H : Ambient G R d e) : Blocks H G.one (eye R d) := by
  refine ⟨fun u i => ((H.one u).x i).trans (unit_dot _ _).symm,?_,fun u => (H.one u).rest⟩
  intro u j
  exact (dot_congr (fun i => eye_at (R:=R) i j) (H.one u).y).trans (unit_dot _ _)

theorem Blocks.identity (p : Blocks H g M) (h : ∀ i j, M i j = unit j i) : g = G.one := by
  apply H.faithful
  intro u
  apply Same.trans _ (H.one u).symm
  refine ⟨fun i => (p.first u i).trans ?_,?_,p.rest u⟩
  · exact (dot_congr (fun j => (h i j).trans (eye_at i j).symm)
      (fun _ => rfl)).trans (unit_dot _ _)
  · intro i
    exact (unit_dot _ _).symm.trans ((dot_congr (fun j => (h j i).symm)
      (fun _ => rfl)).trans (p.second u i))

theorem Blocks.left (p : Blocks H g M) (ne : i ≠ j) (a : Elementary H i j s f) :
    Blocks H (G.mul f g) (shear M i j s) := by
  have eq (u) := (H.mul f g u).trans (a _)
  refine ⟨?_,?_,fun u k => ((eq u).rest k).trans (p.rest u k)⟩
  · intro u l
    exact ((eq u).x l).trans ((move_congr (p.first u) i j s l).trans
      (shear_dot M i j s u.x l).symm)
  · intro u l
    rw [shear_col]
    exact (dot_congr (fun _ => rfl) (eq u).y).trans
      ((dual ne s (col M l) (H.act g u).y).trans (p.second u l))

theorem Special.one (H : Ambient G R d e) (sub : Subfield B) (det : Volume Δ) :
    Special H B Δ G.one :=
  ⟨eye R d,Blocks.one _,entries_eye sub d,det.identity⟩

theorem Special.left (sub : Subfield B) (det : Volume Δ)
    (p : Special H B Δ g) (ne : i ≠ j) (b : B s) (a : Elementary H i j s f) :
    Special H B Δ (G.mul f g) := by
  obtain ⟨M,h,hb,eq⟩ := p
  exact ⟨_,h.left ne a,entries_shear sub hb b i j,(det.shear M ne s).trans eq⟩

/-! ## Induction on elementary products and their inverses -/

theorem block_undo (ne : i ≠ j) (s : R) (u : Space R d e) :
    Same (block i j (-s) (block i j s u)) u := by
  refine ⟨undo ne s u.x,?_,fun _ => rfl⟩
  exact undo (Ne.symm ne) (-s) u.y

theorem Elementary.inverse (ne : i ≠ j) (a : Elementary H i j s f) :
    Elementary H i j (-s) (G.inv f) := by
  intro u
  have eq := (H.mul f (G.inv f) u).trans (a _)
  rw [G.mul_inv] at eq
  exact (block_undo ne s (H.act (G.inv f) u)).symm.trans
    (block_congr i j (-s) (eq.symm.trans (H.one u)))

def Stable (G : FinGroup n) (P : Fin n → Prop) (f : Fin n) :=
  ∀ g, P g → P (G.mul f g)

theorem Stable.mul {P : Fin n → Prop} (a : Stable G P f) (b : Stable G P g) :
    Stable G P (G.mul f g) := by
  intro x h
  rw [G.mul_assoc]
  exact a _ (b _ h)

theorem stabilizer (G : FinGroup n) (P : Fin n → Prop) :
    FiniteSubgroup G (fun f => Stable G P f ∧ Stable G P (G.inv f)) := by
  have one : Stable G P G.one := fun x h => by rw [G.one_mul]; exact h
  refine ⟨⟨one,by rw [inv_one]; exact one⟩,?_,?_⟩
  · rintro x y ⟨a,b⟩ ⟨c,e⟩
    exact ⟨a.mul c,by rw [inv_mul_rev]; exact e.mul b⟩
  · rintro x ⟨a,b⟩
    exact ⟨b,by rw [inv_inv]; exact a⟩

theorem Copy.apply (h : Copy H B g) (sub : Subfield B) {P : Fin n → Prop} (one : P G.one)
    (step : Generators H B (Stable G P)) : P g := by
  have q := h _ (stabilizer G P) (fun i j s f ne b a =>
    ⟨step i j s f ne b a,step i j (-s) _ ne (sub.neg b) (a.inverse ne)⟩)
  have z := q.1 _ one
  rwa [G.mul_one] at z

theorem Copy.special (h : Copy H B g) (sub : Subfield B) (det : Volume Δ) :
    Special H B Δ g :=
  h.apply sub (Special.one H sub det)
    (fun _ _ _ _ ne b a _ p => Special.left sub det p ne b a)

/-! ## Elementary row reduction and reconstruction in the ambient group -/

inductive Reduce (B : R → Prop) (M : Mat R d) : Mat R d → Prop where
  | refl : Reduce B M M
  | add {N : Mat R d} {i j : Fin d} {s : R} (prev : Reduce B M N) (ne : i ≠ j) (b : B s) :
    Reduce B M (shear N i j s)

theorem Reduce.trans {P : Mat R d} (a : Reduce B M N) (b : Reduce B N P) :
    Reduce B M P := by
  induction b with
  | refl => exact a
  | add _ ne x ih => exact ih.add ne x

theorem Reduce.entries (h : Reduce B M N) (sub : Subfield B) (ok : entries B M) :
    entries B N := by
  induction h with
  | refl => exact ok
  | add _ _ b ih => exact entries_shear sub ih b _ _

theorem Reduce.volume (h : Reduce B M N) (det : Volume Δ) : Δ N = Δ M := by
  induction h with
  | refl => rfl
  | add _ ne _ ih => exact (det.shear _ ne _).trans ih

def Solves (M : Mat R d) :=
  ∀ j : Fin d, ∃ y : Vec R d, ∀ i, dot (col M i) y = unit j i

theorem Blocks.solves (h : Blocks H g M) : Solves M := by
  intro j
  let u : Space R d e := ⟨fun _ => 0,unit j,fun _ => 0⟩
  exact ⟨(H.act g u).y,h.second u⟩

theorem Reduce.solves (h : Reduce B M N) (ok : Solves M) : Solves N := by
  induction h with
  | refl => exact ok
  | @add N i j s _ ne _ ih =>
    intro l
    obtain ⟨y,e⟩ := ih l
    exact ⟨move j i (-s) y,fun k => (dual ne s (col N k) y).trans (e k)⟩

theorem Reduce.back (h : Reduce B M N) (avail : Available H B) (act : Blocks H g M)
    (ends : ∀ f, Blocks H f N → Copy H B f) : Copy H B g := by
  induction h with
  | refl => exact ends g act
  | @add N i j s _ ne b ih =>
    apply ih
    intro f p
    obtain ⟨z,a⟩ := avail i j ne s b
    have sub := subgroup H B
    have prod := sub.2.1 _ _ (sub.2.2 _ (generated H B i j s z ne b a))
      (ends _ (p.left ne a))
    rwa [← G.mul_assoc,G.inv_mul,G.one_mul] at prod

/-! ## Choosing and normalizing a pivot by determinant-preserving row additions -/

def Ready (M : Mat R d) (k : Nat) :=
  ∀ j : Fin d, j.val < k → ∀ i, M i j = unit j i

theorem Ready.keep (h : Ready M k) (eq : k ≤ j.val) (i s) :
    Ready (shear M i j s) k := by
  intro l lt u
  by_cases e : u = i
  · have ne : j ≠ l := fun z =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le lt eq) (congrArg Fin.val z)
    rw [e,shear_at,h l lt i,h l lt j,unit_ne ne,mul_zero,add_zero]
  · rw [shear_ne e,h l lt u]

theorem Ready.live [DecidableEq R] (h : Ready M i.val) (solve : Solves M) :
    ∃ j : Fin d, i.val ≤ j.val ∧ M j i ≠ 0 := by
  obtain ⟨y,hy⟩ := solve i
  have one : total (fun u => M u i * y u) = 1 := (hy i).trans (unit_eq i)
  obtain ⟨j,ne⟩ := total_nonzero (f:=fun u => M u i*y u)
    (fun e => zero_ne_one (e.symm.trans one))
  refine ⟨j,Nat.le_of_not_gt ?_,fun e => ne (by rw [e,zero_mul])⟩
  intro lt
  have zero : y j = 0 := (unit_dot y j).symm.trans
    ((dot_congr (fun a => (h j lt a).symm) (fun _ => rfl)).trans
       ((hy j).trans (unit_ne (fun e => Nat.ne_of_lt lt (congrArg Fin.val e)))))
  exact ne (by rw [zero,mul_zero])

theorem Ready.pivot [DecidableEq R] (h : Ready M i.val) (solve : Solves M)
    (sub : Subfield B) :
    ∃ N, Reduce B M N ∧ Ready N i.val ∧ N i i ≠ 0 := by
  by_cases a : M i i = 0
  · obtain ⟨j,le,ne⟩ := h.live solve
    have diff : i ≠ j := fun e => ne (by rw [← e,a])
    exact ⟨_,Reduce.refl.add diff sub.one,h.keep le _ _,
      fun z => ne (by rwa [shear_at,a,zero_add,one_mul] at z)⟩
  · exact ⟨M,.refl,h,a⟩

theorem normalize_scalar (x y : R) (live : y ≠ 0) :
    x + ((-x+1)*y⁻¹)*y = 1 := by
  rw [mul_assoc,inv_mul_cancel₀ live,mul_one,← add_assoc,add_neg_cancel,zero_add]

theorem Ready.normalize [DecidableEq R] (h : Ready M i.val) (solve : Solves M)
    (sub : Subfield B) (ok : entries B M) (gt : i.val < j.val) :
    ∃ N, Reduce B M N ∧ Ready N i.val ∧ N i i = 1 := by
  obtain ⟨L,path,ready,live⟩ := h.pivot solve sub
  have ne : i ≠ j := fun e => Nat.ne_of_lt gt (congrArg Fin.val e)
  have aux : ∃ N, Reduce B L N ∧ Ready N i.val ∧ N j i ≠ 0 := by
    by_cases e : L j i = 0
    · exact ⟨_,Reduce.refl.add (Ne.symm ne) sub.one,ready.keep (Nat.le_refl _) _ _,
        fun z => live (by rwa [shear_at,e,zero_add,one_mul] at z)⟩
    · exact ⟨_,.refl,ready,e⟩
  obtain ⟨N,p,hr,hn⟩ := aux
  have r := path.trans p
  have b := r.entries sub ok
  have c := sub.mul (sub.add (sub.neg (b i i)) sub.one) (sub.inv (b j i) hn)
  exact ⟨_,r.add ne c,hr.keep (Nat.le_of_lt gt) _ _,
    (shear_at _ _ _ _ _).trans (normalize_scalar _ _ hn)⟩

/-! ## Clearing columns and retaining the determinant in the last position -/

theorem clear_scalar (x y : R) (live : y ≠ 0) : x + (-(x*y⁻¹))*y = 0 := by
  rw [neg_mul,mul_assoc,inv_mul_cancel₀ live,mul_one,add_neg_cancel]

theorem Ready.clear_to (h : Ready M i.val) (sub : Subfield B) (ok : entries B M)
    (live : M i i ≠ 0) (le : k ≤ d) :
    ∃ N, Reduce B M N ∧ Ready N i.val ∧ N i i = M i i ∧
      ∀ j : Fin d, j.val < k → j ≠ i → N j i = 0 := by
  induction k with
  | zero => exact ⟨_,.refl,h,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ k ih =>
    obtain ⟨L,path,ready,eq,zero⟩ := ih (Nat.le_of_lt le)
    let j : Fin d := ⟨k,le⟩
    by_cases ne : j = i
    · refine ⟨_,path,ready,eq,fun x lt diff => zero x ?_ diff⟩
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => diff
        ((show x = j from Fin.ext e).trans ne))
    have b := path.entries sub ok
    have yes : L i i ≠ 0 := fun e => live (eq.symm.trans e)
    have c := sub.neg (sub.mul (b j i) (sub.inv (b i i) yes))
    refine ⟨_,path.add ne c,ready.keep (Nat.le_refl _) _ _,
      (shear_ne (Ne.symm ne) _ _ _ _).trans eq,?_⟩
    intro x lt diff
    by_cases e : x = j
    · rw [e,shear_at,clear_scalar _ _ yes]
    · rw [shear_ne e]
      exact zero x (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun h => e (Fin.ext h))) diff

theorem Ready.clear (h : Ready M i.val) (sub : Subfield B) (ok : entries B M)
    (live : M i i ≠ 0) :
    ∃ N, Reduce B M N ∧ Ready N i.val ∧ N i i = M i i ∧ ∀ j, j ≠ i → N j i = 0 := by
  obtain ⟨N,path,hr,eq,zero⟩ := h.clear_to sub ok live (Nat.le_refl d)
  exact ⟨N,path,hr,eq,fun j => zero j j.isLt⟩

theorem Ready.next (h : Ready M i.val) (on : M i i = 1) (off : ∀ j, j ≠ i → M j i = 0) :
    Ready M (i.val+1) := by
  intro j lt u
  by_cases he : j = i
  · rw [he]
    by_cases b : u = i
    · rw [b,on,unit_eq]
    · rw [off u b,unit_ne b]
  · exact h j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => he (Fin.ext e))) u

theorem Ready.advance [DecidableEq R] (h : Ready M i.val) (solve : Solves M)
    (sub : Subfield B) (ok : entries B M) (gt : i.val < j.val) :
    ∃ N, Reduce B M N ∧ Ready N (i.val+1) := by
  obtain ⟨L,path,hr,on⟩ := h.normalize solve sub ok gt
  have live : L i i ≠ 0 := fun e => zero_ne_one (e.symm.trans on)
  obtain ⟨N,p,ready,eq,off⟩ := hr.clear sub (path.entries sub ok) live
  exact ⟨N,path.trans p,ready.next (eq.trans on) off⟩

section
variable [DecidableEq R]

/-! ## Elementary generation of the determinant-one paired matrices -/

theorem reduce_to (sub : Subfield B) (ok : entries B M) (solve : Solves M) (lt : k < d) :
    ∃ N, Reduce B M N ∧ Ready N k := by
  induction k with
  | zero => exact ⟨_,.refl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have prev := Nat.lt_trans (Nat.lt_succ_self _) lt
    obtain ⟨L,path,hr⟩ := ih prev
    let i : Fin d := ⟨k,prev⟩
    let j : Fin d := ⟨k+1,lt⟩
    obtain ⟨N,p,h⟩ := Ready.advance (i:=i) (j:=j) hr (path.solves solve) sub
      (path.entries sub ok) (Nat.lt_succ_self _)
    exact ⟨N,path.trans p,h⟩

theorem eliminate (sub : Subfield B) (det : Volume Δ) (ok : entries B M) (solve : Solves M)
    (one : Δ M = 1) : ∃ N, Reduce B M N ∧ ∀ i j, N i j = unit j i := by
  cases d with
  | zero => exact ⟨_,.refl,fun i => i.elim0⟩
  | succ d =>
    let p := Fin.last d
    obtain ⟨L,path,hr⟩ := reduce_to sub ok solve p.isLt
    obtain ⟨N,a,h,live⟩ := hr.pivot (path.solves solve) sub
    obtain ⟨T,b,r,_,off⟩ := h.clear sub ((path.trans a).entries sub ok) live
    have all := (path.trans a).trans b
    have left (i j : Fin (d+1)) (ne : j ≠ p) : T i j = unit j i :=
      r j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e => ne (Fin.ext e))) i
    have on := (det.diagonal p left off).symm.trans ((all.volume det).trans one)
    exact ⟨T,all,fun i j => r.next on off j j.isLt i⟩

theorem Special.generated (h : Special H B Δ g) (sub : Subfield B)
    (det : Volume Δ) (avail : Available H B) : Copy H B g := by
  obtain ⟨M,act,ok,one⟩ := h
  obtain ⟨N,path,id⟩ := eliminate sub det ok act.solves one
  apply path.back avail act
  intro f hf
  rw [hf.identity id]
  exact (subgroup H B).1

theorem characterization (sub : Subfield B) (det : Volume Δ)
    (avail : Available H B) (g) : Special H B Δ g ↔ Copy H B g :=
  ⟨fun t => t.generated sub det avail,fun h => h.special sub det⟩

end

/-! ## The prime subfield is fixed by the involution -/

def Prime (x : R) := ∀ B, Subfield B → B x

theorem prime (R : Type) [Field R] : Subfield (@Prime R _) :=
  ⟨fun _ h => h.zero,fun _ h => h.one,
    fun x y B h => h.add (x B h) (y B h),
    fun x y B h => h.mul (x B h) (y B h),
    fun x B h => h.neg (x B h),
    fun x ne B h => h.inv (x B h) ne⟩

theorem fixed_subfield {σ : R → R} (law : Fixed σ 1) : Subfield (fun x => σ x = x) := by
  have same {x} (h : σ x = x) : Fixed σ x := ⟨law.add,law.mul,h⟩
  have zero : σ 0 = 0 := by
    apply add_left_cancel (a:=σ 0)
    rw [← law.add,add_zero,add_zero]
  refine ⟨zero,law.fix,fun x y => ?_,fun x y => ?_,
    fun h => (same h).neg.fix,?_⟩
  · rw [law.add,x,y]
  · rw [law.mul,x,y]
  · intro a h live
    apply mul_left_cancel₀ live
    have e := law.mul a a⁻¹
    rw [mul_inv_cancel₀ live,law.fix,h] at e
    exact e.symm.trans (mul_inv_cancel₀ live).symm

theorem fixed_prime {σ : R → R} (law : Fixed σ 1) (x : R) (mem : Prime x) : Fixed σ x :=
  ⟨law.add,law.mul,mem (fun a => σ a = a) (fixed_subfield law)⟩

theorem base_coefficients {σ : R → R} (kind : Kind) (law : kind = .unitary → Fixed σ 1) :
    Coefficients kind σ Prime := by
  intro eq x mem
  have fixed := fixed_prime (law eq) x mem
  exact ⟨fixed,fixed.neg⟩

theorem Perfect.change {C D : Fin n → Prop} (h : Perfect G C)
    (eq : ∀ x, D x ↔ C x) : Perfect G D := by
  obtain ⟨⟨one,mul,inv⟩,gen⟩ := h
  refine ⟨⟨(eq _).mpr one,fun x y a b => (eq _).mpr (mul _ _ ((eq x).mp a) ((eq y).mp b)),
    fun x hx => (eq _).mpr (inv _ ((eq x).mp hx))⟩,?_⟩
  intro U sub comm g hg
  exact gen U sub (fun x y a b => comm x y ((eq x).mpr a) ((eq y).mpr b)) g ((eq g).mp hg)

/-! ## The elementary blocks are invertible linear maps -/

def combine (s : R) (x y : Vec R d) : Vec R d := fun i => s*x i + y i

def mix (s : R) (u v : Space R d e) : Space R d e :=
  ⟨combine s u.x v.x,combine s u.y v.y,combine s u.rest v.rest⟩

def Linear (T : Space R d e → Space R d e) :=
  (∀ u v, Same u v → Same (T u) (T v)) ∧
    ∀ s u v, Same (T (mix s u v)) (mix s (T u) (T v))

def Full (H : Ambient G R d e) :=
  ∀ T U, Linear T → Linear U → (∀ u, Same (U (T u)) u) → (∀ u, Same (T (U u)) u) →
    ∃ g, ∀ u, Same (H.act g u) (T u)

theorem move_linear (i j : Fin d) (s t : R) (x y : Vec R d) (k) :
    move i j s (combine t x y) k = combine t (move i j s x) (move i j s y) k := by
  by_cases h : k = i
  · rw [h,at_row]
    unfold combine
    rw [at_row,at_row,mul_add,mul_add,← mul_assoc s t,mul_comm s t,mul_assoc,add_add_add_comm]
  · rw [away h]
    unfold combine
    rw [away h,away h]

theorem block_linear (i j : Fin d) (s : R) : Linear (block (e:=e) i j s) :=
  ⟨fun _ _ h => block_congr _ _ _ h,fun t u v =>
    ⟨move_linear i j s t u.x v.x,move_linear j i (-s) t u.y v.y,fun _ => rfl⟩⟩

theorem Full.available (full : Full H) (B : R → Prop) : Available H B := by
  intro i j ne s _
  have back (u : Space R d e) : Same (block i j s (block i j (-s) u)) u := by
    have h := block_undo ne (-s) u
    rwa [neg_neg] at h
  exact full _ _ (block_linear i j s) (block_linear i j (-s)) (block_undo ne s) back

section
variable [DecidableEq R] {K : Fin n → Prop} {kind : Kind} {σ : R → R} {D : Vec R e → Vec R e → R}

/-! ## The embedded special linear group is perfect and lies in K -/

/-- The conclusion in every block dimension at least three. A.13 enters
only as the subnormal series with abelian factors down to K. -/
theorem classical (big : 3 ≤ d) (full : Full H) (det : Volume Δ) (rest : Compatible D)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver G K (Isometry H kind σ D)) :
    Perfect G (Special H Prime Δ) ∧ ∀ g, Special H Prime Δ g → K g := by
  have sub := prime R
  have all := full.available Prime
  have eq := characterization sub det all
  obtain ⟨p,inside⟩ := embedded big sub.one all rest (base_coefficients kind law) chain
  exact ⟨p.change eq,fun _ h => inside _ ((eq _).mp h)⟩

/-- Lemma 3.19. The two blocks have the prescribed dimension 64.
The first has determinant one over the prime subfield, and the second
satisfies the inverse-transpose equation. -/
theorem classical_embedding {H : Ambient G R 64 e} {Δ : Mat R 64 → R}
    (full : Full H) (det : Volume Δ) (rest : Compatible D)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver G K (Isometry H kind σ D)) :
    Perfect G (Special H Prime Δ) ∧ ∀ g, Special H Prime Δ g → K g :=
  classical (by decide) full det rest law chain

end

end SWP.Pairing
