import DFA.LocalMoves
import Mathlib.Data.Nat.Log

/-!
# Unchanged fibers, progress, and a common return word
-/

/-! Counting unchanged fibers by counting singleton outputs. -/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {S D C : Finset E} {A : Finset Word}
  {x y : E} {u v : Word}

def out (t : Table E) (S : Finset E) (u : Word) := S.image fun x => run t x u

lemma mem_out : y ∈ out t S u ↔ ∃ x ∈ S, run t x u = y := mem_image

lemma belongs (t : Table E) (u : Word) (h : x ∈ S) : run t x u ∈ out t S u :=
  mem_out.mpr ⟨x,h,rfl⟩

@[simp] lemma out_nil (t : Table E) (S : Finset E) : out t S [] = S := by
  ext x
  simp [mem_out]

@[simp] lemma out_append (t : Table E) (S : Finset E) (u v : Word) :
    out t S (u++v) = out t (out t S u) v := by
  unfold out
  rw [Finset.image_image]
  simp only [run_append,Function.comp_def]

lemma out_mono (t : Table E) (u : Word) (h : S ⊆ C) : out t S u ⊆ out t C u :=
  Finset.image_mono _ h

lemma out_card (t : Table E) (S : Finset E) (u : Word) : (out t S u).card ≤ S.card :=
  card_image_le

lemma out_ne (t : Table E) (u : Word) (h : S.Nonempty) : (out t S u).Nonempty :=
  h.image _

lemma Core.into (h : Core t A C) (b : Built (acts A) u) : out t C u ⊆ C :=
  Finset.image_subset_iff.mpr fun _ hx => h.keep b hx

lemma out_cat_le (t : Table E) (S : Finset E) (u v : Word) :
    (out t S (u++v)).card ≤ (out t S u).card := by
  rw [out_append]
  exact out_card _ _ _

lemma out_pre_le (h : out t S u ⊆ S) (v : Word) :
    out t S (u++v) ⊆ out t S v := by
  rw [out_append]
  exact out_mono _ _ h

def pre (t : Table E) (S : Finset E) (u : Word) (z : E) :=
  S.filter (fun a => run t a u = z)

def singles (t : Table E) (S : Finset E) (u : Word) :=
  (out t S u).filter (fun y => (pre t S u y).card = 1)

lemma mem_pre : x ∈ pre t S u y ↔ x ∈ S ∧ run t x u = y := mem_filter

lemma mem_singles (h : y ∈ singles t S u) :
    ∃ x ∈ S, run t x u = y ∧ ∀ z ∈ S, run t z u = y → z = x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp h).2
  have k := mem_pre.mp (show x ∈ pre t S u y by rw [hx]; simp)
  refine ⟨x,k.1,k.2,?_⟩
  intro z hz eq
  have h' : z ∈ pre t S u y := mem_pre.mpr ⟨hz,eq⟩
  rw [hx] at h'
  exact mem_singleton.mp h'

lemma singles_count (t : Table E) (S : Finset E) (u : Word) :
    2*(out t S u).card ≤ S.card + (singles t S u).card := by
  let O := out t S u
  let n := fun y => (pre t S u y).card
  have sum_n : S.card = ∑ y ∈ O, n y :=
    Finset.card_eq_sum_card_image (fun x => run t x u) S
  have small : (singles t S u).card = ∑ y ∈ O, if n y = 1 then 1 else 0 :=
    Finset.card_filter _ _
  have bound (y : E) (hy : y ∈ O) : 2 ≤ n y + (if n y = 1 then 1 else 0) := by
    obtain ⟨x,hx,e⟩ := mem_out.mp hy
    have pos : 0 < n y := Finset.card_pos.mpr ⟨x,mem_pre.mpr ⟨hx,e⟩⟩
    split <;> omega
  calc
    _ = ∑ _y ∈ O, 2 := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    _ ≤ ∑ y ∈ O, (n y + (if n y = 1 then 1 else 0)) := sum_le_sum bound
    _ = _ := by rw [sum_add_distrib,← sum_n,← small]

/-- If too many points are omitted by possible left factors, some
    available left factor decreases the current image size. -/
lemma lonely_omission (sub : D ⊆ S)
    (big : 2*S.card < D.card + 2*(out t S u).card) :
    ∃ x ∈ D, ∀ z ∈ S, run t z u = run t x u → z = x := by
  have count := singles_count t S u
  have miss := card_sdiff_add_card_eq_card sub
  have ub := out_card t (S \ D) u
  have lt : (out t (S \ D) u).card < (singles t S u).card := by omega
  obtain ⟨y,hy,no⟩ := exists_mem_not_mem_of_card_lt_card lt
  obtain ⟨x,hx,e,uniq⟩ := mem_singles hy
  refine ⟨x,?_,fun z hz ez => uniq z hz (ez.trans e)⟩
  by_contra nd
  exact no (mem_out.mpr ⟨x,mem_sdiff.mpr ⟨hx,nd⟩,e⟩)

lemma lose_single {w : Word} (keep : out t S w ⊆ S)
    (hx : x ∈ S) (miss : x ∉ out t S w)
    (sole : ∀ z ∈ S, run t z u = run t x u → z = x) :
    (out t S (w++u)).card < (out t S u).card := by
  apply Finset.card_lt_card
  refine ⟨out_pre_le keep _,?_⟩
  intro rev
  have hy := rev (belongs t u hx)
  rw [out_append] at hy
  obtain ⟨z,hz,e⟩ := mem_out.mp hy
  exact miss ((sole z (keep hz) e) ▸ hz)

/-- Hitting an old target once is an exact count on its old fiber. -/
lemma one_hit (same : (out t S (u++v)).card = S.card)
    (hy : y ∈ out t S (u++v)) :
    hits t S (fun z => run t z v = y) u = 1 := by
  let g := fun a => run t a (u++v)
  have inj : Set.InjOn g ↑S := Finset.card_image_iff.mp same
  have e : hits t S (fun z => run t z v = y) u =
      ∑ z ∈ out t S (u++v), bit (z=y) := by
    unfold out
    rw [Finset.sum_image inj]
    simp only [hits,g,run_append]
  rw [e]
  have unit : ((out t S (u++v)).filter (fun z => z=y)) = {y} := by
    ext z
    simp only [mem_filter,mem_singleton]
    exact ⟨fun a => a.2,fun h => ⟨h.symm ▸ hy,h⟩⟩
  rw [sum_bits _ (fun z => z=y),unit,card_singleton,Nat.cast_one]

end
end DFA

/-!
For current word Z the moves are all fZ. On each closed C they map
CZ into itself. Once they act onto CZ they keep doing so.
-/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {A F G : Finset Word}
  {S C : Finset E} {Z Y w : Word}

def blocks (F : Finset Word) (Z : Word) : Finset Word := F.image fun f => f++Z

lemma mem_blocks : w ∈ blocks F Z ↔ ∃ f ∈ F, f++Z = w := mem_image

lemma block {f : Word} (hf : f ∈ F) (Z : Word) : f++Z ∈ blocks F Z :=
  mem_blocks.mpr ⟨f,hf,rfl⟩

lemma block_short {l : ℕ} (sh : Short F l) (Z : Word) :
    Short (blocks F Z) (l + Z.length) := by
  intro w hw
  obtain ⟨f,hf,rfl⟩ := mem_blocks.mp hw
  rw [List.length_append]
  exact Nat.add_le_add_right (sh f hf) _

lemma Built.change (h : Built (acts G) w) (b : ∀ u ∈ G, Built (acts A) u) :
    Built (acts A) w := by
  induction h with
  | nil => exact .nil
  | letter hu => exact b _ hu
  | cat _ _ l r => exact .cat l r

lemma Built.over {U : List Word} (h : Over G U) : Built (acts G) U.flatten :=
  .flatten (fun _ hu => .letter (h _ hu))

def Stays (t : Table E) (G : Finset Word) (S : Finset E) :=
  ∀ w ∈ G, out t S w ⊆ S

def Onto (t : Table E) (G : Finset Word) (S : Finset E) :=
  ∀ w ∈ G, out t S w = S

lemma Stays.all (h : Stays t G S) (b : Built (acts G) w) : out t S w ⊆ S := by
  induction b with
  | nil => rw [out_nil]
  | letter hw => exact h _ hw
  | cat _ _ l r => exact (out_pre_le l _).trans r

lemma Onto.all (h : Onto t G S) (b : Built (acts G) w) : out t S w = S := by
  induction b with
  | nil => rw [out_nil]
  | letter hw => exact h _ hw
  | cat _ _ l r => rw [out_append,l,r]

lemma Tests.stays (h : Tests E A F) (hc : Core t A C) {Z : Word} (bz : Built (acts A) Z) :
    Stays t (blocks F Z) (out t C Z) := by
  intro w hw
  obtain ⟨f,hf,rfl⟩ := mem_blocks.mp hw
  rw [out_append]
  exact out_mono _ _ (Subset.trans (out_mono _ _ (hc.into bz)) (hc.into (h.built _ hf)))

def Follows (F : Finset Word) (Z Y : Word) : Prop :=
  ∃ w, Y = Z++w ∧ Built (acts (blocks F Z)) w

def Stable (t : Table E) (F : Finset Word) (C : Finset E) (Z : Word) :=
  Onto t (blocks F Z) (out t C Z)

lemma Follows.built (e : Follows F Z Y) (tests : Tests E A F) (bz : Built (acts A) Z) :
    Built (acts A) Y := by
  obtain ⟨w,rfl,b⟩ := e
  refine .cat bz (b.change ?_)
  intro v hv
  obtain ⟨f,hf,rfl⟩ := mem_blocks.mp hv
  exact .cat (tests.built _ hf) bz

lemma Follows.shrink (e : Follows F Z Y) (t : Table E) (C : Finset E) :
    (out t C Y).card ≤ (out t C Z).card := by
  obtain ⟨w,rfl,_⟩ := e
  exact out_cat_le _ _ _ _

lemma Stable.persists (h : Stable t F C Z) (e : Follows F Z Y) :
    Stable t F C Y := by
  obtain ⟨w,rfl,b⟩ := e
  have eq := Onto.all h b
  intro v hv
  obtain ⟨f,hf,rfl⟩ := mem_blocks.mp hv
  rw [out_append t C Z w,eq, ← List.append_assoc, out_append t _ (f++Z) w,
      h _ (block hf Z),eq]

def FitsAll (t : Table E) (G : Finset Word) (I : Finset E) :=
  ∀ g ∈ G, (out t I g).card = I.card

lemma FitsAll.onto (h : FitsAll t G S) (stays : Stays t G S) : Onto t G S :=
  fun g hg => eq_of_subset_of_card_le (stays g hg) (h g hg).ge

def omitted (t : Table E) (S : Finset E) (G : Finset Word) :=
  S.filter fun x => ∃ g ∈ G, x ∉ out t S g

lemma omitted_sub (t : Table E) (S : Finset E) (G : Finset Word) :
    omitted t S G ⊆ S := filter_subset _ _

lemma covered {x : E} (hx : x ∈ S) (no : x ∉ omitted t S G) :
    ∀ g ∈ G, x ∈ out t S g := by
  intro g hg
  by_contra miss
  exact no (mem_filter.mpr ⟨hx,g,hg,miss⟩)

end
end DFA

/-!
Append on arbitrary subsets until one prefix admits all actions injectively.
Prepend on invariant subsets until at least half the omissions are paid for.
-/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} [Fintype E] {G : Finset Word} {k m : ℕ}

def batch (k m : ℕ) := (k+1)*(m*(k*k*2+k+1))

theorem append_tests (he : Fintype.card E ≤ k) (ne : G.Nonempty) (sz : G.card ≤ m) :
    ∃ U : List Word, U.length = batch k m ∧ Over G U ∧
    ∀ (t : Table E) (S : Finset E), ∃ u v, U = u++v ∧ FitsAll t G (out t S u.flatten) := by
  let pos := fun (i : Table E × Finset E) (u : List Word) => out i.1 i.2 u.flatten
  let val := fun i u => (pos i u).card
  let ok := fun i u => FitsAll i.1 G (pos i u)
  have fit := (Fits.tables he).prod (Fits.set he)
  have dec (i : Table E × Finset E) (_ : i ∈ (univ : Finset _)) (u w : List Word)
      (_ : Over G u) (_ : Over G w) : val i (u++w) ≤ val i u := by
    simp only [val,pos,List.flatten_append]
    exact out_cat_le _ _ _ _
  have prog (i : Table E × Finset E) (_ : i ∈ (univ : Finset _)) (u : List Word)
      (_ : Over G u) (no : ¬ok i u) : ∃ g ∈ G, val i (u++[g]) < val i u := by
    by_contra all
    apply no
    intro g hg
    refine Nat.le_antisymm (out_card _ _ _) (le_of_not_gt ?_)
    intro h
    apply all
    refine ⟨g,hg,?_⟩
    simp only [val,pos,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,out_append]
    exact h
  obtain ⟨U,len,hu,hit⟩ := descent G ne sz _ fit.all val ok
    (fun i _ => upper_card he _) dec prog
  exact ⟨U,len,hu,fun t S => hit (t,S) (mem_univ _)⟩

def paid (t : Table E) (S : Finset E) (G : Finset Word) (w : Word) : Prop :=
  (omitted t S G).card + 2*(out t S w).card ≤ 2*S.card

omit [Fintype E] in
lemma pay_step {t : Table E} {S : Finset E} {w : Word}
    (h : Stays t G S) (no : ¬ paid t S G w) :
    ∃ g ∈ G, (out t S (g++w)).card < (out t S w).card := by
  obtain ⟨x,hx,sole⟩ := lonely_omission (omitted_sub t S G) (lt_of_not_ge no)
  obtain ⟨hs,g,hg,miss⟩ := mem_filter.mp hx
  exact ⟨g,hg,lose_single (h g hg) hs miss sole⟩

omit [Fintype E] in
lemma prepend_bound {t : Table E} {S : Finset E} {u w : List Word}
    (h : Stays t G S) (hw : Over G w) :
    (out t S (u++w).reverse.flatten).card ≤ (out t S u.reverse.flatten).card := by
  have b := Built.over (G:=G) (U:=w.reverse) (by simpa [Over] using hw)
  rw [List.reverse_append,List.flatten_append]
  exact card_le_card (out_pre_le (h.all b) _)

theorem prepend_tests (he : Fintype.card E ≤ k) (ne : G.Nonempty) (sz : G.card ≤ m) :
    ∃ V : List Word, V.length = batch k m ∧ Over G V ∧
    ∀ (t : Table E) (S : Finset E), Stays t G S → paid t S G V.flatten := by
  let all := (univ : Finset (Table E × Finset E)).filter fun i => Stays i.1 G i.2
  let val := fun (i : Table E × Finset E) (u : List Word) =>
    (out i.1 i.2 u.reverse.flatten).card
  let ok := fun (i : Table E × Finset E) (u : List Word) => paid i.1 i.2 G u.reverse.flatten
  have fit := (Fits.tables he).prod (Fits.set he)
  have size : all.card ≤ 2^(k*k*2+k) :=
    (card_le_card (filter_subset _ _)).trans fit.all
  have dec (i : Table E × Finset E) (hi : i ∈ all) (u w : List Word)
      (_ : Over G u) (hw : Over G w) : val i (u++w) ≤ val i u :=
    prepend_bound (mem_filter.mp hi).2 hw
  have prog (i : Table E × Finset E) (hi : i ∈ all) (u : List Word)
      (_ : Over G u) (no : ¬ok i u) : ∃ g ∈ G, val i (u++[g]) < val i u := by
    obtain ⟨g,hg,less⟩ := pay_step (mem_filter.mp hi).2 no
    refine ⟨g,hg,?_⟩
    simp only [val,List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatten_cons]
    exact less
  obtain ⟨V,len,hv,hit⟩ := descent G ne sz _ size val ok
    (fun i _ => upper_card he _) dec prog
  refine ⟨V.reverse,by rw [List.length_reverse,len]; rfl,by simpa [Over] using hv,?_⟩
  intro t S h
  obtain ⟨u,r,rfl,p⟩ := hit (t,S) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have le := prepend_bound (u:=u) h hv.right
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _) p

end
end DFA

/-! The joint append and prepend procedure, including expansion lengths. -/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {G : Finset Word} {k m l : ℕ} {U V : List Word} {w : Word}

def prefixes (G : Finset Word) (U : List Word) : Finset Word :=
  ((range (U.length+1)) ×ˢ G).image fun p => (U.take p.1).flatten ++ p.2

lemma prefixes_mem (h : w ∈ prefixes G U) :
    ∃ u v : List Word, U = u++v ∧ ∃ g ∈ G, u.flatten++g = w := by
  obtain ⟨⟨i,g⟩,hg,e⟩ := mem_image.mp h
  exact ⟨U.take i,U.drop i,(List.take_append_drop _ _).symm,g,(mem_product.mp hg).2,e⟩

lemma in_prefixes {u v : List Word} (e : U = u++v) {g : Word} (h : g ∈ G) :
    u.flatten++g ∈ prefixes G U := by
  rw [e]
  refine mem_image.mpr ⟨(u.length,g),mem_product.mpr ⟨mem_range.mpr ?_,h⟩,?_⟩
  · rw [List.length_append]; omega
  · simp

lemma prefixes_size (U : List Word) (sz : G.card ≤ m) :
    (prefixes G U).card ≤ (U.length+1)*m := by
  apply le_trans card_image_le
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ sz

lemma prefixes_ne (U : List Word) (ne : G.Nonempty) :
    (prefixes G U).Nonempty := by
  obtain ⟨g,hg⟩ := ne
  exact ⟨_,in_prefixes (List.nil_append U).symm hg⟩

lemma prefix_built (h : Over G U) (hw : w ∈ prefixes G U) : Built (acts G) w := by
  obtain ⟨u,v,rfl,g,hg,rfl⟩ := prefixes_mem hw
  exact .cat (.over h.left) (.letter hg)

lemma Over.short (h : Over G U) (sh : Short G l) :
    U.flatten.length ≤ U.length*l := flatten_length_le fun _ hu => sh _ (h _ hu)

lemma prefixes_short (h : Over G U) (sh : Short G l) :
    Short (prefixes G U) ((U.length+1)*l) := by
  intro w hw
  obtain ⟨u,v,rfl,g,hg,rfl⟩ := prefixes_mem hw
  rw [List.length_append,List.length_append,Nat.succ_mul]
  exact Nat.add_le_add ((h.left.short sh).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) (sh g hg)

def multiplier (k m : ℕ) :=
  batch k m + batch k ((batch k m+1)*m) * (batch k m+1)

/-- The exceptional set D is bounded by twice the lost size. -/
def Gain (t : Table E) (G : Finset Word) (S : Finset E) (w : Word) :=
  ∃ I D : Finset E, I ⊆ S ∧ (out t S w).card ≤ I.card ∧ FitsAll t G I ∧
    D.card + 2*(out t S w).card ≤ 2*S.card ∧
    ∀ z ∈ S, z ∉ D → ∀ g ∈ G, z ∈ out t I g

lemma joint {t : Table E} {S : Finset E} {u v : List Word}
    (h : Stays t G S) (hu : Over G U) (e : U = u++v) (inj : FitsAll t G (out t S u.flatten))
    (pay : paid t S (prefixes G U) V.flatten) :
    Gain t G S (U.flatten++V.flatten) := by
  have l : out t S u.flatten ⊆ S :=
    h.all (.over (show Over G (u++v) from e ▸ hu).left)
  have r : (out t S (U.flatten++V.flatten)).card ≤ (out t S u.flatten).card := by
    rw [e,List.flatten_append,List.append_assoc]
    exact out_cat_le _ _ _ _
  have small := card_le_card (out_pre_le (h.all (.over hu)) V.flatten)
  refine ⟨out t S u.flatten,omitted t S (prefixes G U),l,r,inj,
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _).trans pay,?_⟩
  intro z hz good g hg
  have ex := covered hz good _ (in_prefixes e hg)
  rw [out_append] at ex
  exact ex

variable [Fintype E]

theorem common_gain (he : Fintype.card E ≤ k) (ne : G.Nonempty)
    (sz : G.card ≤ m) (sh : Short G l) :
    ∃ w : Word, Built (acts G) w ∧ w.length ≤ multiplier k m*l ∧
      ∀ (t : Table E) (S : Finset E), Stays t G S → Gain t G S w := by
  obtain ⟨U,ulen,hu,inj⟩ := append_tests he ne sz
  have sz' := prefixes_size U sz
  rw [ulen] at sz'
  obtain ⟨V,vlen,hv,pay⟩ := prepend_tests he (prefixes_ne U ne) sz'
  have b : Built (acts G) V.flatten := (Built.over hv).change fun _ => prefix_built hu
  refine ⟨U.flatten++V.flatten,.cat (.over hu) b,?_,?_⟩
  · have lu := hu.short sh
    have lv := hv.short (prefixes_short hu sh)
    rw [ulen] at lu
    rw [ulen,vlen,← Nat.mul_assoc] at lv
    rw [List.length_append,multiplier,Nat.add_mul]
    exact Nat.add_le_add lu lv
  · intro t S h
    obtain ⟨u,v,e,a⟩ := inj t S
    exact joint h hu e a (pay t S fun _ hw => h.all (prefix_built hu hw))

end
end DFA

/-!
A two-step alternative. Either the rank contracts, or a single unchanged
fiber forces equality of two sizes and hence stability on this component.
-/
namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {A F : Finset Word} {Z Y X w : Word}
  {S C D H : Finset E} {k m l : ℕ}

def Record (t : Table E) (F : Finset Word) (C : Finset E) (Z Y : Word) :=
  ∃ I D : Finset E, I ⊆ out t C Z ∧ (out t C Y).card ≤ I.card ∧ FitsAll t (blocks F Z) I ∧
    D.card + 2*(out t C Y).card ≤ 2*(out t C Z).card ∧
    ∀ z ∈ out t C Z, z ∉ D → ∀ f ∈ F, hits t I (fun a => run t a Z = z) f = 1

structure Stage (E : Type) (A F : Finset Word) (Z Y : Word) : Prop where
  before : Built (acts A) Z
  follows : Follows F Z Y
  info : ∀ (t : Table E) (C : Finset E), Core t A C → Record t F C Z Y

lemma to_record (g : Gain t (blocks F Z) (out t C Z) w) : Record t F C Z (Z++w) := by
  obtain ⟨I,D,sub,le,all,small,good⟩ := g
  unfold Record
  rw [out_append]
  refine ⟨I,D,sub,le,all,small,?_⟩
  intro z hz gd f hf
  exact one_hit (all _ (block hf Z)) (good _ hz gd _ (block hf Z))

theorem take_step [Fintype E] (he : Fintype.card E ≤ k) (tests : Tests E A F)
    (sz : F.card ≤ m) (sh : Short F l) (bz : Built (acts A) Z) :
    ∃ Y : Word, Stage E A F Z Y ∧ l + Y.length ≤ (multiplier k m+1)*(l+Z.length) := by
  have ne : (blocks F Z).Nonempty := tests.ne.image _
  have le : (blocks F Z).card ≤ m := le_trans card_image_le sz
  obtain ⟨w,b,len,gain⟩ := common_gain he ne le (block_short sh Z)
  refine ⟨Z++w,⟨bz,⟨w,rfl,b⟩,fun t C hc => to_record (gain t _ (tests.stays hc bz))⟩,?_⟩
  rw [List.length_append,Nat.succ_mul]
  omega

/-- A point in the new image coming from one old point, avoiding the two
    exceptional sets. The hypothesis uses just the first and last sizes. -/
lemma shared_single (old : D.card + 2*(out t S w).card ≤ 2*S.card)
    {n : ℕ} (new : H.card + 2*n ≤ 2*(out t S w).card)
    (le : n ≤ (out t S w).card) (slow : 3*S.card < 4*n) :
    ∃ x ∈ S, x ∉ D ∧ run t x w ∈ out t S w ∧ run t x w ∉ H ∧
      ∀ z ∈ S, run t z w = run t x w → z = x := by
  have count := singles_count t S w
  have ub := (card_union_le (out t D w) H).trans (Nat.add_le_add_right (out_card t D w) _)
  have lt : (out t D w ∪ H).card < (singles t S w).card := by omega
  obtain ⟨y,hy,no⟩ := exists_mem_not_mem_of_card_lt_card lt
  obtain ⟨x,hx,rfl,uniq⟩ := mem_singles hy
  exact ⟨x,hx,fun h => no (mem_union.mpr (.inl (belongs _ _ h))),
    belongs _ _ hx,fun h => no (mem_union.mpr (.inr h)),uniq⟩

lemma same_fiber {x : E} {J : Finset E} {f : Word}
    (uniq : ∀ z ∈ out t C Z, run t z w = run t x w → z = x)
    (into : out t J f ⊆ C) :
    hits t J (fun a => run t a Z = x) f =
      hits t J (fun a => run t a (Z++w) = run t x w) f := by
  apply Finset.sum_congr rfl
  intro j hj
  simp only [run_append]
  have member : run t (run t j f) Z ∈ out t C Z := belongs t Z (into (belongs _ _ hj))
  exact congrArg bit (propext ⟨fun h => congrArg (fun v => run t v w) h,uniq _ member⟩)

lemma stabilize (tests : Tests E A F) (hc : Core t A C)
    (s : Stage E A F Z Y) (s' : Stage E A F Y X)
    (slow : 3*(out t C Z).card < 4*(out t C X).card) : Stable t F C Y := by
  obtain ⟨w,rfl,b⟩ := s.follows
  obtain ⟨I,D,sub,larger,_,d,good⟩ := s.info t C hc
  obtain ⟨J,H,sub',_,inj,h,good'⟩ := s'.info t C hc
  have iz := sub.trans (hc.into s.before)
  have jz := sub'.trans (hc.into s'.before)
  have drop := s'.follows.shrink t C
  rw [out_append] at d h drop good'
  obtain ⟨x,hx,gd,hy,gh,uniq⟩ := shared_single d h drop slow
  have eq : I.card = J.card := by
    apply tests.compare t C hc I J iz jz (fun a => run t a Z = x)
    intro f hf
    refine ⟨good x hx gd f hf,?_⟩
    have into := (out_mono t f jz).trans (hc.into (tests.built _ hf))
    rw [same_fiber uniq into]
    exact good' _ hy gh f hf
  have full : J = out t C (Z++w) := eq_of_subset_of_card_le sub' (by omega)
  rw [full] at inj
  exact inj.onto (tests.stays hc s'.before)

end
end DFA

/-! After six stages the rank halves unless the action is already
    stable. A logarithmic number of groups of six suffices. -/
namespace DFA
open Finset
open Classical

variable {E : Type} [Fintype E] {A F : Finset Word} {k m l r : ℕ}
  {Z : Word}

def stepCost (k m : ℕ) := multiplier k m+1
def roundCost (k m : ℕ) := (stepCost k m ^ 2)^3
def totalCost (k m r : ℕ) := roundCost k m ^ (r+1)

theorem advance_twice (he : Fintype.card E ≤ k) (tests : Tests E A F)
    (sz : F.card ≤ m) (sh : Short F l) (bz : Built (acts A) Z) :
    ∃ X : Word, Built (acts A) X ∧ l+X.length ≤ (stepCost k m)^2*(l+Z.length) ∧
      ∀ (t : Table E) (C : Finset E), Core t A C → ¬Stable t F C X →
        ¬Stable t F C Z ∧ 4*(out t C X).card ≤ 3*(out t C Z).card := by
  obtain ⟨Y,s,h⟩ := take_step he tests sz sh bz
  obtain ⟨X,s',h'⟩ := take_step he tests sz sh (s.follows.built tests bz)
  refine ⟨X,s'.follows.built tests s'.before,?_,?_⟩
  · rw [sq,mul_assoc]
    exact h'.trans (Nat.mul_le_mul_left _ h)
  · intro t C hc no
    have fail : ¬ Stable t F C Y := fun hy => no (hy.persists s'.follows)
    exact ⟨fun hz => fail (hz.persists s.follows),
      le_of_not_gt fun slow => fail (stabilize tests hc s s' slow)⟩

theorem advance_six (he : Fintype.card E ≤ k) (tests : Tests E A F)
    (sz : F.card ≤ m) (sh : Short F l) (bz : Built (acts A) Z) :
    ∃ X : Word, Built (acts A) X ∧ l+X.length ≤ roundCost k m*(l+Z.length) ∧
      ∀ (t : Table E) (C : Finset E), Core t A C → ¬Stable t F C X →
        ¬Stable t F C Z ∧ 2*(out t C X).card ≤ (out t C Z).card := by
  obtain ⟨U,b₁,l₁,a⟩ := advance_twice he tests sz sh bz
  obtain ⟨V,b₂,l₂,b⟩ := advance_twice he tests sz sh b₁
  obtain ⟨X,b₃,l₃,c⟩ := advance_twice he tests sz sh b₂
  refine ⟨X,b₃,?_,?_⟩
  · let M := stepCost k m ^ 2
    have len := l₃.trans (Nat.mul_le_mul_left M (l₂.trans (Nat.mul_le_mul_left M l₁)))
    apply len.trans
    change M * (M * (M * _)) ≤ M^3 * _
    rw [show M^3=M*(M*M) by ring, mul_assoc, mul_assoc]
  · intro t C hc no
    obtain ⟨nv,g⟩ := c t C hc no
    obtain ⟨nu,f⟩ := b t C hc nv
    obtain ⟨nz,e⟩ := a t C hc nu
    exact ⟨nz,by omega⟩

theorem stable_word (he : Fintype.card E ≤ k) (tests : Tests E A F)
    (sz : F.card ≤ m) (sh : Short F l) (hr : k ≤ 2^r) :
    ∃ Z : Word, Built (acts A) Z ∧ l+Z.length ≤ totalCost k m r * l ∧
      ∀ (t : Table E) (C : Finset E), Core t A C → Stable t F C Z := by
  have ih (i : ℕ) : ∃ W : Word, Built (acts A) W ∧ l+W.length ≤ roundCost k m ^ i * l ∧
      ∀ (t : Table E) (C : Finset E), Core t A C → ¬Stable t F C W →
        2^i * (out t C W).card ≤ k := by
    induction i with
    | zero =>
      refine ⟨[],.nil,by simp,?_⟩
      intro t C _ _
      simpa using upper_card he C
    | succ i ih =>
      obtain ⟨Y,by',len,rank⟩ := ih
      obtain ⟨X,bx,bnd,contr⟩ := advance_six he tests sz sh by'
      refine ⟨X,bx,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact bnd.trans (Nat.mul_le_mul_left _ len)
      · intro t C hc no
        obtain ⟨ny,drop⟩ := contr t C hc no
        rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ drop).trans (rank t C hc ny)
  obtain ⟨Z,bz,bnd,rank⟩ := ih (r+1)
  refine ⟨Z,bz,bnd,?_⟩
  intro t C hc
  by_contra no
  have cap := rank t C hc no
  have p := (out_ne t Z hc.ne).card_pos
  have a : 2^(r+1) ≤ k := (Nat.le_mul_of_pos_right _ p).trans cap
  have pos : 0 < 2^r := Nat.pow_pos (by decide)
  rw [pow_succ] at a
  omega

end DFA

/-!
Return to the original binary tables. A finite self-map of a set is a
permutation exactly when it acts onto that set. The same W must work
on all the tables and for each of the three indicated words.
-/
namespace DFA
noncomputable section
open Finset
open Classical

def Regularizes {E : Type} [Fintype E] (t : Table E) (W : Word) :=
  Onto t (marks W) (out t univ W)

def Universal (k : ℕ) (W : Word) :=
  ∀ (E : Type) [Fintype E], Fintype.card E ≤ k → ∀ t : Table E, Regularizes t W

variable {E D : Type} [Fintype E] [Fintype D] {t : Table E} {A F : Finset Word}
  {T Z W w : Word} {k r : ℕ}

omit [Fintype E] in
lemma mark_extend (ma : Marks (acts F) T) :
    marks (T++Z) ⊆ blocks F Z := by
  intro v hv
  rcases mem_marks.mp hv with rfl|⟨a,rfl⟩
  · exact block (F:=F) ma.1 Z
  · exact block (F:=F) (ma.2 a) Z

lemma ends_in (t : Table E) (S : Finset E) (h : w ∈ marks W) :
    out t S w ⊆ out t univ W := by
  rcases mem_marks.mp h with rfl|⟨a,rfl⟩
  · exact out_mono _ _ (subset_univ _)
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_out.mp hy
    exact belongs t W (mem_univ (t a x))

lemma assemble (ma : Marks (acts F) T) (into : ∀ x, Inside t A (run t x T))
    (stable : ∀ C, Core t A C → Stable t F C Z) :
    Regularizes t (T++Z) := by
  intro w hw
  have fix (C) (hc : Core t A C) (v) (hv : v ∈ marks (T++Z)) :
      out t (out t C Z) v = out t C Z :=
    stable _ hc v (mark_extend ma hv)
  apply Finset.Subset.antisymm (ends_in _ _ hw)
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_out.mp hy
  obtain ⟨C,hc,hx⟩ := into x
  have sub : out t C Z ⊆ out t univ (T++Z) := by
    have h := (has_marks (T++Z)).1
    exact (fix C hc _ h) ▸ ends_in t (out t C Z) h
  rw [run_append]
  apply out_mono t w sub
  rw [fix C hc w hw]
  exact belongs _ _ hx

def fullCost (k r : ℕ) :=
  totalCost k (testSize k) r * (testCost k (capacityPlus k) * level k ^ r)

theorem fixed_degree [Nonempty E] (hk : 0 < k) (he : Fintype.card E ≤ k) (hr : k ≤ 2^r) :
    ∃ W : Word, W ≠ [] ∧ W.length ≤ fullCost k r ∧
      ∀ t : Table E, Regularizes t W := by
  obtain ⟨R,A,ma,_,sz,sh,h⟩ := alphabet hk he hr
  obtain ⟨T,F,n,mt,into,size,short,tests⟩ := test_menu hk he ma sz sh h
  obtain ⟨Z,_,len,stab⟩ := stable_word he tests size short hr
  refine ⟨T++Z,by simp [n],?_,fun t => assemble mt (into t) (stab t)⟩
  rw [List.length_append]
  exact (Nat.add_le_add_right (short _ mt.1) _).trans len

/-- Extend both generators along an embedding; unused points are fixed. -/
def extendTable (i : E ↪ D) (t : Table E) : Table D :=
  fun a => Function.extend i (fun x => i (t a x)) id

omit [Fintype E] [Fintype D] in
lemma run_extend (i : E ↪ D) (t : Table E) (x : E) (u : Word) :
    run (extendTable i t) (i x) u = i (run t x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [run_cons,extendTable,i.injective.extend_apply]
    exact ih _

lemma restrict_regularizer (i : E ↪ D) (h : Regularizes (extendTable i t) W) :
    Regularizes t W := by
  intro w hw
  let S := out t univ W
  let R := out (extendTable i t) univ W
  have sub (x : E) (hx : x ∈ S) : i x ∈ R := by
    obtain ⟨y,_,rfl⟩ := mem_out.mp hx
    rw [← run_extend i]
    exact belongs _ _ (mem_univ _)
  have inj : Set.InjOn (fun z => run (extendTable i t) z w) ↑R := by
    apply Finset.card_image_iff.mp
    exact congrArg Finset.card (h w hw)
  have small : Set.InjOn (fun z => run t z w) ↑S := by
    intro x hx y hy eq
    apply i.injective
    apply inj (sub x hx) (sub y hy)
    simp only [run_extend,eq]
  exact eq_of_subset_of_card_le (ends_in _ _ hw) (card_image_of_injOn small).ge

theorem regularizer_explicit (hk : 0 < k) (hr : k ≤ 2^r) :
    ∃ W : Word, W ≠ [] ∧ W.length ≤ fullCost k r ∧ Universal k W := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨W,ne,len,reg⟩ := fixed_degree (E:=Fin k) hk (by simp) hr
  refine ⟨W,ne,len,?_⟩
  intro E fe he t
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card (Fin k) by simpa using he)
  exact restrict_regularizer i (reg _)

end
end DFA
