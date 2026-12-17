import DFA.ScalarCandidates

/-!
# Prefix cosets and a fixed output dictionary

A label gives a small change in the full linear or isometry group.
To turn labels into elements of the projective group we record
the quotient before and after each letter. The intermediate coset
representatives cancel in the product.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix
open DFA.Schedule

variable {F I K G Q T : Type} [Field F] [Fintype I] [DecidableEq I]
  [Group K] [Group G] [Group Q] [Group T] {τ : G →* Square I F}
  {ρ : K →* Square I F} {q : G →* Q} {p : K →* T}

abbrev Letter (τ : G →* Square I F) := {x : G // Update (Fin 2) (τ x)}

def identity (τ : G →* Square I F) : Letter τ :=
  ⟨1,0,0,by rw [map_one,sub_self,Matrix.zero_mul]⟩

def flip (x : Letter τ) : Letter τ := ⟨x.val⁻¹,x.property.inverse⟩

lemma letter_bound [Fintype G] [Fintype F] (faith : Injective τ) :
    Fintype.card (Letter τ) ≤ Fintype.card F^(4*Fintype.card I) := by
  have size := size_bound (J:=Fin 2) (fun x : Letter τ => τ x.val)
    (faith.comp Subtype.val_injective) (fun x => x.property)
  simpa only [Fintype.card_fin] using size

structure Cover (ρ : K →* Square I F) (τ : G →* Square I F) (q : G →* Q) where
  faith : Injective τ
  onto : Surjective q
  embed : K →* G
  agree : ∀ x, τ (embed x)=ρ x
  ker : ∀ g, q g=1 ↔ ∃ x, embed x=g

def pre (q : G →* Q) (f : ℕ → G) (j : ℕ) := q (product f j)

lemma pre_zero (q : G →* Q) (f : ℕ → G) : pre q f 0=1 := map_one _
lemma pre_next (q : G →* Q) (f : ℕ → G) (j : ℕ) :
    pre q f (j+1)=pre q f j*q (f j) := by rw [pre,pre,product_next,map_mul]

abbrev Token (τ : G →* Square I F) (Q : Type) := Q × Letter τ × Q

def word (f : ℕ → Letter τ) (i : ℕ) := (f i).val
def tag (q : G →* Q) (f : ℕ → Letter τ) (i : ℕ) : Token τ Q :=
  (pre q (word f) i,f i,pre q (word f) (i+1))

lemma hom_prod {U V : Type} [Group U] [Group V] (f : U →* V) (a : ℕ → U) (n : ℕ) :
    f (product a n)=product (fun i => f (a i)) n := by
  rw [product,product,MonoidHom.map_list_prod,List.map_map]
  rfl

namespace Cover
variable (C : Cover ρ τ q)

def rep (u : Q) : G := if u=1 then 1 else (C.onto u).choose

lemma rep_one : C.rep 1=1 := if_pos rfl

lemma right (u : Q) : q (C.rep u)=u := by
  unfold rep
  split
  · rename_i e
    rw [map_one,e]
  exact (C.onto u).choose_spec

def fix (t : Token τ Q) := C.rep t.1*t.2.1.val*(C.rep t.2.2)⁻¹

def back (t : Token τ Q) : K :=
  if h : q (C.fix t)=1 then ((C.ker _).mp h).choose else 1

def output (p : K →* T) (t : Token τ Q) := p (C.back t)

lemma corrected (f : ℕ → Letter τ) (i : ℕ) :
    C.embed (C.back (tag q f i))=C.fix (tag q f i) := by
  have h : q (C.fix (tag q f i))=1 := by
    change q (C.rep (pre q (word f) i)*word f i*(C.rep (pre q (word f) (i+1)))⁻¹)=1
    rw [map_mul,map_mul,map_inv,C.right,C.right,pre_next,mul_inv_cancel]
  rw [back,dif_pos h]
  exact ((C.ker _).mp h).choose_spec

lemma telescope (f : ℕ → Letter τ) (n : ℕ) :
    C.embed (product (fun i => C.back (tag q f i)) n) =
      product (word f) n*(C.rep (pre q (word f) n))⁻¹ := by
  induction n with
  | zero => rw [product_zero,product_zero,pre_zero,C.rep_one,map_one,inv_one,mul_one]
  | succ i ih =>
    rw [product_next,product_next,map_mul,ih,C.corrected]
    simp only [fix,tag,word,mul_assoc,inv_mul_cancel_left]

lemma decode (m : Projective ρ p) (f : ℕ → Letter τ) (n : ℕ) (x : K)
    (h : pre q (word f) n=1) {c : F} (eq : τ (product (word f) n)=c • ρ x) :
    product (fun i => C.output p (tag q f i)) n=p x := by
  unfold output
  rw [← hom_prod]
  apply (m.scalar _ _).mpr
  refine ⟨c,?_⟩
  rw [← C.agree,C.telescope,h,C.rep_one,inv_one,mul_one,eq]

end Cover
end
end DFA.Revision.MatrixGroup
