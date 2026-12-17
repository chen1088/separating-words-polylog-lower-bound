import DFA.ColorRows
import DFA.Splitting

/-!
# The three colors at a shifted segment

The discrepancy between two rows differing in one segment is a
conjugate of a shifted local discrepancy. The conjugating prefix can
depend on all hidden gaps and is constant as the query varies.
-/
namespace DFA.Rows.Color
noncomputable section
open Classical Finset Splitting Schedule Control
variable {h p w : ℕ} {F : ℕ → ℕ}

lemma spare (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  by_contra! no
  have sub : (univ : Finset (Fin 3)) ⊆ {a,b} := by
    intro x _
    by_cases e : x=a
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (no x e)))
  have h := (card_le_card sub).trans (card_insert_le a {b})
  rw [card_univ,Fintype.card_fin,card_singleton] at h
  omega

lemma paint_on {I : Type} [Nonempty I] (f : I → I) (inj : Function.Injective f)
    (free : ∀ i, i ≠ f i) (S : Finset I) :
    ∃ χ : I → Fin 3, ∀ i∈S, f i ∈ S → χ (f i) ≠ χ i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨χ,ok⟩ := ih
    obtain ⟨c,fwd,bwd⟩ := spare (χ (f i)) (χ (Function.invFun f i))
    refine ⟨Function.update χ i c,?_⟩
    intro j hj h
    by_cases e : j=i
    · subst j
      rw [Function.update_self,Function.update_of_ne (free i).symm]
      exact fwd.symm
    rw [Function.update_of_ne e]
    by_cases g : f j=i
    · rw [g,Function.update_self]
      have eq : Function.invFun f i=j := g ▸ Function.leftInverse_invFun inj j
      rwa [eq] at bwd
    rw [Function.update_of_ne g]
    exact ok j ((mem_insert.mp hj).resolve_left e) ((mem_insert.mp h).resolve_left g)

def Separated (χ : Fin h → Fin 3) (p : ℕ) (F : ℕ → ℕ) :=
  ∀ i j, χ (advance i (p*F j)) ≠ χ i

lemma paint (pos : 0<h) (cop : h.Coprime p) (flat : FlatFor h F) :
    ∃ χ : Fin h → Fin 3, Separated χ p F := by
  obtain ⟨w,d,nz,all⟩ := flat
  have live : 0<w := Nat.pos_of_dvd_of_pos d pos
  letI : Nonempty (Fin w) := ⟨⟨0,live⟩⟩
  let f := fun i : Fin w => advance i (p*F 0)
  have inj : Function.Injective f := by
    intro i j e
    have k : i.val + p*F 0 ≡ j.val + p*F 0 [MOD w] := congrArg Fin.val e
    have eq := Nat.ModEq.add_right_cancel' _ k
    rw [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at eq
    exact Fin.ext eq
  have free (i) : i ≠ f i := advance_ne i (fun k => nz ((cop.of_dvd_left d).dvd_of_dvd_mul_left k))
  obtain ⟨χ,g⟩ := paint_on f inj free univ
  let proj (i : Fin h) : Fin w := ⟨i.val%w,Nat.mod_lt _ live⟩
  refine ⟨χ ∘ proj,?_⟩
  intro i j
  have eq : proj (advance i (p*F j))=f (proj i) := by
    apply Fin.ext
    simp only [proj,advance,f,Nat.mod_mod_of_dvd _ d,Nat.mod_add_mod]
    exact ((all j).mul_left p).add_left i.val
  simp only [Function.comp_apply,eq]
  exact g _ (mem_univ _) (mem_univ _)

variable {G : Type} [Group G] {s : MulAut (Space G h)} {χ : Fin h → Fin 3}

def patch (χ : Fin h → Fin 3) : Option (Code G) → Space G h
  | none => 1
  | some (t,z) => fun i => if χ i=t then z else 1

lemma painted_row (hs : Shifts s) (cut : Separated χ p F)
    (A : Space G h) (B : ℕ → Space G h) (N : ℕ) (i : Fin h) (z : G) :
    normalize (row s p A (layout F N B)) (patch χ (some (χ i,z))) i=z := by
  let q := patch χ (some (χ i,z))
  have eq : (product (fun l => (s^(p*F l)) q * B l) N) i =
      (product (fun l => (s^(p*F l)) 1 * B l) N) i := by
    rw [product_at,product_at]
    apply prod_agree
    intro j _
    obtain ⟨θ,k⟩ := hs.atTime i (p*F j)
    rw [Pi.mul_apply,Pi.mul_apply,k,k]
    simp only [q,patch,if_neg (cut i j),Pi.one_apply]
  have same : row s p A (layout F N B) q i = z * row s p A (layout F N B) 1 i := by
    rw [layout_value,layout_value,Pi.mul_apply,Pi.mul_apply,eq,Pi.mul_apply]
    simp only [q,patch,if_pos rfl,one_mul,mul_assoc,Pi.mul_apply,Pi.one_apply]
  change (row s p A (layout F N B) q * (row s p A (layout F N B) 1)⁻¹) i = _
  rw [Pi.mul_apply,Pi.inv_apply,same,mul_inv_cancel_right]

end
end DFA.Rows.Color


namespace DFA.Rows.Color
noncomputable section
open Classical Finset Splitting Schedule Control
variable {G : Type} [Group G] {h p w l k : ℕ}

lemma difference (σ : MulAut G) (v w : ℕ → G) {j : ℕ} (lt : j<k)
    (same : ∀ i, i ≠ j → v i = w i) :
    timed σ v k * (timed σ w k)⁻¹ =
      MulAut.conj (timed σ w j) ((σ^j) (v j * (w j)⁻¹)) := by
  induction k, lt using Nat.le_induction with
  | base =>
    have first : timed σ v j=timed σ w j := timed_congr _ (fun i hi => same i hi.ne)
    rw [timed,timed,first,mul_inv_rev,MulAut.conj_apply,map_mul,map_inv]
    simp only [mul_assoc]
  | succ k ge ih =>
    rw [timed,timed,same k (by omega),mul_inv_rev]
    simp only [mul_assoc,mul_inv_cancel_left]
    exact ih

def choice (χ : Fin h → Fin 3) (q : Space G h) (a : Option (Code G)) (j : ℕ) : Space G h :=
  if j=0 then q else if j=h then patch χ a else 1

def total (s : MulAut (Space G h)) (l k : ℕ) (χ : Fin h → Fin 3)
    (D : ℕ → Space G h → Space G h) : Response G h :=
  fun q a => timed (s^l) (fun j => D j (choice χ q a j)) k

variable {s : MulAut (Space G h)} {χ : Fin h → Fin 3}

lemma first (live : 0<k) (D : ℕ → Space G h → Space G h) :
    normalize (fun q => total s l k χ D q none) = normalize (D 0) := by
  funext q
  have same (i) (hi : i ≠ 0) : D i (choice χ q none i)=D i (choice χ 1 none i) := by
    simp only [choice,if_neg hi]
  rw [normalize]
  dsimp only [total]
  rw [difference (s^l) _ _ live same]
  simp only [choice,if_pos rfl,ite_true,timed,pow_zero,map_one,MulAut.one_apply,normalize]

def shifted (χ : Fin h → Fin 3) (l : ℕ) (i : Fin h) := χ (advance i (l*h))

lemma marked_location (live : 0<h) (fit : h<k) (hs : Shifts s)
    (D : ℕ → Space G h → Space G h)
    (works : ∀ i z, normalize (D h) (patch χ (some (χ i,z))) i=z) :
    Shadowed (total s l k χ D) (shifted χ l) := by
  intro i
  let w := fun j => D j (choice χ 1 none j)
  let prefixProduct := timed (s^l) w h
  obtain ⟨β,hβ⟩ := hs.atTime i (l*h)
  refine ⟨MulAut.conj (prefixProduct i)*β,?_⟩
  intro z
  let a := some (shifted χ l i,z)
  let v := fun j => D j (choice χ 1 a j)
  have same (j) (ne : j ≠ h) : v j=w j := by simp only [v,w,choice,if_neg ne]
  have ratio := difference (s^l) v w fit same
  have key : v h * (w h)⁻¹ = normalize (D h) (patch χ a) := by
    simp only [v,w,choice,if_neg live.ne',if_pos rfl,ite_true,patch,normalize]
  rw [key,← pow_mul] at ratio
  apply (mul_inv_eq_iff_eq_mul).mp
  change timed (s^l) v k i * (timed (s^l) w k i)⁻¹=_
  rw [← Pi.inv_apply,← Pi.mul_apply,ratio,MulAut.conj_apply,Pi.mul_apply,
    Pi.mul_apply,Pi.inv_apply,hβ]
  have hit := works (advance i (l*h)) z
  change normalize (D h) (patch χ a) (advance i (l*h))=z at hit
  rw [hit,MulAut.mul_apply,MulAut.conj_apply]

def segmentMap (s : MulAut (Space G h)) (p N : ℕ) (F : ℕ → ℕ → ℕ)
    (A : ℕ → Space G h) (B : ℕ → ℕ → Space G h) (j : ℕ) :=
  row s p (A j) (layout (F j) N (B j))

lemma sound (live : 0<h) (fit : h<k) (hs : Shifts s) (cop : h.Coprime p)
    {F : ℕ → ℕ → ℕ} (avoid : ∀ i, ¬h ∣ F 0 i) (sep : Separated χ p (F h))
    (A : ℕ → Space G h) (B : ℕ → ℕ → Space G h) (N : ℕ) :
    Sound (total s l k χ (segmentMap s p N F A B)) (shifted χ l) := by
  constructor
  · rw [first (live.trans fit)]
    exact avoiding_layout hs (fun i _ => avoid i) cop _ _
  apply marked_location live fit hs
  exact fun i z => painted_row hs sep _ _ _ i z

end
end DFA.Rows.Color
