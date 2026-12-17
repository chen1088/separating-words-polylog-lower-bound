import DFA.ColorCost

/-!
# Two streams of requests across the rows

The primary instruction uses the local response, as in RowLayout.
An optional additional request is sent only in the first row of a
complete block. Hidden gap data are removed after the construction.
-/
namespace DFA.Rows.Color
noncomputable section
open Classical NormalWords Schedule
variable {G Y : Type} [Group G] {h n d e j m : ℕ} {M : Model G n d e}
  {Z : Set (Y → G)} {s : Y → MulAut (Space G h)}
  {c : Y → Space G h} {r : Y → Response G h} {χ : Fin h → Fin 3}

def send (w : List (Extended M Z s m j)) (t : ℕ) : Option (Code G) :=
  if ht : t/h < w.length then call w[t/h] (t%h) else none

def actual (r : Y → Response G h) (w : List (Extended M Z s m j)) (y : Y) (t : ℕ) :=
  r y (fill (w.map plain) t y) (send w t)

lemma inside (w : List (Extended M Z s m j)) {i l : ℕ}
    (hi : i<w.length) (hl : l<h) (y : Y) :
    actual r w y (h*i+l) = runLetter r w[i] l y := by
  have eq : (h*i+l)/h=i := by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt hl),Nat.div_eq_of_lt hl,add_zero]
  have len : i < (w.map plain).length := by simpa using hi
  rw [actual,fill_inside _ len hl,List.getElem_map]
  simp only [send,eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,dif_pos hi]
  rfl

lemma after (w : List (Extended M Z s m j)) (pos : 0<h) (t : ℕ) (y : Y) :
    actual r w y (h*w.length+t)=base r y 1 := by
  have ge : w.length ≤ (h*w.length+t)/h := by rw [Nat.mul_add_div pos]; exact Nat.le_add_right _ _
  have k := fill_after (w.map plain) pos t y
  rw [List.length_map] at k
  rw [actual,k,send,dif_neg (not_lt.mpr ge)]
  rfl

lemma part (w : List (Extended M Z s m j)) (r : Y → Response G h)
    (c : Y → Space G h) (y : Y) {i : ℕ} (hi : i<w.length) :
    letters ((s y)^m) (actual r w y) h (c y) i = column (symbol r c w[i]) y := by
  change segment _ _ _ _ * _ =
    timed ((s y)^m) (fun t => runLetter r w[i] t y) h * c y
  apply congrArg (· * c y)
  unfold segment
  apply timed_congr
  intro l hl
  exact inside w hi hl y

lemma whole (w : List (Extended M Z s m j)) (r : Y → Response G h)
    (c : Y → Space G h) (y : Y) :
    product (letters ((s y)^m) (actual r w y) h (c y)) w.length =
      column (val (symbol r c) w) y := by
  let a := fun x : Extended M Z s m j => column (symbol r c x) y
  have eq : (List.range w.length).map (letters ((s y)^m) (actual r w y) h (c y)) =
      w.map a := by
    apply List.ext_getElem (by simp)
    intro i hi hw
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    rw [List.length_map] at hw
    exact part w r c y hw
  rw [product,eq]
  change val a w = _
  funext i
  rw [val_at,column,val_at,val_at]
  rfl

theorem flatten {W : Y → Space G h}
    (w : List (Extended M Z s m j)) (pos : 0<h)
    (period : ∀ y, ((s y)^m)^h = MulAut.conj (c y))
    (good : val (symbol r c) w=target W c w.length * (partialValue s (base r) m j)⁻¹)
    (y : Y) :
    timed ((s y)^m) (actual r w y) (h*w.length+j) = W y := by
  apply finish (period y) _ _ _ _ (initial ((s y)^m) (base r y 1) j)
  · rw [whole,good]; rfl
  apply timed_congr
  intro t _
  exact after w pos t y

def minimum (h n d e : ℕ) := h*colorLimit h n d e

variable {P : ℕ} {f : Fin h → ℕ → Y → G} {v : Y → Space G h}

theorem plan (pos : 0<h) (hs : ∀ y, Shifts (s y))
    (per : ∀ y, (s y)^h = MulAut.conj (v y))
    (hr : ∀ y, Local (normalize (base r y))) (extra : ∀ y, Shadowed (r y) χ)
    (W : Y → Space G h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W (fun y => v y ^ m) (P/h) i y))
    (enough : minimum h n d e ≤ P) :
    ∃ w : List (Extended M (public d f) s m (P%h)), ∀ y,
      timed ((s y)^m) (actual r w y) P=W y := by
  have le : colorLimit h n d e ≤ P/h := by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact enough
  obtain ⟨w,lw,good⟩ := solve (m:=m) hs hr (Nat.mod_lt P pos) extra known le
  refine ⟨w,fun y => ?_⟩
  have period (y) : ((s y)^m)^h = MulAut.conj (v y ^ m) := stride (per y) m
  have k := flatten w pos period (W:=W) (r:=r) (by rw [lw]; exact good) y
  rwa [lw,Nat.div_add_mod] at k

def Sound (r : Response G h) (χ : Fin h → Fin 3) :=
  Local (normalize (fun q => r q none)) ∧ Shadowed r χ

abbrev Latent (G : Type) [Group G] (χ : Fin h → Fin 3) :=
  {r : Response G h // Sound r χ}

def defaultR (G : Type) [Group G] (χ : Fin h → Fin 3) : Latent G χ :=
  ⟨fun q a => a.elim q (fun k => fun _ => k.2),
    trivial_reply,fun _ => ⟨1,fun z => (mul_one z).symm⟩⟩

theorem control (pos : 0<h) (hs : ∀ y, Shifts (s y))
    (per : ∀ y, (s y)^h = MulAut.conj (v y)) (χ : Fin h → Fin 3) (W : Y → Space G h)
    (known : ∀ i y, Spells M.S d (fun t => f i t y) (target W (fun y => v y ^ m) (P/h) i y))
    (enough : minimum h n d e ≤ P) :
    ∃ (q : ℕ → Matrix G Y h) (a : ℕ → Option (Code G)), (∀ t, SimpleRequest M f s m (P%h) (q t)) ∧
      ∀ y (R : Response G h), Sound R χ →
        timed ((s y)^m) (fun t => R (column (q t) y) (a t)) P=W y := by
  let H := Y × Latent G χ
  let project : H → Y := Prod.fst
  let includeY : Y → H := fun y => (y,defaultR G χ)
  let R : H → Response G h := fun y => y.2.val
  have agree (y : Y) (b : Latent G χ) : Agree (along project f) d (includeY y) (y,b) :=
    fun _ _ _ => rfl
  obtain ⟨w,ok⟩ := plan (M:=M) (m:=m) (s:=s ∘ project) (v:=v ∘ project)
    (r:=R) (f:=along project f) (χ:=χ) pos (fun y => hs y.1) (fun y => per y.1)
    (fun y => y.2.property.1) (fun y => y.2.property.2) (W ∘ project)
    (fun i y => known i y.1) enough
  let x := w.map plain
  refine ⟨fun t i y => fill x t (includeY y) i,send w,
    fun t => (simple_fill x t).pullback includeY,?_⟩
  intro y g hR
  let b : Latent G χ := ⟨g,hR⟩
  apply Eq.trans _ (ok (y,b))
  apply timed_congr
  intro t _
  change g (fill x t (includeY y)) (send w t) = g (fill x t (y,b)) (send w t)
  exact congrArg (fun q => g q (send w t)) (fill_agree x t rfl (agree y b))

end
end DFA.Rows.Color
