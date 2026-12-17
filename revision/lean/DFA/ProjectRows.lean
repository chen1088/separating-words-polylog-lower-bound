import DFA.MapRows

/-!
# Independent control on the simple factors of each monolith

The powers representing the monoliths are chosen before the requests.
The row lemmas are applied to one table per factor. Their unspecified
child variables can therefore be filled only after the two literal
schedules have been constructed.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient

variable {D r E M p N l L : ℕ} {P : Finset Key} {S T : Finset ℕ}
    {J : ℕ → ℕ → ℕ}

def send (c : Config D r E) (P : Finset Key) (W : Task D r) :
    Physical.Task (grid (P:=P) c) :=
  fun t _ => columns _ ((factors t.1).maps t.2) (W t.1.val)

def receive (c : Config D r E) (Y : Physical.Task (grid (P:=P) c)) : Task D r :=
  fun t => if h : t.selected P then
    fun i => (factors (P:=P) ⟨t,h⟩).read.symm (fun x => Y ⟨⟨t,h⟩,x⟩ () i) else 1

lemma receive_at (c : Config D r E) (Y : Physical.Task (grid (P:=P) c)) (t : Selected D r P)
    (x : (factors t).I) :
    columns _ ((factors t).maps x) (receive c Y t.val) = Y ⟨t,x⟩ () := by
  funext j
  rw [receive,dif_pos t.property]
  change (factors t).maps x ((factors t).read.symm (fun i => Y ⟨t,i⟩ () j)) = _
  rw [← (factors t).eq,MulEquiv.apply_symm_apply]

lemma all_axes (t : Selected D r P) {x y : t.val.Vector}
    (eq : ∀ i, columns _ ((factors t).maps i) x=columns _ ((factors t).maps i) y) :
    x=y := by
  funext j
  apply (factors t).read.injective
  funext i
  rw [(factors t).eq,(factors t).eq]
  exact congrFun (eq i) j

lemma ready (c : Config D r E) (P : Finset Key) :
    ∃ L, 0<L ∧ L≤2^Physical.rowBits r ∧
      Physical.Ready (grid (P:=P) c) r (2^Physical.gapBits r) L := by
  obtain ⟨u,l,good⟩ := Physical.choose_ready (grid_size (P:=P) c)
  cases u with
  | zero =>
    have no (t : Axis D r P) : False := by
      have l : 1<Fintype.card (factors t.1).T := Fintype.one_lt_card
      exact (Nat.ne_of_lt l) ((Nat.coprime_zero_right _).mp (good.card t)).symm
    exact ⟨1,by decide,Nat.one_le_two_pow,good.small,fun t => (no t).elim,
      fun t => (no t).elim,good.gaps,fun t => (no t).elim⟩
  | succ u => exact ⟨_,Nat.succ_pos _,l,good⟩

/-- For a selected case, the child picked by its period specifies
its part of the array. The other part is universally quantified. -/
def Plan (P : Finset Key) (S T : Finset ℕ) (W : Task D r) (J : ℕ → ℕ → ℕ)
    (p M N l L : ℕ) (A : ℕ → Task D r) (B Q : ℕ → ℕ → Task D r) :=
  ∀ t : Case D r, t.selected P → ∀ (a : ℕ → t.Vector) (b q : ℕ → ℕ → t.Vector),
    (t.h∈S → (∀ j, a j=A j t) ∧ (∀ j i, b j i=B j i t)) →
    (t.h∈T → ∀ j i, q j i=Q j i t) →
    mix t.pos p M N l (2^r+1) L J a b q = W t

theorem plan (c : Config D r E) (env : Physical.Ready (grid (P:=P) c) r N L)
    (layout : Layout r S T J) (cop : ∀ h, 0<h → h≤2^r → h.Coprime p)
    (cover : P.image Prod.fst ⊆ S∪T) (W : Task D r) (M l : ℕ) :
    ∃ A B Q, Plan P S T W J p M N l L A B Q := by
  let V := send c P W
  have path : Physical.Within _ V V 0 := fun _ => .seed
  obtain ⟨A,B,_,_,left⟩ := Physical.left_tasks env layout path p M l
  obtain ⟨Q,_,right⟩ := Physical.right_tasks env layout path cop l
  refine ⟨fun j => receive c (A j),fun j i => receive c (B j i),
    fun j i => receive c (Q j i),?_⟩
  intro t ht a b q s z
  let x : Selected D r P := ⟨t,ht⟩
  apply all_axes x
  intro i
  rw [columns_mix]
  have tag : t.h∈S∪T := cover (Finset.mem_image.mpr ⟨_,ht.1.1,rfl⟩)
  rcases Finset.mem_union.mp tag with u|u
  · obtain ⟨ha,hb⟩ := s u
    have aa (j) : columns x.val.h ((factors x).maps i) (a j)=A j ⟨x,i⟩ () := by
      rw [ha]; exact receive_at c _ x i
    have bb (j k) : columns x.val.h ((factors x).maps i) (b j k)=B j k ⟨x,i⟩ () := by
      rw [hb]; exact receive_at c _ x i
    simp only [aa,bb]
    exact left ⟨x,i⟩ u () (fun j k => columns x.val.h ((factors x).maps i) (q j k))
  have qq (j k) : columns x.val.h ((factors x).maps i) (q j k)=Q j k ⟨x,i⟩ () := by
    rw [z u]; exact receive_at c _ x i
  simp only [qq]
  exact right ⟨x,i⟩ u () (fun j => (spin _ t.pos ^ M) (columns _ ((factors x).maps i) (a j)))
    (fun j k => (spin _ t.pos ^ (p*J j k+M)) (columns _ ((factors x).maps i) (b j k)))

end
end DFA.Deep
