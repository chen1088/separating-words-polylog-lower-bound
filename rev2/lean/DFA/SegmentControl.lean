import DFA.Segments

/-!
# One logical schedule for both children in natural degree

The corrections in later segments use the exponent zero. This makes
the entire segment neutral on the returning side. In the other child
the auxiliary controls are constants on each model and period.
-/
/-! Simultaneous controls over all tables in a grid.
A fixed modular inverse and fixed gap constants suffice. -/
namespace DFA.Physical.Grid
noncomputable section
open Schedule Rows Control
variable {X : Type} (g : Grid X) {F : ℕ → ℕ} {P p N : ℕ}

lemma shared_root (hp : g.h.Coprime P) (gp : (Fintype.card g.G).Coprime P)
    (m : ℕ) (W : g.Want) :
    ∃ e, ∀ y, initial (g.s y^m) (g.root W m P e y) P = W y := by
  let d := Fintype.card g.G
  have hd : 0<d := Fintype.card_pos
  have h := g.pos
  obtain ⟨e,inv⟩ := reciprocal (by positivity : 0<g.h*d*d)
    ((hp.symm.mul_right gp.symm).mul_right gp.symm).symm
  have ex (x : g.GroupOf) : x^d=1 := by
    funext i
    rw [Pi.pow_apply,pow_card_eq_one,Pi.one_apply]
  refine ⟨e,fun y => ?_⟩
  rw [root,shortRoot_eq (stride (g.period y) m)]
  exact row_power (stride (g.period y) m) ex (W y) inv

lemma undo_apply (t : ℕ) (V : g.Want) (y : g.Y) :
    (g.s y ^ t) (g.undo t V y) = V y := by
  rw [undo,← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply]


open Splitting
variable {D : ℕ → ℕ → ℕ} {u k l : ℕ}

def Left (W : g.Want) (A : ℕ → g.Want) (B : ℕ → ℕ → g.Want)
    (D : ℕ → ℕ → ℕ) (p M N l k P : ℕ) :=
  ∀ y (q : ℕ → ℕ → g.GroupOf), measure (g.s y) p N l k P D
    (fun j => (g.s y^M) (A j y)) (fun j i => (g.s y^(p*D j i+M)) (B j i y)) q=W y

def Right (W : g.Want) (Q : ℕ → ℕ → g.Want) (D : ℕ → ℕ → ℕ) (p N l k P : ℕ) :=
  ∀ y (a : ℕ → g.GroupOf) (b : ℕ → ℕ → g.GroupOf),
    measure (g.s y) p N l k P D a b (fun t j => Q t j y)=W y

theorem left_segment (recurs : Returns F g.h u) (enough : minimumGaps u g.n g.e ≤ N)
    (p M m P e : ℕ) (W : g.Want) :
    ∃ (A : g.Want) (B : ℕ → g.Want), g.Next W A ∧ (∀ i, g.Next W (B i)) ∧ ∀ y q,
      row (g.s y) p ((g.s y^M) (A y))
        (layout F N (fun i => (g.s y^(p*F i+M)) (B i y))) q=g.root W m P e y := by
  obtain ⟨a,b,hb⟩ := universal_gaps (I:=Fin g.h) g.model recurs enough
  refine ⟨g.front W m P e F p N M a,fun i => g.behind W m P e F p N M i (b i),
      .head _ _ _ _ _ _ _ _,fun i => .tail _ _ _ _ _ _ _ i _,?_⟩
  intro y q
  simp only [layout_value,front,behind,undo_apply]
  exact plug (g.s y) (g.period y) (g.root W m P e y) q a p b hb

lemma first_only {G : Type} [Group G] (s : MulAut G) (q : ℕ → G)
    (blank : ∀ i, 0 < i → q i=1) (pos : 0<k) : timed s q k=q 0 := by
  induction k,pos using Nat.le_induction with
  | base => rw [timed,timed,pow_zero,MulAut.one_apply,one_mul]
  | succ i hi ih => rw [timed,blank _ hi,map_one,mul_one,ih]

theorem left_child (recurs : ∀ j, Returns (D j) g.h u) (hp : g.h.Coprime P)
    (gp : (Fintype.card g.G).Coprime P) (enough : minimumGaps u g.n g.e ≤ N)
    (live : 0<k) (p M l : ℕ) (W : g.Want) :
    ∃ A B, (∀ j, g.Next W (A j)) ∧ (∀ j i, g.Next W (B j i)) ∧
      g.Left W A B D p M N l k P := by
  obtain ⟨e,he⟩ := g.shared_root hp gp (l*k) W
  let powAt := fun j : ℕ => if j=0 then e else 0
  choose A B a b ok using fun j => g.left_segment (recurs j) enough p M (l*k) P (powAt j) W
  refine ⟨A,B,a,b,?_⟩
  intro y q
  apply Eq.trans _ (he y)
  apply timed_congr
  intro t _
  have z (j : ℕ) (hj : 0<j) : g.root W (l*k) P (powAt j) y=1 := by
    rw [root,shortRoot_eq (stride (g.period y) _),show powAt j=0 from if_neg hj.ne']
    rfl
  apply Eq.trans _ (first_only (g.s y^l) (fun j => g.root W (l*k) P (powAt j) y) z live)
  apply timed_congr
  intro j _
  exact ok j y (q t j)

theorem right_child (avoid : ∀ i, ¬g.h ∣ D 0 i) (cop : g.h.Coprime p)
    (extra : FlatFor g.h (D g.h)) (enough : Color.minimum g.h g.n g.d g.e ≤ P)
    (fit : g.h<k) (l : ℕ) (W : g.Want) :
    ∃ Q, (∀ t j, g.Next W (Q t j)) ∧ g.Right W Q D p N l k P := by
  obtain ⟨χ,proper⟩ := Color.paint g.pos cop extra
  have know (i y) : Spells g.model.S g.d (fun t => g.knobs W (l*k) (P/g.h) i t y)
      (target W (fun y => g.v y ^ (l*k)) (P/g.h) i y) := g.spells _
  obtain ⟨q,a,simple,ok⟩ := Color.control (M:=g.model) g.pos g.shift g.period
    (Color.shifted χ l) W know enough
  refine ⟨fun t j y => Color.choice χ (column (q t) y) (a t) j,?_,?_⟩
  · intro t j
    by_cases zero : j=0
    · simp only [Color.choice,if_pos zero]
      exact .ask _ _ _ (simple t)
    simp only [Color.choice,if_neg zero]
    exact .constant _
  intro y A B
  exact ok y (Color.total (g.s y) l k χ (Color.segmentMap (g.s y) p N D A B))
    (Color.sound g.pos fit (g.shift y) cop avoid proper A B N)

end
end DFA.Physical.Grid
