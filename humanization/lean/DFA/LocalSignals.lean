import DFA.Residues
import DFA.Mixing
import DFA.RowLayout
import DFA.Requests
import DFA.CommonNames

/-!
# Lifting a schedule and evaluating a local signal
-/

/-! A lifted alphabet, with each letter represented by one block
having at most a single nonblank slot. -/
namespace DFA.Physical
noncomputable section
open Schedule NormalWords
variable {X G : Type} [Group G] {l u : ℕ} {s : MulAut G} {c : G}

abbrev Pulse (X : Type) (u : ℕ) := Fin u × X
abbrev Lifted (X : Type) (u : ℕ) := Option (Pulse X u)

def tapeOf (l : ℕ) : Lifted X u → Tape X
  | none => rest l
  | some (i,x) => padTo l (rest i.val ++ [some x])

lemma tape_length (fit : u≤l) (z : Lifted X u) : (tapeOf l z).length=l := by
  rcases z with _|⟨i,x⟩
  · exact rest_length _
  exact pad_length (by rw [List.length_append,rest_length]; exact i.isLt.trans_le fit)

def atTimes (s : MulAut G) (a : X → G) (e : Pulse X u) := (s^e.1.val) (a e.2)

lemma shot (s : MulAut G) (a : X → G) (z : Lifted X u) (l : ℕ) :
    run s a (tapeOf l z) = slot (atTimes s a) z := by
  rcases z with _|⟨i,x⟩
  · exact silent s a _
  rw [tapeOf,padded,join,silent,one_mul,rest_length,run,run,map_one,mul_one]
  rfl

def up {Y : Type} (b : Y → G) (c : G) (z : Option Y) := slot b z * c

lemma up_blank {Y : Type} (b : Y → G) (c : G) : up b c none=c := one_mul _

lemma up_ratio {Y : Type} (b : Y → G) (c : G) (z : Y) :
    up b c (some z) * (up b c none)⁻¹=b z := by rw [up_blank,up,slot,mul_inv_cancel_right]

lemma flat_length (fit : u≤l) (w : List (Lifted X u)) :
    (w.flatMap (tapeOf l)).length=l*w.length := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rw [List.flatMap_cons,List.length_append,tape_length fit,ih,List.length_cons,
      Nat.mul_succ,add_comm]

theorem block_run (inner : s^l = MulAut.conj c) (a : X → G) (fit : u≤l)
    (w : List (Lifted X u)) :
    run s a (w.flatMap (tapeOf l)) = val (up (atTimes s a) c) w * (c^w.length)⁻¹ := by
  induction w with
  | nil => simp [run]
  | cons z w ih =>
    rw [List.flatMap_cons,join,tape_length fit,shot,ih,inner,MulAut.conj_apply,
      val_cons,up,List.length_cons,pow_succ',mul_inv_rev]
    simp only [mul_assoc]

end
end DFA.Physical

/-! Use only the raw, unlifted differences as signed inputs.
Short names for the work and the powers of the return suffice. -/
namespace DFA.Physical
noncomputable section
open NormalWords Inverting Sampling
variable {G X : Type} [Group G] {u b n : ℕ} {a : X → G} {c W : G}

lemma up_generates (gen : Subgroup.closure (Set.range a)=⊤) (c : G) :
    Subgroup.closure (Set.range (up a c))=⊤ := by
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  rw [← up_ratio a c x]
  exact (Subgroup.closure _).mul_mem (Subgroup.subset_closure (Set.mem_range_self _))
    ((Subgroup.closure _).inv_mem (Subgroup.subset_closure (Set.mem_range_self _)))

lemma balanced_up (a : X → G) (c : G) : Set.range a ⊆ balancedPairs (up a c) none := by
  rintro _ ⟨x,rfl⟩
  exact .inl ⟨_,_,up_ratio a c x⟩

def budget (u b : ℕ) := threshold ((u+u)*4) (u*4) b

theorem program (name : Cost (Set.range a) u W) (base : Cost (Set.range a) u c)
    (power : Cost (Set.range a) u (c^n))
    (inv : ∃ m≤b, ∃ P, Fixed P m ∧ Correct (up a c) P) (large : budget u b≤n) :
    ∃ w : List (Option X), w.length=n ∧ val (up a c) w=W*c^n := by
  obtain ⟨m,le,P,fix,correct⟩ := inv
  obtain ⟨U,lu,_,eu⟩ := balanced_cost ((name.mul power).mono (balanced_up a c))
  obtain ⟨V,lv,hv,ev⟩ := balanced_cost (base.inv.mono (balanced_up a c))
  obtain ⟨w,len,ok⟩ := exact_length fix le none V U hv n
    ((Rows.threshold_mono lu lv _).trans large)
  exact ⟨w,len,(ok G _ correct (by rw [up_blank]; exact ev)).trans eu⟩

end
end DFA.Physical

/-! Raw shifted differences in all models and phases at once. This
works in the direct product, with no bound on its cardinality. -/
namespace DFA.Physical
noncomputable section
open Schedule NormalWords Inverting Sampling
variable {X T Z G : Type} [Group G] (D : T → Grid X) (u : ℕ)

def raw (z : Pulse X u) : Task D := fun t y =>
  atTimes ((D t).s y) ((D t).a y) z

def powers (e : T → ℕ) : Task D := fun t y => (D t).v y ^ e t

def returnAt (l : ℕ) := powers D (fun t => l/(D t).h)

def Universal (b : ℕ) :=
  ∃ m≤b, ∃ P : Tuple (Lifted X u), Fixed P m ∧
    ∀ t, ∀ a : Lifted X u → (D t).G, Subgroup.closure (Set.range a)=⊤ → Correct a P

def Generates := ∀ t y i, Subgroup.closure
  (Set.range (fun z => raw D u z t y i))=⊤

def Available (m : ℕ) (W : Task D) := Cost (Set.range (raw D u)) m W

def Names (W : Task D) (depth m : ℕ) :=
  (∀ V, Within D W V depth → Available D u m V) ∧ (∀ e, Available D u m (powers D e))

variable {D u} {l b : ℕ}

lemma evalVal (a : Z → Task D) (w : List Z) (t : T) (y : (D t).Y) :
    val a w t y = val (fun z => a z t y) w := by
  induction w with
  | nil => rfl
  | cons z w ih => rw [val_cons,val_cons,Pi.mul_apply,Pi.mul_apply,ih]

lemma up_val (a : Z → Task D) (c : Task D) (t : T) (y : (D t).Y) (z : Option Z) :
    up a c z t y=up (fun z => a z t y) (c t y) z := by cases z <;> rfl

theorem common_inverse (inv : Universal D u b) (gen : Generates D u) (c : Task D) :
    ∃ m≤b, ∃ P, Fixed P m ∧ Correct (up (raw D u) c) P := by
  obtain ⟨m,le,P,fixed,h⟩ := inv
  refine ⟨m,le,P,fixed,fun z => ?_⟩
  funext t y i
  rw [evalVal,Rows.val_at,Pi.inv_apply,Pi.inv_apply,Pi.inv_apply]
  let a := fun z => raw D u z t y i
  let f := up a (c t y i)
  have e : (fun x => up (raw D u) c x t y i)=f := by
    funext x
    cases x <;> rfl
  rw [e,h t f (up_generates (gen t y i) _) z]
  rw [← e]

lemma end_of_block (fit : u≤l) (w : List (Lifted X u)) (t : T) (dv : (D t).h ∣ l)
    (y : (D t).Y) :
    (D t).output (w.flatMap (tapeOf l)) y =
      val (up (raw D u) (returnAt D l)) w t y * (returnAt D l t y ^ w.length)⁻¹ := by
  have eq : (D t).s y ^ l = MulAut.conj (returnAt D l t y) := by
    have k := period_pow ((D t).period y) (l/(D t).h)
    rw [Nat.mul_div_cancel' dv] at k
    exact k
  rw [Grid.output,block_run eq _ fit,evalVal]
  simp only [up_val]
  rfl

end
end DFA.Physical

/-! A signal at one model and phase may have arbitrary dependence
on its known input y. Support at (t,i) means identity everywhere else. -/
namespace DFA.Physical
noncomputable section
open Classical Signals Sampling Control Rows Schedule Selector
variable {X T G I H : Type} {D : T → Grid X} {g : Grid X} {u b m n : ℕ}

def transp (g : Grid X) : Matrix g.G g.Y g.h →* g.Want where
  toFun := column
  map_one' := rfl
  map_mul' _ _ := rfl

def put (D : T → Grid X) (t : T) : Matrix (D t).G (D t).Y (D t).h →* Task D :=
  (MonoidHom.mulSingle (fun t => (D t).Want) t).comp (transp (D t))

def insertAt (D : T → Grid X) (t : T) (i : Fin (D t).h) : ((D t).Y → (D t).G) →* Task D :=
  (put D t).comp (inclusion _ i)

lemma at_grid (t : T) (i : Fin (D t).h) (v : (D t).Y → (D t).G) (y : (D t).Y) :
    insertAt D t i v t y = single i (v y) := by
  change Pi.mulSingle (f:=fun t => (D t).Want) t (column (single i v)) t y = _
  rw [Pi.mulSingle_eq_same,column_single]

lemma off_grid {t r : T} (ne : t≠r) (i : Fin (D t).h) (v : (D t).Y → (D t).G) :
    insertAt D t i v r = 1 := Pi.mulSingle_eq_of_ne ne.symm _

def localSet (D : T → Grid X) (u b : ℕ) (t : T) (i : Fin (D t).h) :=
  {x | Available D u b (insertAt D t i x)}

def LocalInputs (D : T → Grid X) (u b : ℕ) :=
  ∀ t i, Inputs (D t) (localSet D u b t i)

theorem through {t : T} {i : Fin (D t).h} {x : (D t).Y → (D t).G}
    (h : Cost (localSet D u b t i) m x) : Available D u (m*b) (insertAt D t i x) := by
  apply Cost.bind (h.project (insertAt D t i))
  rintro _ ⟨z,hz,rfl⟩
  exact hz

lemma from_slots [Group G] [Group H] [Fintype I] {A : Set H} (π : (I → G) →* H)
    (w : I → G) (cost : ∀ i, Cost A m (π (single i (w i)))) :
    Cost A (Fintype.card I*m) (π w) := by
  let S := {z | Cost A m (π z)}
  have h : Cost S (Fintype.card I*1) w := Rows.assemble w fun i => Cost.letter (cost i)
  rw [Nat.mul_one] at h
  exact (h.project π).bind (by rintro _ ⟨z,hz,rfl⟩; exact hz)

theorem collect [Fintype T] (w : Task D) (le : ∀ t, (D t).h≤n)
    (each : ∀ t i, Available D u m (insertAt D t i (fun y => w t y i))) :
    Available D u (Fintype.card T*(n*m)) w := by
  apply unique_branch (fun t => t) w
  intro t
  let mat := fun i y => w t y i
  have eq : granted (fun r => r=t) w=put D t mat := by
    funext r
    change _ = Pi.mulSingle (f:=fun t => (D t).Want) t (column mat) r
    by_cases e : r=t
    · subst r
      rw [granted,if_pos rfl,Pi.mulSingle_eq_same]; rfl
    rw [granted,if_neg e,Pi.mulSingle_eq_of_ne e]
  rw [eq]
  have c := from_slots (A:=Set.range (raw D u)) (m:=m) (put D t) mat (each t)
  rw [Fintype.card_fin] at c
  exact c.weaken (Nat.mul_le_mul_right _ (le t))

end
end DFA.Physical

/-! Eliminate the leaf programs. All signed requests, including
the padding powers, are spelled over the same raw inputs. -/
namespace DFA.Physical
noncomputable section
open Schedule NormalWords Inverting Sampling Splitting
variable {X T : Type} {D : T → Grid X} {W V : Task D}
  {S : Finset ℕ} {depth m b l u n r z R : ℕ}

lemma twist_power (D : T → Grid X) (l n : ℕ) :
    returnAt D l ^ n = powers D (fun t => (l/(D t).h)*n) := by
  funext t y
  rw [Pi.pow_apply,Pi.pow_apply]
  exact (pow_mul _ _ _).symm

theorem flat_leaf (fit : u≤l) (common : ∀ h∈S, h ∣ l)
    (inv : Universal D u b) (gen : Generates D u) (names : Names D u W depth m)
    (path : Within D W V depth) (large : budget m b≤n) :
    Solves D S V (l*n) := by
  let c := returnAt D l
  have p : Available D u m (c^n) := by rw [show c^n=_ from twist_power D l n]; exact names.2 _
  obtain ⟨w,lw,e⟩ := program (names.1 V path) (show Available D u m c from names.2 _) p
    (common_inverse inv gen c) large
  refine ⟨w.flatMap (tapeOf l),by rw [flat_length fit,lw],?_⟩
  intro t ht
  funext y
  rw [end_of_block fit _ t (common _ ht),lw,e,Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,
    Pi.pow_apply]
  exact mul_inv_cancel_right _ _

def leafCost (r z : ℕ) := 8*r^2+(r+2)+1+z

theorem literal_leaves (scale : R≤2^r) (windows : u≤3*R+1)
    (inv : Universal D u b) (gen : Generates D u) (names : Names D u W depth m)
    (large : budget m b≤2^z) :
    Leaves D W r depth (leafCost r z) := by
  intro S h V path
  obtain ⟨l,lo,hi,dv⟩ := leaf_block h scale
  have fit : u≤l*2 := by omega
  obtain ⟨w,len,good⟩ := flat_leaf fit (fun h t => dvd_mul_of_dvd_left (dv h t) 2)
    inv gen names path large
  apply solves_le _ good
  rw [len,leafCost,pow_add _ _ z,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)

def logCost (r k v z : ℕ) := fullCost r k v (leafCost r z)

theorem literal_mask {P N B k v : ℕ}
    (ok : Ready D r N P) (few : N≤2^k) (small : P≤2^v)
    (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤B)
    (valid : ∀ t, (D t).h∈candidates R B) (windows : u≤3*R+1)
    (inv : Universal D u b) (gen : Generates D u) (names : Names D u W (512*(r+1)) m)
    (large : budget m b≤2^z) :
    ∃ w : Tape X, w.length=2^logCost r k v z ∧ ∀ t, (D t).output w = W t :=
  one_mask ok few small pos scale cut (literal_leaves scale windows inv gen names large) valid

end
end DFA.Physical
