import DFA.SimpleRounds
import DFA.PowerDiameter
import DFA.Reachability
import Mathlib.Data.ZMod.Basic

/-!
# A nonempty zero subsum for finite-difference sequences

The general Davenport constant is unnecessary for the comparison.
On the sequences at hand every consecutive window of the recurrence
length generates the same abelian group. The consecutive slot lemma
therefore supplies a mask with its first bit prescribed.
-/
namespace DFA.Delta
noncomputable section
open Classical NormalWords Finset Sampling

variable {A : Type} [CommGroup A] {m d : ℕ}

lemma encode_step (hm : 0<m) (b : ℕ → List (Fin d)) (v : Fin (m+d) → A) :
    step m (fun t => val v (encode hm b t)) = fun t => val (v ∘ Fin.natAdd m) (b t) := by
  funext t
  rw [step,encode,dif_neg (by omega),Nat.add_sub_cancel,val_append]
  have e (l : List (Fin d)) : val v (l.map (Fin.natAdd m))=val (v ∘ Fin.natAdd m) l := by
    induction l <;> simp [*]
  rw [e,mul_comm,inv_mul_cancel_left]

/-- In addition to encoding each solution, the formal code itself
satisfies the same equations under every assignment. -/
theorem full_code (p : List ℕ) (hp : ∀ i∈p, 0 < i) :
    ∃ b : ℕ → List (Fin p.sum), ∀ (G : Type) [CommGroup G],
      (∀ v : Fin p.sum → G, run p (fun t => val v (b t))=1) ∧
      ∀ u : ℕ → G, run p u=1 → ∃ v : Fin p.sum → G, ∀ t, val v (b t)=u t := by
  induction p with
  | nil =>
    refine ⟨fun _ => [],?_⟩
    intro G _
    refine ⟨fun _ => rfl,fun u eq => ?_⟩
    rw [show u=1 from eq]
    exact ⟨1,fun _ => rfl⟩
  | cons m p ih =>
    obtain ⟨b,hb⟩ := ih fun i hi => hp i (List.mem_cons_of_mem _ hi)
    have pos := hp m List.mem_cons_self
    rw [List.sum_cons]
    refine ⟨encode pos b,?_⟩
    intro G _
    constructor
    · intro v
      rw [run,encode_step]
      exact (hb G).1 _
    intro u h
    obtain ⟨v,hv⟩ := (hb G).2 (step m u) h
    exact ⟨adjoin m u v,read_all pos b u v hv⟩

lemma fill_by_steps {u : ℕ → A} (B : Subgroup A) (s : ℕ) (pos : 0<m)
    (stepIn : ∀ t, step m u t ∈ B) (near : ∀ j<m, u (s+j)∈B) :
    ∀ t, u t ∈ B := by
  have both (i) : u i ∈ B ↔ u (i+m) ∈ B := by
    have h := stepIn i
    unfold step at h
    refine ⟨fun a => ?_,fun a => ?_⟩
    · simpa using B.mul_mem h a
    simpa using B.mul_mem (B.inv_mem h) a
  have later (t : ℕ) (high : s ≤ t) : u t ∈ B := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases lo : t < s+m
      · simpa only [Nat.add_sub_of_le high] using near (t-s) (by omega)
      have e := (both (t-m)).mp (ih _ (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at e
  have all (j t : ℕ) (le : s ≤ t+j) : u t ∈ B := by
    induction j generalizing t with
    | zero => exact later t le
    | succ j ih => exact (both t).mpr (ih _ (by omega))
  exact fun t => all s t (by omega)

theorem full_interval {p : List ℕ} (hp : ∀ i ∈ p, 0 < i)
    {u : ℕ → A} (h : run p u=1) (B : Subgroup A) (s : ℕ)
    (near : ∀ j < p.sum, u (s+j) ∈ B) : ∀ i, u i ∈ B := by
  induction p generalizing u with
  | nil =>
    rw [show u=1 from h]
    exact fun _ => B.one_mem
  | cons m p ih =>
    rw [List.sum_cons] at near
    have pos := hp m List.mem_cons_self
    apply fill_by_steps B s pos _ (fun j hj => near j (by omega))
    apply ih (fun _ a => hp _ (List.mem_cons_of_mem _ a)) h
    intro j hj
    rw [step,add_assoc]
    exact B.mul_mem (near _ (by omega)) (B.inv_mem (near _ (by omega)))

lemma window_diameter [Fintype A] {p : List ℕ} (hp : ∀ i∈p, 0 < i)
    (u : ℕ → A) (h : run p u=1) (gen : Subgroup.closure (Set.range u)=⊤)
    (ex : ∀ a : A, a^m=1) (pos : 0<m) (s : ℕ) :
    Diameter (Reach.layer (fun i => {a | a=1 ∨ a=u i}) s (p.sum+1)) ((p.sum+1)*m) := by
  let D := (range p.sum).image (fun i => u (s+i))
  have sub : (D : Set A) ⊆ Reach.layer (fun i => {a | a=1 ∨ a=u i}) s (p.sum+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨i,Nat.lt_succ_of_lt (mem_range.mp hi),.inr rfl⟩
  have all : Subgroup.closure (Set.range u) ≤ Subgroup.closure (D : Set A) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply full_interval hp h _ s _ i
    intro j hj
    exact Subgroup.subset_closure (show u (s+j) ∈ D from mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  have bound : D.card ≤ p.sum+1 := card_image_le.trans (by rw [card_range]; omega)
  intro a
  exact (DiameterProof.comm_word ex pos D sub (all (gen.ge (Subgroup.mem_top a)))).weaken
    (Nat.mul_le_mul_right _ bound)

lemma mask_append {H : Type} [Group H] (u : ℕ → H) (t : ℕ) (w v : List Bool) :
    mask u t (w++v)=mask u t w*mask u (t+w.length) v := by
  induction w generalizing t with
  | nil => simp [mask]
  | cons x w ih =>
    rw [List.cons_append,mask,mask,ih,List.length_cons,mul_assoc,
      show t+(w.length+1)=t+1+w.length by omega]

lemma realize_mask {H : Type} [Group H] (u : ℕ → H) (s n : ℕ) {a : H}
    (ha : Reach.Can (fun i => {v | v=1 ∨ v=u i}) s n a) :
    ∃ w : List Bool, w.length=n ∧ mask u s w=a := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl,(show a=1 from ha).symm⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := ha
    obtain ⟨w,hw,rfl⟩ := ih hx
    obtain ⟨b,hb⟩ : ∃ b : Bool, mask u (s+n) [b]=y := by
      rcases hy with rfl|rfl
      · exact ⟨false,by simp [mask]⟩
      exact ⟨true,by simp [mask]⟩
    exact ⟨w++[b],by simp [hw],by rw [mask_append,hw,hb]⟩

lemma run_map {B : Type} [CommGroup B] (π : A →* B) (p : List ℕ) (u : ℕ → A) :
    π ∘ run p u=run p (π ∘ u) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p ih =>
    rw [run,ih,run]
    apply congrArg (run p)
    funext t
    simp [step]

def windowWidth (m d : ℕ) := Reach.width (m*d) ((d+1)*m) (d+1)

lemma close_ends [Fintype A] {p : List ℕ} (hp : ∀ i ∈ p, 0 < i)
    (u : ℕ → A) (h : run p u=1) (card : Fintype.card A≤2^(m*p.sum))
    (ex : ∀ a : A, a^m=1) (pos : 0<m) :
    ∃ w : List Bool, w.length=windowWidth m p.sum ∧ mask u 0 (true::(w++[true]))=1 := by
  let B := Subgroup.closure (Set.range u)
  let r : ℕ → B := fun i => ⟨u i,Subgroup.subset_closure ⟨i,rfl⟩⟩
  let S := fun i => {v : B | v=1 ∨ v=r i}
  have gen := Stream.full_on_subtype r rfl
  have ok : run p r=1 := by
    have e : B.subtype ∘ run p r=1 := (run_map B.subtype p r).trans h
    exact funext fun t => Subtype.ext (congrFun e t)
  have pow (a : B) : a^m=1 := Subtype.ext (by rw [Subgroup.coe_pow,ex]; rfl)
  have size := (Fintype.card_le_of_injective B.subtype B.subtype_injective).trans card
  let n := windowWidth m p.sum
  have can : Reach.Can S 1 n ((r 0)⁻¹*(r (1+n))⁻¹) :=
    Reach.all_values size (Nat.mul_pos (Nat.succ_pos _) pos)
      (fun _ => Or.inl rfl) (fun _ _ => window_diameter hp r ok gen pow pos _) _
  obtain ⟨w,hw,eq⟩ := realize_mask r 1 n can
  refine ⟨w,hw,?_⟩
  have e : mask r 0 (true::(w++[true]))=1 := by
    simp only [mask,↓reduceIte,mask_append,eq,hw,zero_add,mul_one,inv_mul_cancel_right,
      mul_inv_cancel]
  exact (mask_map B.subtype r 0 _).symm.trans ((congrArg B.subtype e).trans (map_one _))

abbrev Track (m d : ℕ) := Fin d → Multiplicative (ZMod m)
def marker (m : ℕ) (i : Fin d) : Track m d :=
  fun j => Multiplicative.ofAdd (if i=j then 1 else 0)

lemma track_count (m : ℕ) (w : List (Fin d)) (i : Fin d) :
    val (marker m) w i = Multiplicative.ofAdd (w.count i : ZMod m) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [val_cons,Pi.mul_apply,ih,List.count_cons,marker]
    by_cases h : a=i <;> simp [h,ofAdd_add,mul_comm]

lemma track_pow (x : Track m d) : x^m=1 := by
  funext i
  apply Multiplicative.toAdd.injective
  rw [Pi.pow_apply,toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

lemma track_kills (w : List (Fin d)) (h : val (marker m) w=1)
    (ex : ∀ a : A, a^m=1) (v : Fin d → A) : val v w=1 := by
  rw [multiplicity]
  apply prod_eq_one
  intro i _
  have z := congrFun h i
  rw [track_count] at z
  obtain ⟨a,e⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ m).mp
    (show (w.count i : ZMod m)=0 from congrArg Multiplicative.toAdd z)
  rw [e,pow_mul,ex,one_pow]


def middle (m k : ℕ) := windowWidth m (prescription k k).sum

/-- A single binary mask, with both endpoint bits fixed, annihilates all
solutions of the prescribed recurrence over all abelian groups of exponent
dividing m. Its length is polynomial in m and k. -/
theorem zero_mask (pos : 0<m) (k : ℕ) :
    ∃ w : List Bool, w.length=middle m k ∧
      ∀ (G : Type) [CommGroup G] (u : ℕ → G),
        (∀ z : G, z^m=1) → run (prescription k k) u=1 →
        mask u 0 (true::(w++[true]))=1 := by
  let p := prescription k k
  have hp : ∀ i ∈ p, 0 < i := fun _ => allowed
  obtain ⟨b,hb⟩ := full_code p hp
  letI : NeZero m := ⟨pos.ne'⟩
  have card : Fintype.card (Track m p.sum) ≤ 2^(m*p.sum) := by
    unfold Track
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_multiplicative,ZMod.card,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  obtain ⟨w,len,eq⟩ := close_ends hp _ ((hb (Track m p.sum)).1 (marker m)) card track_pow pos
  refine ⟨w,len,?_⟩
  intro G _ u ex ok
  obtain ⟨v,hv⟩ := (hb G).2 u ok
  rw [← emit_value hv]
  apply track_kills _ _ ex
  rwa [emit_value (v:=marker m) (u:=fun t => val (marker m) (b t)) (fun _ => rfl)]

lemma periodic_run {k h : ℕ} {u : ℕ → A} (pos : 0 < h) (le : h≤k*k)
    (per : ∀ i, u (i+h)=u i) : run (prescription k k) u=1 := by
  cases k with
  | zero => simp at le; omega
  | succ k =>
    rw [prescription]
    apply take_first (menu_mem pos le)
    have eq : step h u=1 := by funext t; simp [step,per]
    rw [eq,run_one]

theorem middle_bound (m k : ℕ) :
    middle m k ≤ 4 * (m*k^5+1) * ((k^5+1)*m) * (k^5+1) := by
  have le : (prescription k k).sum ≤ k^5 := (prescription_sum k k).trans_eq (by ring)
  unfold middle windowWidth Reach.width Reach.span
  calc
    _ = 4 * (m*(prescription k k).sum+1) * (((prescription k k).sum+1)*m)
        * ((prescription k k).sum+1) := by ring
    _ ≤ _ := by gcongr

end
end DFA.Delta
