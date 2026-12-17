import DFA.PositiveInverse

/-!
# Affine action of a row and the read operation
-/

/-! An initial positive inverse tuple for each guess of the observed
coordinate. Constants are indexed from zero, with final index n.
At a correct guess the letters are evaluated as c_i B. -/
namespace DFA.Inverting
open NormalWords Classical
variable {X G : Type} [Group G]

def removeBase (H : ℕ → X) (n : ℕ) := (List.range n).map H

def trial (H : ℕ → X) (n : ℕ) : Tuple X :=
  fun x => applyWord (fun i => H i :: removeBase H n) [x] n

def seedSize (n : ℕ) := (n+1)^2+n

lemma base_formula (H : ℕ → X) (n : ℕ) (a : X → G) (c : ℕ → G) (B : G)
    (h : ∀ i, a (H i) = c i * B) :
    val a (removeBase H n) * c n = applyGroup c B n := by
  induction n with
  | zero => simp [removeBase,applyGroup]
  | succ n ih =>
    have e : removeBase H (n+1) = removeBase H n ++ [H n] := by
      simp [removeBase,List.range_succ]
    rw [e,val_append,val_cons,val_nil,mul_one,h,applyGroup,← ih]
    simp only [mul_assoc]

lemma trial_correct (H : ℕ → X) (n : ℕ) (a : X → G) (c : ℕ → G) (B : G)
    (h : ∀ i, a (H i) = c i * B) (last : c n=1)
    (valid : ∀ g, Mixed.evaluate g c (n+1)=1) : Correct a (trial H n) := by
  have inv := base_formula H n a c B h
  rw [last,mul_one,mixed_inverse _ _ valid] at inv
  have eq : (fun i => val a (H i :: removeBase H n)) = c := by
    funext i
    rw [val_cons,h,inv,mul_assoc,mul_inv_cancel,mul_one]
  intro x
  rw [trial,apply_value,eq,val_cons,val_nil,mul_one,mixed_inverse _ _ valid]

lemma total_const (b n : ℕ) : total (fun _ => b) n = (n+1)*b := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul (n+1)]

lemma trial_length (H : ℕ → X) (n : ℕ) : Fixed (trial H n) (seedSize n) := by
  intro i
  rw [← mass_one,trial,apply_mass]
  simp only [mass_one,List.length_cons,removeBase,List.length_map,List.length_range,
    List.length_nil,total_const,seedSize]
  ring

def Matches (H : ℕ → X) (n : ℕ) (a : X → G) : Prop :=
  ∃ (c : ℕ → G) (B : G), (∀ i, a (H i) = c i * B) ∧ c n = 1 ∧
    ∀ g, Mixed.evaluate g c (n+1)=1

theorem coordinate_inverses {I : Type} [Fintype I] [Nonempty X]
    (H : I → ℕ → X) (n : ℕ) (C : Recipe X) :
    ∃ m ≤ multiplier C n ^ Nat.clog 2 (Fintype.card I) * seedSize n,
      ∃ P : Tuple X, Fixed P m ∧ ∀ (K : Type) [Group K] (a : X → K), Valid a C n →
        (∃ i, Matches (H i) n a) → Correct a P := by
  let l : X → ℕ := fun _ => 1
  have lo (x : X) : l x ≤ seedSize n := by
    unfold l seedSize
    exact Nat.succ_le_of_lt (by positivity)
  have lengths (i : I) (x : X) : mass l (trial (H i) n x) = seedSize n := by
    rw [mass_one,trial_length]
  have hp (i) : Within l (seedSize n) (trial (H i) n) :=
    ⟨lo,fun j => (lengths i j).le⟩
  have hu (i) : Uniform l (trial (H i) n) :=
    fun x y _ => (lengths i x).trans (lengths i y).symm
  obtain ⟨P,bp,ep,ok⟩ := uniform_inverses l (seedSize n) C n (fun i => trial (H i) n) lo hp hu
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨mass l (P x),bp.2 x,P,?_,?_⟩
  · intro y
    rw [← mass_one]
    exact ep y x rfl
  rintro K inst a h ⟨i,c,B,e,last,valid⟩
  exact ok K a h ⟨i,trial_correct _ _ a c B e last valid⟩

end DFA.Inverting

/-! Identifying the active coordinate by two-letter probes. The response
at u need have no known formula for its dependence on the other entries. -/
namespace DFA.Rows
noncomputable section
open Classical Sampling
variable {I G : Type} [Group G]

def single (u : I) (z : G) : I → G := fun v => if v=u then z else 1

lemma at_self (u : I) (z : G) : single u z u = z := if_pos rfl
lemma at_other {u v : I} (ne : u ≠ v) (z : G) : single u z v = 1 := if_neg ne.symm

lemma disjoint {u v : I} (ne : u ≠ v) (z y : G) :
    single u z * single v y = single v y * single u z := by
  funext i
  rw [Pi.mul_apply,Pi.mul_apply]
  by_cases h : i = u
  · rw [h,at_other ne.symm,mul_one,one_mul]
  · rw [at_other (Ne.symm h),mul_one,one_mul]

def Local (F : (I → G) → I → G) :=
  F 1 = 1 ∧ ∀ u z q, F (single u z*q) u = z*F q u

def Factors (F : (I → G) → I → G) (L : Set G) (u v : I) :=
  ∀ w, w ≠ v → ∀ z ∈ L, ∀ y ∈ L,
    F (single v z * single w y) u = F (single v z) u * F (single w y) u

variable {F : (I → G) → I → G} {L : Set G} {u v : I} {d : ℕ}

lemma Local.read (h : Local F) (u : I) (z : G) : F (single u z) u = z := by
  have e := h.2 u z 1
  rwa [mul_one,h.1,Pi.one_apply,mul_one] at e

lemma Local.accept (h : Local F) (u : I) (L : Set G) : Factors F L u u := by
  intro w _ z _ y _
  rw [h.2,h.read]

lemma Local.central (h : Local F) (diam : Diameter L d) (pass : Factors F L u v)
    (ne : u ≠ v) (z : G) (hz : z ∈ L) : ∀ y, Commute (F (single v z) u) y := by
  apply centralizes diam
  intro y hy
  have eq := pass u ne z hz y hy
  rw [disjoint ne.symm,h.2,h.read] at eq
  exact eq.symm

variable [Fintype G] [IsSimpleGroup G]

lemma Local.trivial (h : Local F) (ha : Nonabelian G) (diam : Diameter L d)
    (pass : Factors F L u v) (ne : u ≠ v) (z : G) (hz : z ∈ L) :
    F (single v z) u = 1 := by
  apply Phases.faithful_conjugation ha
  apply MulEquiv.ext
  intro y
  rw [MulAut.conj_apply,(h.central diam pass ne z hz y).eq,mul_assoc,mul_inv_cancel,
    mul_one,map_one,MulAut.one_apply]

theorem identify (h : Local F) (ha : Nonabelian G) (diam : Diameter L d) (u v : I) :
    (Factors F L u v ∧ ∃ z ∈ L, F (single v z) u ≠ 1) ↔ u=v := by
  constructor
  · rintro ⟨pass,z,hz,ne⟩
    exact by_contra fun e => ne (h.trivial ha diam pass e z hz)
  rintro rfl
  refine ⟨h.accept _ _,?_⟩
  by_contra! bad
  obtain ⟨a,b,nc⟩ := ha
  apply nc
  apply centralizes diam
  intro z hz
  have e := bad z hz
  rw [h.read] at e
  rw [e]
  exact Commute.one_right _

end
end DFA.Rows

/-! No later pulse with an offset avoiding zero modulo h can alter
the dependence of a row on its local coordinate. -/
namespace DFA.Rows
noncomputable section
open Classical
variable {G : Type} [Group G] {h : ℕ}

def advance (i : Fin h) (t : ℕ) : Fin h :=
  ⟨(i.val+t)%h,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma advance_zero (i : Fin h) : advance i 0 = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma advance_add (i : Fin h) (s t : ℕ) :
    advance (advance i s) t = advance i (s+t) := by
  apply Fin.ext
  simp only [advance,Nat.mod_add_mod,Nat.add_assoc]

lemma advance_ne (i : Fin h) {t : ℕ} (avoid : ¬h ∣ t) : i ≠ advance i t := by
  intro eq
  apply avoid
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' i.val
  show (i.val + t) % h = (i.val + 0) % h
  rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  exact (congrArg Fin.val eq).symm

abbrev Space (G : Type) (h : ℕ) := Fin h → G

def Shifts (σ : MulAut (Space G h)) : Prop :=
  ∀ i, ∃ β : MulAut G, ∀ q, σ q i = β (q (advance i 1))

variable {σ : MulAut (Space G h)}

lemma Shifts.atTime (hs : Shifts σ) (i : Fin h) (t : ℕ) :
    ∃ β : MulAut G, ∀ q, (σ^t) q i = β (q (advance i t)) := by
  induction t with
  | zero => exact ⟨1,fun q => by rw [advance_zero,pow_zero]; rfl⟩
  | succ t ih =>
    obtain ⟨α,ha⟩ := ih
    obtain ⟨β,hb⟩ := hs (advance i t)
    refine ⟨α*β,fun q => ?_⟩
    rw [pow_succ,MulAut.mul_apply,ha,hb,advance_add,MulAut.mul_apply]

lemma Shifts.inactive (hs : Shifts σ) (i : Fin h) (z : G) {t : ℕ} (avoid : ¬ h ∣ t) :
    (σ^t) (single i z) i = 1 := by
  obtain ⟨β,hb⟩ := hs.atTime i t
  rw [hb,at_other (advance_ne i avoid),map_one]

def tail (σ : MulAut (Space G h)) (q : Space G h) (p : ℕ)
    (gaps : List (ℕ × Space G h)) :=
  (gaps.map (fun pair => (σ^(p*pair.1)) q * pair.2)).prod

def row (σ : MulAut (Space G h)) (p : ℕ) (c : Space G h)
    (gaps : List (ℕ × Space G h)) (q : Space G h) :=
  q * c * tail σ q p gaps

def normalize (r : Space G h → Space G h) (q : Space G h) := r q * (r 1)⁻¹

variable {p : ℕ} {gaps : List (ℕ × Space G h)}

lemma tail_independent (hs : Shifts σ) (cop : h.Coprime p)
    (avoid : ∀ a ∈ gaps, ¬ h ∣ a.1) (i : Fin h) (z : G) (q : Space G h) :
    tail σ (single i z * q) p gaps i = tail σ q p gaps i := by
  induction gaps with
  | nil => rfl
  | cons a w ih =>
    have ne : ¬ h ∣ p * a.1 := fun e => avoid a List.mem_cons_self (cop.dvd_of_dvd_mul_left e)
    have eq := ih (fun b hb => avoid b (List.mem_cons_of_mem _ hb))
    simp only [tail,List.map_cons,List.prod_cons,map_mul,Pi.mul_apply,
      hs.inactive i z ne,one_mul] at eq ⊢
    rw [eq]

theorem row_local (hs : Shifts σ) (cop : h.Coprime p)
    (avoid : ∀ a ∈ gaps, ¬ h ∣ a.1) (c : Space G h) :
    Local (normalize (row σ p c gaps)) := by
  constructor
  · exact mul_inv_cancel _
  intro i z q
  simp only [normalize,row,Pi.mul_apply,at_self,tail_independent hs cop avoid,mul_assoc]

end
end DFA.Rows

/-! Time-ordered products, and ordinary group letters for equal blocks
when a whole block of shifts is inner. -/
namespace DFA.Schedule
noncomputable section
variable {G : Type} [Group G] {σ : MulAut G} {h : ℕ} {c : G}

def timed (σ : MulAut G) (v : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => timed σ v n * (σ^n) (v n)

def segment (σ : MulAut G) (v : ℕ → G) (s n : ℕ) :=
  timed σ (fun i => v (s+i)) n

lemma timed_add (σ : MulAut G) (v : ℕ → G) (s n : ℕ) :
    timed σ v (s+n) = timed σ v s * (σ^s) (segment σ v s n) := by
  induction n with
  | zero => rw [segment,timed,map_one,mul_one,Nat.add_zero]
  | succ n ih =>
    unfold segment at *
    rw [← Nat.add_assoc,timed,ih,timed,pow_add,MulAut.mul_apply,
      map_mul,mul_assoc]

lemma timed_congr {v w : ℕ → G} (σ : MulAut G) {n : ℕ} (h : ∀ i<n, v i = w i) :
    timed σ v n = timed σ w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [timed,timed,ih fun i hi => h i (by omega),h n (by omega)]

lemma period_pow (e : σ^h = MulAut.conj c) (n : ℕ) :
    σ^(h*n) = MulAut.conj (c^n) := by
  rw [pow_mul,e,map_pow]

def letters (σ : MulAut G) (v : ℕ → G) (h : ℕ) (c : G) (i : ℕ) :=
  segment σ v (h*i) h * c

def product (w : ℕ → G) (n : ℕ) := ((List.range n).map w).prod

lemma product_zero (w : ℕ → G) : product w 0 = 1 := rfl
lemma product_next (w : ℕ → G) (n : ℕ) :
    product w (n+1) = product w n * w n := by simp [product,List.range_succ]

theorem blocks (e : σ^h = MulAut.conj c) (v : ℕ → G) (n : ℕ) :
    timed σ v (h*n) = product (letters σ v h c) n * (c^n)⁻¹ := by
  induction n with
  | zero => simp [timed,product]
  | succ n ih =>
    rw [Nat.mul_succ,timed_add,ih,period_pow e,MulAut.conj_apply,product_next,letters,
      pow_succ,mul_inv_rev]
    simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]

theorem with_remainder (e : σ^h = MulAut.conj c) (v : ℕ → G) (n r : ℕ) :
    timed σ v (h*n+r) =
      product (letters σ v h c) n * segment σ v (h*n) r * (c^n)⁻¹ := by
  rw [timed_add,blocks e,period_pow e,MulAut.conj_apply]
  simp only [mul_assoc,inv_mul_cancel_left]

lemma finish (e : σ^h = MulAut.conj c) (v : ℕ → G) (n r : ℕ) (W D : G)
    (body : product (letters σ v h c) n = W * c^n * D⁻¹)
    (suffix : segment σ v (h*n) r = D) :
    timed σ v (h*n+r) = W := by
  rw [with_remainder e,body,suffix,inv_mul_cancel_right,mul_inv_cancel_right]

end
end DFA.Schedule

/-! A complete block with one row changed. The quotient by the
all-neutral block is conjugation of the normalized response. -/
namespace DFA.Schedule
noncomputable section
variable {G X : Type} [Group G]

def pulse (g v : G) (j : ℕ) (i : ℕ) := if i=j then v else g
def initial (σ : MulAut G) (g : G) (j : ℕ) := timed σ (fun _ => g) j

lemma initial_next (σ : MulAut G) (g : G) (j : ℕ) :
    initial σ g (j+1) = initial σ g j * (σ^j) g := by
  rw [initial,initial,timed]

lemma pulse_ratio (σ : MulAut G) (g v : G) {j h : ℕ} (le : j < h) :
    timed σ (pulse g v j) h * (initial σ g h)⁻¹ =
      MulAut.conj (initial σ g j) ((σ^j) (v*g⁻¹)) := by
  induction h, le using Nat.le_induction with
  | base =>
    have init : timed σ (pulse g v j) j = initial σ g j :=
      timed_congr _ fun i hi => if_neg hi.ne
    rw [timed,initial_next,init,show pulse g v j j = v from if_pos rfl,
      mul_inv_rev,MulAut.conj_apply,map_mul,map_inv]
    simp only [mul_assoc]
  | succ k ge ih =>
    have hk : pulse g v j k = g := if_neg (by omega)
    rw [timed,initial_next,hk,mul_inv_rev]
    simp only [mul_assoc,mul_inv_cancel_left]
    exact ih

theorem lifted_pulse (σ : MulAut G) (g v c : G) {j h : ℕ} (le : j<h) :
    (timed σ (pulse g v j) h * c) * (initial σ g h * c)⁻¹ =
      MulAut.conj (initial σ g j) ((σ^j) (v*g⁻¹)) := by
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,pulse_ratio σ _ _ le]

end
end DFA.Schedule

namespace DFA.Rows
noncomputable section
open Classical Schedule
variable {G : Type} [Group G] {h : ℕ} {r : Space G h → Space G h}

theorem read_pulse {σ : MulAut (Space G h)} (hs : Shifts σ)
    (hr : Local (normalize r)) (m : ℕ) (c : Space G h) (i : Fin h)
    {j : ℕ} (hj : j < h) :
    ∃ β : MulAut G, ∀ z : G,
      let q := single (advance i (m*j)) (β.symm z)
      let B := initial (σ^m) (r 1) h * c
      let A := timed (σ^m) (pulse (r 1) (r q) j) h * c
      (A * B⁻¹) i = MulAut.conj (initial (σ^m) (r 1) j i) z := by
  obtain ⟨β,hβ⟩ := hs.atTime i (m*j)
  refine ⟨β,fun z => ?_⟩
  dsimp only
  rw [lifted_pulse _ _ _ _ hj,← pow_mul,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,
    Pi.inv_apply,hβ]
  unfold normalize at hr
  rw [hr.read,β.apply_symm_apply,MulAut.conj_apply]

end
end DFA.Rows

/-! A root of a timed row request. We can work with the affine
permutation x ↦ W ρ^P(x) in place of a semidirect product. -/
namespace DFA.Schedule
noncomputable section
open Equiv
variable {G : Type} [Group G] {ρ : MulAut G} {h d P : ℕ} {c : G}

def affine (ρ : MulAut G) (v : G) : Perm G :=
  ρ.toEquiv.trans (Equiv.mulLeft v)

lemma affine_apply (ρ : MulAut G) (v x : G) : affine ρ v x = v * ρ x := rfl

lemma affine_power (ρ : MulAut G) (v x : G) (n : ℕ) :
    (affine ρ v ^ n) x = initial ρ v n * (ρ^n) x := by
  induction n generalizing x with
  | zero => simp [initial,timed]
  | succ n ih =>
    rw [pow_succ,Perm.mul_apply,ih,affine_apply,map_mul,initial_next,pow_succ,
      MulAut.mul_apply,mul_assoc]

lemma power_mod {M : Type} [Monoid M] (a : M) {e n : ℕ}
    (E : a^e=1) (r : n ≡ 1 [MOD e]) : a^n=a := by
  have m : n % orderOf a = 1 % orderOf a := r.of_dvd (orderOf_dvd_of_pow_eq_one E)
  rw [← pow_mod_orderOf a n,m,pow_mod_orderOf,pow_one]

lemma reciprocal {e p : ℕ} (pos : 0<e) (cop : e.Coprime p) :
    ∃ n : ℕ, p*n ≡ 1 [MOD e] := by
  let f : Fin e → Fin e := fun i => ⟨(p*i.val)%e,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact (Nat.ModEq.cancel_left_of_coprime cop (show p*i.val ≡ p*j.val [MOD e]
      from congrArg Fin.val eq)).eq_of_lt_of_lt i.isLt j.isLt
  obtain ⟨n,hn⟩ := Finite.surjective_of_injective inj ⟨1%e,Nat.mod_lt _ pos⟩
  exact ⟨n.val,congrArg Fin.val hn⟩

lemma conjugation_exponent (r : ρ^h = MulAut.conj c) (ex : ∀ x : G, x^d=1) :
    ρ^(h*d) = 1 := by rw [period_pow r,ex,map_one]

lemma affine_exponent (r : ρ^h = MulAut.conj c) (ex : ∀ x : G, x^d=1)
    (W : G) (P : ℕ) : affine (ρ^P) W ^ (h*d*d) = 1 := by
  have hρ : (ρ^P)^(h*d) = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,conjugation_exponent r ex,one_pow]
  have eq : affine (ρ^P) W ^ (h*d) = Equiv.mulLeft (initial (ρ^P) W (h*d)) := by
    ext x
    rw [affine_power,hρ,MulAut.one_apply]
    rfl
  rw [pow_mul,eq]
  have L (v : G) (n : ℕ) : Equiv.mulLeft v ^ n = Equiv.mulLeft (v^n) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ,ih,pow_succ]
      ext x
      rw [Perm.mul_apply]
      exact (mul_assoc _ _ _).symm
  rw [L,ex]
  ext x
  exact one_mul _

lemma row_power (r : ρ^h = MulAut.conj c) (ex : ∀ x : G, x^d=1)
    (W : G) {e : ℕ} (inv : P*e ≡ 1 [MOD h*d*d]) :
    initial ρ (initial (ρ^P) W e) P = W := by
  have er : ρ^(h*d*d)=1 := by rw [pow_mul,conjugation_exponent r ex,one_pow]
  have hf : affine (ρ^P) W ^ e = affine ρ (initial (ρ^P) W e) := by
    ext x
    rw [affine_power,← pow_mul,power_mod ρ er inv,affine_apply]
  have key : affine ρ (initial (ρ^P) W e) ^ P = affine (ρ^P) W := by
    rw [← hf,← pow_mul,Nat.mul_comm]
    exact power_mod _ (affine_exponent r ex W P) inv
  have t := congrArg (fun f : Perm G => f 1) key
  simpa only [affine_power,affine_apply,map_one,mul_one] using t

theorem root_request (r : ρ^h = MulAut.conj c) (ex : ∀ x : G, x^d=1)
    (ph : 0<h) (pd : 0<d) (hp : h.Coprime P) (dp : d.Coprime P) :
    ∃ e, ∀ W : G, initial ρ (initial (ρ^P) W e) P = W := by
  obtain ⟨e,inv⟩ := reciprocal (by positivity : 0<h*d*d) ((hp.symm.mul_right dp.symm).mul_right dp.symm).symm
  exact ⟨e,fun W => row_power r ex W inv⟩

end
end DFA.Schedule

/-! The affine root of a repeated row request has a short evaluation,
even if the modular inverse used to define it is large. -/
namespace DFA.Schedule
noncomputable section
variable {G : Type} [Group G] {ρ : MulAut G} {h : ℕ} {c : G}

lemma product_constant (z : G) (n : ℕ) :
    product (fun _ => z) n = z^n := by
  rw [product,List.map_const',List.length_range,List.prod_replicate]

lemma initial_compress (r : ρ^h = MulAut.conj c) (W : G) (n l : ℕ) :
    initial ρ W (h*n+l) = (initial ρ W h * c)^n * initial ρ W l * (c^n)⁻¹ := by
  have eq : letters ρ (fun _ => W) h c = (fun _ => initial ρ W h * c) := rfl
  rw [initial,with_remainder r,eq,product_constant]
  rfl

lemma stride (r : ρ^h = MulAut.conj c) (P : ℕ) :
    (ρ^P)^h = MulAut.conj (c^P) := by
  rw [← pow_mul,Nat.mul_comm,period_pow r]

def shortRoot (ρ : MulAut G) (W c : G) (h P e : ℕ) :=
  (initial (ρ^P) W h * c^P)^(e/h) * initial (ρ^P) W (e%h) * (c^(P*(e/h)))⁻¹

lemma shortRoot_eq (r : ρ^h = MulAut.conj c) (W : G) (P e : ℕ) :
    shortRoot ρ W c h P e = initial (ρ^P) W e := by
  unfold shortRoot
  rw [pow_mul,← initial_compress (stride r P),Nat.div_add_mod]

theorem repeated_rows (r : ρ^h = MulAut.conj c) {P d : ℕ} (ex : ∀ x : G, x^d=1)
    (ph : 0<h) (pd : 0<d) (hp : h.Coprime P) (dp : d.Coprime P) :
    ∃ e, ∀ W : G, initial ρ (shortRoot ρ W c h P e) P = W := by
  obtain ⟨e,he⟩ := root_request r ex ph pd hp dp
  refine ⟨e,fun W => ?_⟩
  rw [shortRoot_eq r,he]

theorem common_row {I : Type} [Fintype G] {s : MulAut (I → G)} {a : I → G}
    (r : s^h = MulAut.conj a) (m : ℕ) {P : ℕ}
    (ph : 0<h) (hp : h.Coprime P) (gp : (Fintype.card G).Coprime P) :
    ∃ e, ∀ W : I → G, initial (s^m) (shortRoot (s^m) W (a^m) h P e) P = W := by
  have ex (x : I → G) : x^Fintype.card G = 1 := by
    funext i
    rw [Pi.pow_apply,pow_card_eq_one,Pi.one_apply]
  exact repeated_rows (stride r m) ex ph Fintype.card_pos hp gp

end
end DFA.Schedule

/-! A control program over a fixed list of unknown pulses.
The functions of the hidden input are multiplied pointwise, with free
constant group elements at the gaps. Every pulse is used exactly once. -/
namespace DFA.Control
noncomputable section
open Schedule
variable {Y G : Type} [Group G] {V : ℕ → Y → G} {s n m : ℕ} {f g : Y → G}

abbrev fixed (Y : Type) (c : G) : Y → G := Pi.constMonoidHom Y G c

def Can (V : ℕ → Y → G) (s : ℕ) : ℕ → (Y → G) → Prop
  | 0, u => ∃ c : G, u = fixed Y c
  | t+1, u => ∃ v c, Can V s t v ∧ u = v * V (s+t) * fixed Y c

lemma free (V : ℕ → Y → G) (s : ℕ) (z : G) : Can V s 0 (fixed Y z) := ⟨z,rfl⟩

lemma neutral (V : ℕ → Y → G) (s : ℕ) : Can V s 0 1 := free V s 1

lemma next (h : Can V s n f) (z : G) :
    Can V s (n+1) (f * V (s+n) * fixed Y z) := ⟨f,z,h,rfl⟩

lemma nextOne (h : Can V s n f) : Can V s (n+1) (f * V (s+n)) := by
  exact ⟨f,1,h,(mul_one _).symm⟩

lemma Can.right (h : Can V s n f) (z : G) : Can V s n (f * fixed Y z) := by
  cases n with
  | zero =>
    obtain ⟨c,rfl⟩ := h
    exact ⟨c*z,rfl⟩
  | succ n =>
    obtain ⟨v,c,hv,rfl⟩ := h
    rw [mul_assoc]
    exact next hv (c*z)

lemma Can.join (h : Can V s n f) (q : Can V (s+n) m g) :
    Can V s (n+m) (f*g) := by
  induction m generalizing g with
  | zero =>
    obtain ⟨c,rfl⟩ := q
    exact h.right c
  | succ m ih =>
    obtain ⟨v,c,hv,rfl⟩ := q
    rw [← Nat.add_assoc,← mul_assoc,← mul_assoc,Nat.add_assoc s]
    exact next (ih hv) c

lemma Can.left (h : Can V s n f) (z : G) : Can V s n (fixed Y z * f) := by
  simpa only [Nat.zero_add] using (free V s z).join h

lemma Can.same {W : ℕ → Y → G} {t : ℕ} (h : Can V s n f)
    (eq : ∀ i<n, V (s+i) = W (t+i)) : Can W t n f := by
  induction n generalizing f with
  | zero => exact (show ∃ z, f = fixed Y z from h)
  | succ n ih =>
    obtain ⟨v,c,hv,rfl⟩ := h
    rw [eq n (by omega)]
    exact next (ih hv (fun i hi => eq i (by omega))) c

lemma Can.adjust {W : ℕ → Y → G} (h : Can V s n f)
    (eq : ∀ i<n, ∃ c : G, V (s+i) = fixed Y c * W (s+i) * (fixed Y c)⁻¹) :
    Can W s n f := by
  induction n generalizing f with
  | zero => exact (show ∃ z, f = fixed Y z from h)
  | succ n ih =>
    obtain ⟨v,d,hv,rfl⟩ := h
    obtain ⟨c,ec⟩ := eq n (by omega)
    have k := next ((ih hv (fun i hi => eq i (by omega))).right c) (c⁻¹*d)
    rw [ec,← mul_assoc,← mul_assoc,mul_assoc _ (fixed Y c)⁻¹]
    exact k

lemma plain (V : ℕ → Y → G) (s n : ℕ) :
    Can V s n (product (fun i => V (s+i)) n) := by
  induction n with
  | zero => exact neutral _ _
  | succ n ih => rw [product_next]; exact nextOne ih

end
end DFA.Control
