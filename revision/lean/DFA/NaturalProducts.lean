import DFA.Grid
import DFA.CommonNames
import DFA.Frames
import DFA.NaturalRead

/-!
# Orbits, projections, and products of alternating groups
-/

/-! Powers of conjugation on a small invariant set. Each test
element can use its own short return time. -/
namespace DFA.Signals
noncomputable section
open Classical Selector Sampling Control Rows
variable {G Y : Type} [Group G] {A : Set (Y → G)} {S Z : Set G}
  {m n d b L : ℕ} {x : Y → G} {z : G}

def Stable (Z : Set G) := ∀ z∈Z, ∀ g, MulAut.conj g z ∈ Z

lemma returns [Fintype Z] (stable : Stable Z) (hz : z∈Z)
    (small : Fintype.card Z≤L) (g : G) :
    ∃ i : Fin L, MulAut.conj (g^(i.val+1)) z = z := by
  let f (j : Fin (L+1)) : Z := ⟨MulAut.conj (g^j.val) z,stable z hz _⟩
  have dupe : ∃ i j : Fin (L+1), i.val<j.val ∧ f i=f j := by
    by_contra! bad
    have inj : Function.Injective f := by
      intro i j eq
      apply Fin.ext
      exact le_antisymm (le_of_not_gt (fun l => bad j i l eq.symm))
        (le_of_not_gt (fun l => bad i j l eq))
    have c := (Fintype.card_le_of_injective f inj).trans small
    rw [Fintype.card_fin] at c
    omega
  obtain ⟨i,j,l,e⟩ := dupe
  refine ⟨⟨j.val-i.val-1,by omega⟩,?_⟩
  apply (MulAut.conj (g^i.val)).injective
  rw [← MulAut.mul_apply,← map_mul,← pow_add,
    show i.val+(j.val-i.val-1+1)=j.val by omega]
  exact congrArg Subtype.val e.symm

lemma reduced {g : G} (ret : MulAut.conj (g^n) z = z) (p : ℕ) :
    MulAut.conj (g^(p%n)) z = MulAut.conj (g^p) z := by
  have rep (q) : MulAut.conj (g^(n*q)) z=z := by
    induction q with
    | zero => rw [Nat.mul_zero,pow_zero,map_one,MulAut.one_apply]
    | succ q ih =>
      rw [Nat.mul_succ,pow_add,map_mul,MulAut.mul_apply,ret,ih]
  conv => rhs; rw [← Nat.mod_add_div p n,pow_add,map_mul,MulAut.mul_apply,rep]

lemma return_test (k : Knows A) (pos : 0<m) (h : Cost A m x)
    (test : Tests G b) (z : G) (i : Fin L) :
    Gate A (b*((2*L+2)*m)) (fun y => MulAut.conj (x y^(i.val+1)) z=z) := by
  have one := Cost.letter (k z)
  have c := ((h.pow (i.val+1)).conjugate one).mul one.inv
  have le : 2*(m*(i.val+1))+1+1≤(2*L+2)*m := by
    have hle : m*(i.val+1)≤m*L := Nat.mul_le_mul_left m i.isLt
    rw [Nat.add_mul,Nat.mul_assoc,mul_comm L]
    omega
  have t := test k (by positivity) (c.weaken le)
  apply Eq.mp _ t
  congr 1
  funext y
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,Pi.pow_apply,
    mul_inv_eq_one,MulAut.conj_apply]
  rfl

def orbitPrice (L b d : ℕ) :=
  L*(2*L+d*(4^(0+Nat.clog 2 L+2)*(b*(2*L+2))))

theorem one_orbit [Fintype Z] (k : Knows A) (pos : 0<m) (h : Cost A m x)
    (test : Tests G b) (bp : 0<b) (cl : ClosedTargets S) (diam : Diameter S d)
    (stable : Stable Z) (hz : z∈Z) (small : Fintype.card Z≤L) (p : ℕ) :
    Cost A (orbitPrice L b d*m) (action (x^p) z) := by
  let P (i : Fin L) (y : Y) := MulAut.conj (x y^(i.val+1)) z=z
  have le : Fintype.card (Fin L)≤2^Nat.clog 2 L := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨pick,hit,depth⟩ := choose_first le P
    (input:=Gate A (b*((2*L+2)*m))) (d:=0)
    (fun i => .atom (return_test k pos h test _ i))
    (fun y => returns stable hz small (x y))
  rw [orbitPrice,Nat.mul_assoc]
  have ch : L=Fintype.card (Fin L) := (Fintype.card_fin _).symm
  rw [show L * (_ * m) = Fintype.card (Fin L)*(_ * m) from congrArg (· * (_ * m)) ch]
  refine unique_branch pick _ (fun i => ?_)
  have gate := circuit k (by positivity) cl diam (depth i)
  let j := p%(i.val+1)
  have bound : j≤L := (Nat.mod_lt _ (Nat.succ_pos _)).le.trans i.isLt
  have body := (h.pow j).conjugate (gate z)
  have eq : granted (fun y => pick y=i) (action (x^p) z) =
      x^j * granted (fun y => pick y=i) (fixed Y z) * (x^j)⁻¹ := by
    funext y
    by_cases e : pick y=i
    · have yes := hit y
      rw [e] at yes
      simp only [granted,if_pos e,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply]
      change MulAut.conj ((x^p) y) z = MulAut.conj (x y ^ j) z
      rw [Pi.pow_apply]
      exact (reduced yes p).symm
    simp only [granted,if_neg e,Pi.mul_apply,Pi.inv_apply,mul_one,mul_inv_cancel]
  rw [eq]
  apply body.weaken
  rw [Nat.add_mul (2*L) (d*_) m,Nat.mul_assoc 2 L,mul_comm L m]
  simp only [Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m bound)) le_rfl

end
end DFA.Signals

/-! To enlarge a set carrying all of its 3-cycles, it suffices to
move one extra point into the set without losing points of the desired
support. All choices here are made in sets of size at least eight. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} [Fintype E] [DecidableEq E] {J : Subgroup (Perm E)}
  {U V : Finset E} {x y : E}

def Clique (J : Subgroup (Perm E)) (U : Finset E) :=
  ∀ t : Perm E, t.IsThreeCycle → t.support ⊆ U → t ∈ J

omit [Fintype E] [DecidableEq E] in
lemma spare (size : 8 ≤ U.card) {s : Finset E} (small : s.card ≤ 7) :
    ∃ x ∈ U, x ∉ s :=
  exists_mem_not_mem_of_card_lt_card (by omega)

lemma triangle {a b c : E} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (tri a b c).support = {a,b,c} :=
  support_swap_mul_swap (by simp [ab,ac,bc])

lemma Clique.triangle_mem (cl : Clique J U) {a b c : E} (ha : a∈U) (hb : b∈U) (hc : c∈U)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : tri a b c ∈ J := by
  apply cl _ (tri_cycle ab ac bc)
  rw [triangle ab ac bc]
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

lemma Clique.avoid (cl : Clique J U) (sz : 8 ≤ U.card) (hx : x∈U)
    (s : Finset E) (hs : s.card ≤ 3) :
    ∃ p ∈ J, p.support ⊆ U ∧ ∀ a ∈ s, p a ≠ x := by
  obtain ⟨b,hb,nb⟩ := spare sz (s:=insert x s) (by have := card_insert_le x s; omega)
  obtain ⟨c,hc,nc⟩ := spare sz (s:=insert b (insert x s)) (by
    have := card_insert_le b (insert x s)
    have := card_insert_le x s
    omega)
  simp only [mem_insert,not_or] at nb nc
  have xb := Ne.symm nb.1
  have xc := Ne.symm nc.2.1
  have bc := Ne.symm nc.1
  refine ⟨_,cl.triangle_mem hx hb hc xb xc bc,?_,?_⟩
  · rw [triangle xb xc bc]
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  intro a ha eq
  have m : tri x b c c=x := by simp [tri]
  exact nc.2.2 (((tri x b c).injective (eq.trans m.symm)) ▸ ha)

lemma Clique.move (cl : Clique J V) (sz : 8 ≤ V.card) (hx : x∈V) (hy : y∈V)
    (ne : x≠y) (s : Finset E) (hs : s.card ≤ 3) :
    ∃ p ∈ J, p y=x ∧ ∀ a ∈ s, a≠x → a≠y → p a=a := by
  obtain ⟨z,hz,nz⟩ := spare sz (s:=insert x (insert y s)) (by
    have := card_insert_le y s
    have := card_insert_le x (insert y s)
    omega)
  simp only [mem_insert,not_or] at nz
  have yz := Ne.symm nz.2.1
  have xz := Ne.symm nz.1
  refine ⟨_,cl.triangle_mem hy hx hz ne.symm yz xz,?_,?_⟩
  · rw [tri,Perm.mul_apply,swap_apply_of_ne_of_ne ne.symm yz,swap_apply_left]
  intro a ha ax ay
  apply not_mem_support.mp
  rw [triangle ne.symm yz xz]
  simp [ay,ax,show a≠z from fun e => nz.2.2 (e ▸ ha)]

end
end DFA.Frame

/-! Maximal cliques in the image group. Every other large clique
is contained in the chosen component or disjoint from it. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {J : Subgroup (Perm E)}
  {U V : Finset E} {x y : E}

lemma Clique.add (hu : Clique J U) (hv : Clique J V) (su : 8≤U.card) (sv : 8≤V.card)
    (hx : x∈U) (vx : x∈V) (vy : y∈V) (out : y∉U) : Clique J (insert y U) := by
  intro t ht inc
  have ne : x≠y := fun e => out (e ▸ hx)
  obtain ⟨p,hp,stays,away⟩ := hu.avoid su hx t.support ht.card_support.le
  obtain ⟨q,hq,move,fixed⟩ := hv.move sv vx vy ne (t.support.map p.toEmbedding)
    (by rw [card_map,ht.card_support])
  have land (a : E) (ha : a ∈ t.support) : (q*p) a ∈ U := by
    rw [Perm.mul_apply]
    rcases mem_insert.mp (inc ha) with rfl|h
    · have e : p a=a := not_mem_support.mp (fun m => out (stays m))
      rw [e,move]; exact hx
    have good := (isInvariant_of_support_le stays a).mp h
    rw [fixed (p a) (mem_map.mpr ⟨a,ha,rfl⟩) (away a ha) (fun e => out (e ▸ good))]
    exact good
  have h := hu (q*p*t*(q*p)⁻¹)
    (card_support_eq_three_iff.mp (by rw [card_support_conj,ht.card_support])) (by
      rw [support_conj]
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      exact land b hb)
  have z := J.mul_mem hq hp
  have g := J.mul_mem (J.inv_mem z) (J.mul_mem h z)
  rwa [inv_mul_cancel_right,inv_mul_cancel_left] at g

structure Component (J : Subgroup (Perm E)) (U : Finset E) : Prop where
  size : 8 ≤ U.card
  clique : Clique J U
  maximal : ∀ V, U ⊆ V → Clique J V → V.card ≤ U.card

lemma Component.separate (c : Component J U) (v : Clique J V) (sv : 8≤V.card) :
    V ⊆ U ∨ Disjoint V U := by
  by_cases ne : Disjoint V U
  · exact .inr ne
  obtain ⟨a,ha,hu⟩ := not_disjoint_iff.mp ne
  left
  intro b hb
  by_contra out
  have le := c.maximal _ (subset_insert _ _) (c.clique.add v c.size sv hu ha hb out)
  rw [card_insert_of_not_mem out] at le
  omega

lemma Component.exists_above (v : Clique J V) (sv : 8≤V.card) :
    ∃ U, V ⊆ U ∧ Component J U := by
  let R := (univ : Finset (Finset E)).filter (fun U => V ⊆ U ∧ Clique J U)
  have mem (U : Finset E) : U ∈ R ↔ V ⊆ U ∧ Clique J U := by simp [R]
  have hv : V ∈ R := (mem V).mpr ⟨Subset.rfl,v⟩
  obtain ⟨U,hu,top⟩ := exists_max_image R Finset.card ⟨V,hv⟩
  obtain ⟨sub,cl⟩ := (mem U).mp hu
  exact ⟨U,sub,sv.trans (card_le_card sub),cl,
    fun W le hw => top W ((mem W).mpr ⟨sub.trans le,hw⟩)⟩

end
end DFA.Frame

/-! Evaluation at g and the translated cliques. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}
  {g : Perm E} {t : ℕ}

def point (S : Finset E) (g : Perm E) : system S →* Perm E :=
  (Pi.evalMonoidHom _ g).comp (system S).subtype

def patch (S : Finset E) (g : Perm E) (t : ℕ) := S.map (g^t).toEmbedding

omit [Fintype E] [DecidableEq E] in
lemma patch_size (S : Finset E) (g : Perm E) (t : ℕ) : (patch S g t).card=S.card :=
  card_map _

omit [Fintype E] [DecidableEq E] in
lemma patch_zero (S : Finset E) (g : Perm E) : patch S g 0=S := by
  ext x
  simp [patch]

lemma spot (a : allowed S) :
    (pointwise t a g).support ⊆ patch S g t := by
  change (g^t*a.val*(g^t)⁻¹).support ⊆ _
  rw [support_conj]
  exact map_subset_map.mpr a.property.2

lemma transported {x : Perm E} (sub : x.support ⊆ patch S g t) :
    ((g^t)⁻¹ * x * g^t).support ⊆ S := by
  have e : ((g^t)⁻¹ * x * g^t).support = x.support.map ((g^t)⁻¹).toEmbedding := by
    simpa only [inv_inv] using (support_conj (σ:=(g^t)⁻¹) (τ:=x))
  rw [e]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  obtain ⟨c,hc,rfl⟩ := mem_map.mp (sub hb)
  change (g^t)⁻¹ ((g^t) c) ∈ S
  rwa [Perm.inv_apply_self]

theorem full_patch (S : Finset E) (g : Perm E) (t : ℕ) :
    Clique (point S g).range (patch S g t) := by
  intro x hx sub
  have tr : ((g^t)⁻¹ * x * g^t).IsThreeCycle := by
    rw [← card_support_eq_three_iff]
    simpa only [inv_inv,hx.card_support] using
      (card_support_conj (σ:=(g^t)⁻¹) (τ:=x)).trans hx.card_support
  let c : allowed S := ⟨_,tr.sign,transported sub⟩
  refine MonoidHom.mem_range.mpr ⟨slice S t c,?_⟩
  change g^t*((g^t)⁻¹*x*g^t)*(g^t)⁻¹=x
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

structure Index (S : Finset E) where
  perm : Perm E
  base : Finset E
  ok : Component (point S perm).range base

lemma containing (sz : 8 ≤ S.card) (g : Perm E) (t : ℕ) :
    ∃ i : Index S, i.perm=g ∧ patch S g t ⊆ i.base := by
  obtain ⟨U,sub,ok⟩ := Component.exists_above (full_patch S g t) (by rwa [patch_size])
  exact ⟨⟨g,U,ok⟩,rfl,sub⟩

lemma Index.whole (i : Index S) (sz : 8 ≤ S.card) (t : ℕ) :
    patch S i.perm t ⊆ i.base ∨ Disjoint (patch S i.perm t) i.base :=
  i.ok.separate (full_patch _ _ _) (by rwa [patch_size])

end
end DFA.Frame

/-! Each element acts on each of the chosen components. In that
action a generator is either entirely visible or the identity. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}
  (sz : 8 ≤ S.card) (i : Index S)

lemma quiet {t : ℕ} (off : Disjoint (patch S i.perm t) i.base)
    (c : allowed S) {x : E} (hx : x∈i.base) : pointwise t c i.perm x=x := by
  apply not_mem_support.mp
  exact fun h => disjoint_left.mp off (spot c h) hx

include sz in
lemma stable (u : system S) : ∀ x, x∈i.base ↔ u.val i.perm x∈i.base := by
  apply system_induction (P:=fun z => ∀ x, x∈i.base ↔ z i.perm x∈i.base)
  · intro _; rfl
  · intro a b ha hb x
    exact (hb x).trans (ha _)
  intro t c x
  rcases i.whole sz t with sub|off
  · exact isInvariant_of_support_le ((spot c).trans sub) _
  constructor
  · intro h
    rwa [quiet i off c h]
  intro h
  have e := (pointwise t c i.perm).injective (quiet i off c h)
  rwa [← e]

def restrictTo : system S →* Perm ↥i.base where
  toFun z := (z.val i.perm).subtypePerm (stable sz i z)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma seen (z : system S) (sub : (z.val i.perm).support ⊆ i.base) :
    Perm.ofSubtype (restrictTo sz i z) = z.val i.perm :=
  ofSubtype_subtypePerm (stable sz i z) (fun _ h => sub (mem_support.mpr h))

lemma unseen {t : ℕ} (off : Disjoint (patch S i.perm t) i.base) (c : allowed S) :
    restrictTo sz i (slice S t c)=1 := by
  apply Equiv.ext
  intro x
  exact Subtype.ext (quiet i off c x.property)

lemma sign_on {p : E → Prop} [DecidablePred p] [F : Fintype (Subtype p)]
    (f : Perm (Subtype p)) : sign (ofSubtype f) = sign f := by
  have e : F = Subtype.fintype p := Subsingleton.elim _ _
  subst F
  exact sign_ofSubtype f

lemma sign_seen (t : ℕ) (c : allowed S) :
    sign (restrictTo sz i (slice S t c)) = 1 := by
  rcases i.whole sz t with sub|off
  · rw [← sign_on (restrictTo sz i (slice S t c)),seen sz i (slice S t c) ((spot c).trans sub)]
    change sign ((i.perm)^t*c.val*((i.perm)^t)⁻¹)=1
    rw [map_mul,map_mul,map_inv,c.property.1,mul_one,mul_inv_cancel]
  rw [unseen _ _ off,map_one]

lemma restricted_even (z : system S) : restrictTo sz i z ∈ alternatingGroup ↥i.base := by
  let U := (sign.comp (restrictTo sz i)).ker
  have full : U=⊤ :=
    (stream S).full U (fun t c => MonoidHom.mem_ker.mpr (sign_seen sz i t c))
  exact mem_alternatingGroup.mpr
    (MonoidHom.mem_ker.mp (show z∈U from full.symm ▸ Subgroup.mem_top _))

abbrev Output (i : Index S) := alternatingGroup ↥i.base

def project : system S →* Output i := (restrictTo sz i).codRestrict _ (restricted_even sz i)

lemma visible (z : system S) (sub : (z.val i.perm).support ⊆ i.base) :
    Perm.ofSubtype (project sz i z).val = z.val i.perm :=
  seen sz i _ sub

lemma invisible {t : ℕ} (off : Disjoint (patch S i.perm t) i.base) (c : allowed S) :
    project sz i (slice S t c) = 1 :=
  Subtype.ext (unseen sz i off c)

end
end DFA.Frame

/-! The projected maps cover the alternating groups and are jointly
faithful. Repeated projections are allowed. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt Sampling Subdirect
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}
  (sz : 8 ≤ S.card) (i : Index S)

lemma support_on {p : E → Prop} [DecidablePred p] [F : Fintype (Subtype p)]
    (f : Perm (Subtype p)) : (ofSubtype f).support = f.support.map (Function.Embedding.subtype p) := by
  have e : F = Subtype.fintype p := Subsingleton.elim _ _
  subst F
  exact support_ofSubtype f

lemma visible_cycle (z : system S) (sub : (z.val i.perm).support ⊆ i.base)
    (cyc : (z.val i.perm).IsThreeCycle) : project sz i z ∈ cycles ↥i.base := by
  change (project sz i z).val.IsThreeCycle
  rw [← card_support_eq_three_iff]
  have h := cyc.card_support
  rw [← visible sz i z sub,support_on,card_map] at h
  exact h

lemma lift_cycle {x : Output i} (hx : x ∈ cycles ↥i.base) :
    x ∈ (project sz i).range := by
  let y : Perm E := ofSubtype x.val
  have cy : y.IsThreeCycle := by
    rw [← card_support_eq_three_iff]
    unfold y
    rw [support_on,card_map]
    exact (show x.val.IsThreeCycle from hx).card_support
  have sub : y.support ⊆ i.base := by
    unfold y
    rw [support_on]
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_map.mp ha
    exact b.property
  obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp (i.ok.clique y cy sub)
  refine MonoidHom.mem_range.mpr ⟨z,Subtype.ext ?_⟩
  apply Equiv.ext
  intro a
  apply Subtype.ext
  change point S i.perm z a.val = (x.val a).val
  rw [hz]
  exact ofSubtype_apply_of_mem x.val a.property

theorem onto : Function.Surjective (project sz i) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← Diameter.generates (cycle_diameter (E:=↥i.base))]
  exact (Subgroup.closure_le _).mpr (fun _ h => lift_cycle sz i h)

theorem joint : Joint (project sz) := by
  intro u v agree
  apply Subtype.ext
  funext g
  apply Equiv.ext
  intro x
  by_cases active : ∃ t : ℕ, ∃ a ∈ S, (g^t) a=x
  · obtain ⟨t,a,ha,rfl⟩ := active
    obtain ⟨i,rfl,sub⟩ := containing sz g t
    let y : ↥i.base := ⟨(i.perm^t) a,sub (mem_map.mpr ⟨a,ha,rfl⟩)⟩
    exact congrArg (fun w : Output i => (w.val y).val) (agree i)
  push_neg at active
  rw [fixed_outside active u,fixed_outside active v]

end
end DFA.Frame

/-! Orbit of a conjugate. One distinguished 3-cycle suffices to
force polynomial diameter of any generating set for A_n. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset
variable {G : Type} [Group G] {S : Set G} {v : G}

lemma stable_cone (gen : Subgroup.closure S=⊤) (n : ℕ)
    (stop : cone S (n+1) v ⊆ cone S n v) (g : G) : g*v*g⁻¹ ∈ cone S n v := by
  have h : g ∈ Subgroup.closure S := by rw [gen]; exact Subgroup.mem_top _
  obtain ⟨_,w,rfl,len,hw⟩ := (short_iff _).mp h
  clear h len
  induction w with
  | nil => exact ⟨1,Cost.one _ _,rfl⟩
  | cons x w ih =>
    have cx : Cost S 1 x := by
      rcases hw x List.mem_cons_self with a|a
      · exact Cost.letter a
      · simpa only [inv_inv] using (Cost.letter a).inv
    obtain ⟨p,hp,e⟩ := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
    apply stop
    refine ⟨x*p,(cx.mul hp).weaken (by omega),?_⟩
    rw [List.prod_cons,mul_inv_rev,mul_inv_rev,mul_assoc x p v,mul_assoc x w.prod v,
      mul_assoc x,mul_assoc x (w.prod*v),← mul_assoc (p*v),← mul_assoc (w.prod*v)]
    rw [e]

variable [Fintype G]

def seen (S : Set G) (n : ℕ) (v : G) := univ.filter (· ∈ cone S n v)

lemma cone_growth (gen : Subgroup.closure S=⊤) (v : G) (n : ℕ) :
    (∀ g, g*v*g⁻¹ ∈ cone S n v) ∨ n < (seen S n v).card := by
  induction n with
  | zero =>
    right
    apply card_pos.mpr
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,1,Cost.one _ _,by simp⟩⟩
  | succ n ih =>
    rcases ih with good|large
    · left
      exact fun g => cone_mono S v (Nat.le_succ n) (good g)
    by_cases stop : cone S (n+1) v ⊆ cone S n v
    · exact .inl fun g => cone_mono S v (Nat.le_succ n) (stable_cone gen n stop g)
    right
    have lt : seen S n v ⊂ seen S (n+1) v := by
      constructor
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,cone_mono S v (Nat.le_succ n) (mem_filter.mp hy).2⟩
      intro bad
      exact stop fun z hz => (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ z,hz⟩))).2
    exact lt_of_le_of_lt large (card_lt_card lt)

theorem orbit_length (gen : Subgroup.closure S=⊤) {U : Set G} [Fintype U]
    (contains : conjugates v ⊆ U) (g : G) :
    g*v*g⁻¹ ∈ cone S (Fintype.card U) v := by
  rcases cone_growth gen v (Fintype.card U) with ok|bad
  · exact ok g
  have sub : (↑(seen S (Fintype.card U) v) : Set G) ⊆ U :=
    fun _ h => contains (cone_le _ _ _ (mem_filter.mp h).2)
  let f (x : ↥(seen S (Fintype.card U) v)) : U := ⟨x.val,sub x.property⟩
  have le := Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h))
  rw [Fintype.card_coe] at le
  exact (not_lt_of_ge le bad).elim

end
end DFA.Sampling

namespace DFA.Ranking
noncomputable section
open Classical Equiv Perm Sampling Alt
variable {n : ℕ}

theorem marked_diameter (size : 5 ≤ n) {S : Set (A n)} (gen : Subgroup.closure S=⊤)
    (marked : ∃ t ∈ S, t ∈ cycles (Fin n)) : Diameter S (n*(2*n^3+1)) := by
  obtain ⟨t,ht,cyc⟩ := marked
  have sub : conjugates t ⊆ cycles (Fin n) := by
    rintro _ ⟨g,rfl⟩
    exact cycle_conj cyc g
  intro x
  have dx : Cost (cycles (Fin n)) n x := by
    simpa only [Fintype.card_fin] using cycle_diameter x
  apply dx.bind
  intro u hu
  obtain ⟨g,_,rfl⟩ := reach_cycle (by simpa) cyc hu
  obtain ⟨z,hz,e⟩ := orbit_length gen sub g
  rw [← e]
  exact (hz.weaken (tag_count size)).conjugate (Cost.letter ht)

end
end DFA.Ranking

/-! The alternating case of the product lemma, allowing different
degrees in the different coordinates and inequivalent markings. -/
namespace DFA.Ranking
noncomputable section
open Alt Sampling

def polyDiam (K : ℕ) := K*(2*K^3+1) + K*4

theorem natural_marking {I G : Type} [Group G] {n : I → ℕ}
    {S : Set G} {π : ∀ i, G →* A (n i)} {K : ℕ}
    (lo : ∀ i, 8 ≤ n i) (hi : ∀ i, n i ≤ K)
    (gen : ∀ i, Subgroup.closure (π i '' S) = ⊤)
    (marked : ∀ i, ∃ x ∈ π i '' S, x ∈ cycles (Fin (n i)))
    (diff : ∀ i j : I, i ≠ j →
      ¬ ∃ e : A (n j) ≃* A (n i), ∀ s ∈ S, e (π j s) = π i s) :
    Marking S π (polyDiam K) := by
  letI simple (i : I) : IsSimpleGroup (A (n i)) :=
    alt_simple (by rw [Fintype.card_fin]; exact lo i)
  apply simple_marking _ _ _ diff
  · intro i
    have size := lo i
    have bd := hi i
    apply (marked_diameter (by omega : 5 ≤ n i) (gen i) (marked i)).weaken
    unfold polyDiam
    apply le_trans _ (Nat.le_add_right _ _)
    gcongr
  · intro i v hv
    have ok := alt_class (E:=Fin (n i)) (by rw [Fintype.card_fin]; exact lo i) v hv
    rw [Fintype.card_fin] at ok
    exact ok.weaken ((Nat.mul_le_mul_right 4 (hi i)).trans (Nat.le_add_left _ _))
  · intro i
    have h := lo i
    exact alt_nonab (by rw [Fintype.card_fin]; omega)

end
end DFA.Ranking

/-! The marked diameter estimate for a varying subtype of points.
A coordinate on which a whole translated copy acts sees a 3-cycle. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt Sampling Subdirect Ranking
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}

lemma exists_triple (sz : 8 ≤ S.card) : ∃ c : allowed S, c.val.IsThreeCycle := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,nb⟩ := spare sz (s:={a}) (by simp)
  obtain ⟨c,hc,nc⟩ := spare sz (s:={a,b}) (by
    have := card_insert_le a ({b} : Finset E)
    rw [card_singleton] at this
    omega)
  simp only [mem_insert,mem_singleton,not_or] at nb nc
  have tr := tri_cycle (Ne.symm nb) (Ne.symm nc.1) (Ne.symm nc.2)
  refine ⟨⟨_,tr.sign,?_⟩,tr⟩
  rw [triangle (Ne.symm nb) (Ne.symm nc.1) (Ne.symm nc.2)]
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

lemma tag_bound (sz : 8 ≤ Fintype.card E) : Fintype.card ↥(cycles E) ≤ (Fintype.card E)^3 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card E by omega)
  obtain ⟨b,c,hb,hc,bc⟩ := pick_two {a} (by simp; omega)
  simp only [mem_singleton] at hb hc
  have ht := tri_cycle (Ne.symm hb) (Ne.symm hc) bc
  let t : alternatingGroup E := ⟨_,ht.mem_alternatingGroup⟩
  have cover (x : ↥(cycles E)) : ∃ w : E × E × E, x.val.val=tri w.1 w.2.1 w.2.2 := by
    obtain ⟨g,_,hg⟩ := reach_cycle (by omega) (show t ∈ cycles E from ht) x.property
    refine ⟨(g.val a,g.val b,g.val c),(congrArg Subtype.val hg.symm).trans ?_⟩
    change g.val*tri a b c*g.val⁻¹ = tri (g.val a) (g.val b) (g.val c)
    rw [tri,tri,← mul_assoc,mul_swap_eq_swap_mul g.val a b,mul_assoc _ g.val,
      mul_swap_eq_swap_mul g.val b c,mul_assoc,mul_inv_cancel_right]
  choose w hw using cover
  have inj : Function.Injective w := by
    intro x y e
    exact Subtype.ext (Subtype.ext (by rw [hw,hw,e]))
  apply (Fintype.card_le_of_injective _ inj).trans
  simp only [Fintype.card_prod]
  exact le_of_eq (by ring)

theorem tagged (sz : 8 ≤ Fintype.card E) {A : Set (alternatingGroup E)}
    (gen : Subgroup.closure A=⊤) (mark : ∃ t ∈ A, t ∈ cycles E) :
    Diameter A (Fintype.card E * (2*Fintype.card E^3+1)) := by
  obtain ⟨t,ht,cyc⟩ := mark
  have sub : conjugates t ⊆ cycles E := by
    rintro _ ⟨g,rfl⟩
    exact cycle_conj cyc g
  intro x
  apply Cost.bind (cycle_diameter x)
  intro u hu
  obtain ⟨g,_,rfl⟩ := reach_cycle (by omega) cyc hu
  obtain ⟨z,hz,e⟩ := orbit_length gen sub g
  rw [← e]
  exact (hz.weaken (tag_bound sz)).conjugate (Cost.letter ht)

end
end DFA.Frame

/-! Uniform polynomial diameter on the system of all permutations,
even though the list of projections need not be short. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Alt Sampling Subdirect Ranking
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}

lemma Index.lo (i : Index S) : 8 ≤ Fintype.card ↥i.base := by
  rw [Fintype.card_coe]
  exact i.ok.size

lemma Index.hi (i : Index S) : Fintype.card ↥i.base ≤ Fintype.card E := by
  rw [Fintype.card_coe]
  exact card_le_univ _

instance simple_out (i : Index S) : IsSimpleGroup (Output i) := alt_simple i.lo

lemma some_active {G : Type} [Group G] [Nontrivial G] {A : Set G}
    (gen : Subgroup.closure A=⊤) : ∃ a∈A, a≠1 := by
  by_contra! all
  have sub : Subgroup.closure A ≤ ⊥ :=
    (Subgroup.closure_le _).mpr (fun a h => Subgroup.mem_bot.mpr (all a h))
  obtain ⟨x,hx⟩ := exists_ne (1:G)
  exact hx (Subgroup.mem_bot.mp (sub (gen.symm ▸ Subgroup.mem_top x)))

lemma mark_window (sz : 8≤S.card) (i : Index S) {s n : ℕ}
    (gen : Subgroup.closure (project sz i '' chunk (panel (slice S)) s n)=⊤) :
    ∃ t ∈ project sz i '' chunk (panel (slice S)) s n, t ∈ cycles ↥i.base := by
  obtain ⟨_,⟨_,⟨t,ht,hx⟩,rfl⟩,ne⟩ := some_active gen
  obtain ⟨x,rfl⟩ := MonoidHom.mem_range.mp hx
  rcases i.whole sz (s+t) with sub|off
  · obtain ⟨a,ha⟩ := exists_triple sz
    refine ⟨project sz i (slice S (s+t) a),
      ⟨_,⟨t,ht,MonoidHom.mem_range.mpr ⟨a,rfl⟩⟩,rfl⟩,visible_cycle sz i _ ((spot a).trans sub) ?_⟩
    change ((i.perm)^(s+t)*a.val*((i.perm)^(s+t))⁻¹).IsThreeCycle
    rw [← card_support_eq_three_iff,card_support_conj,ha.card_support]
  exact (ne (invisible sz i off x)).elim

theorem controls (sz : 8≤S.card) {R : ℕ} (card : Fintype.card (system S) ≤ 2^R) (s : ℕ) :
    Controls (chunk (panel (slice S)) s (R+1)) (project sz) (polyDiam (Fintype.card E)) := by
  have gen := (stream S).generates s R card
  refine ⟨joint sz,gen,?_,?_,?_⟩
  · intro i
    have full := image_full gen (project sz i) (onto sz i)
    apply (tagged i.lo full (mark_window sz i full)).weaken
    have le := i.hi
    apply le_trans _ (Nat.le_add_right _ (Fintype.card E*4))
    gcongr
  · intro i x hx
    exact (alt_class i.lo x hx).weaken
      ((Nat.mul_le_mul_right 4 i.hi).trans (Nat.le_add_left _ _))
  intro i
  exact alt_nonab (le_trans (by decide : 4≤8) i.lo)

def framePrice (k : ℕ) := Subdirect.length (logBound k) (polyDiam k)

theorem local_word (sz : S.card=8) (start : ℕ) (u : system S) :
    ∃ c : ℕ → allowed S,
    Schedule.product (fun j => slice S (start+j) (c j)) (framePrice (Fintype.card E))=u :=
  prescribe (log_bound sz) (controls sz.ge (log_bound sz)) start u

end
end DFA.Frame

/-! Equality of a transported cycle to a named cycle in a component.
Only the component containing the names can have nontrivial output.
There a false positive is impossible. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Subdirect
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E}
  (sz : 8 ≤ S.card) (i : Index S)

lemma initial_perm (S : Finset E) (g : Perm E) (c : allowed S) :
    (slice S 0 c).val g = c.val := by
  rw [at_perm,pow_zero,map_one,MulAut.one_apply]

lemma project_respects {x y : system S} (eq : x.val i.perm = y.val i.perm) :
    project sz i x=project sz i y := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Subtype.ext (congrArg (fun p : Perm E => p v.val) eq)

lemma at_member {x y : system S} (eq : project sz i x=project sz i y)
    {b : E} (hb : b ∈ i.base) : x.val i.perm b=y.val i.perm b :=
  congrArg (fun w : Output i => (w.val ⟨b,hb⟩).val) eq

lemma test_on_names (sub : S ⊆ i.base) (a b : allowed S) (ne : a.val ≠ 1) (L : ℕ)
    (eq : project sz i (slice S L b)=project sz i (slice S 0 a)) :
    (slice S L b).val i.perm=a.val := by
  have easy : Perm.ofSubtype (project sz i (slice S 0 a)).val=a.val := by
    rw [visible,initial_perm]
    rw [initial_perm]
    exact a.property.2.trans sub
  rcases i.whole sz L with yes|no
  · have lift := visible sz i (slice S L b) ((spot b).trans yes)
    rw [eq,easy] at lift
    exact lift.symm
  rw [invisible _ _ no] at eq
  rw [← eq] at easy
  exact (ne (easy.symm.trans (map_one _))).elim

lemma relevant (a b : allowed S) (ne : a.val ≠ 1) (L : ℕ)
    (eq : project sz i (slice S L b)=project sz i (slice S 0 a))
    (bad : (slice S L b).val i.perm ≠ a.val) :
    project sz i (slice S 0 b)=1 := by
  rcases i.whole sz 0 with sub|off
  · rw [patch_zero] at sub
    exact (bad (test_on_names sz i sub a b ne L eq)).elim
  exact invisible sz i off b

def chosen (a b : Perm E) (L : ℕ) (g : Perm E) :=
  if MulAut.conj (g^L) b = a then b else 1

lemma conditional_action {a b : allowed S} (ne : a.val≠1) {L : ℕ} {u : system S}
    (ok : Conditional (project sz) (slice S L b) (slice S 0 a) (slice S 0 b) u)
    {x : E} (hx : x∈i.base) :
    u.val i.perm x=chosen a.val b.val L i.perm x := by
  unfold chosen
  split
  · rename_i yes
    have eq := project_respects sz i (x:=slice S L b) (y:=slice S 0 a)
      (by rw [initial_perm,at_perm]; exact yes)
    have e := at_member sz i ((ok i).1 eq) hx
    rwa [initial_perm] at e
  rename_i no
  have e : project sz i u=project sz i 1 := by
    rw [map_one]
    by_cases r : project sz i (slice S L b)=project sz i (slice S 0 a)
    · exact ((ok i).1 r).trans (relevant sz i a b ne L r no)
    exact (ok i).2 r
  exact at_member sz i e hx

end
end DFA.Frame

/-! A tuple can be written in an arbitrary interval of n slots, using
only even constants supported on at most eight points. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Subdirect Schedule Mixed
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E} {n m : ℕ}
  {u v : Perm E → Perm E}

def small (x : Perm E) := sign x=1 ∧ x.support.card ≤ 8

def slots (n : ℕ) (u : Perm E → Perm E) :=
  ∀ start, ∃ c : ℕ → Perm E, (∀ i<n, small (c i)) ∧
    product (fun i => diag (Perm E) (start+i) (c i)) n=u

lemma idle (n : ℕ) : slots (E:=E) n 1 := by
  intro start
  exact ⟨fun _ => 1,fun _ _ => ⟨map_one _,by simp⟩,by simp [product]⟩

lemma slots.mul (hu : slots n u) (hv : slots m v) : slots (n+m) (u*v) := by
  intro start
  obtain ⟨a,ha,ea⟩ := hu start
  obtain ⟨b,hb,eb⟩ := hv (start+n)
  let c := fun j => if j<n then a j else b (j-n)
  refine ⟨c,?_,?_⟩
  · intro j hj
    unfold c
    split
    · exact ha _ ‹_›
    exact hb _ (by omega)
  rw [Control.prod_join]
  have head : product (fun i => diag (Perm E) (start+i) (c i)) n=u := by
    apply Eq.trans _ ea
    exact Control.prod_agree fun i hi => by simp only [c,if_pos hi]
  rw [head,← eb]
  apply congrArg (u * ·)
  apply Control.prod_agree
  intro i _
  simp only [c,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceIte,Nat.add_sub_cancel_left,
    Nat.add_assoc]

lemma slots.pad (hu : slots n u) (le : n≤m) : slots m u := by
  simpa only [Nat.add_sub_of_le le,mul_one] using hu.mul (idle (m-n))

lemma extract (sz : S.card=8) (z : system S) :
    slots (framePrice (Fintype.card E)) z.val := by
  intro start
  obtain ⟨c,e⟩ := local_word sz start z
  refine ⟨fun i => (c i).val,
    fun i _ => ⟨(c i).property.1,(card_le_card (c i).property.2).trans sz.le⟩,?_⟩
  have project := congrArg (system S).subtype e
  rw [product,MonoidHom.map_list_prod,List.map_map] at project
  exact project

theorem conditional_cycle (sz : S.card=8) (a b : allowed S) (ne : a.val ≠ 1) (L : ℕ) :
    slots (framePrice (Fintype.card E)) (chosen a.val b.val L) := by
  obtain ⟨w,ok⟩ := (controls sz.ge (log_bound sz) 0).conditional
    (slice S L b) (slice S 0 a) (slice S 0 b)
  suffices w.val=chosen a.val b.val L from this ▸ extract sz w
  funext g
  apply Equiv.ext
  intro x
  by_cases active : ∃ t : ℕ, ∃ p ∈ S, (g^t) p=x
  · obtain ⟨t,p,hp,rfl⟩ := active
    obtain ⟨i,rfl,sub⟩ := containing sz.ge g t
    exact conditional_action sz.ge i ne ok (sub (mem_map.mpr ⟨p,hp,rfl⟩))
  push_neg at active
  rw [fixed_outside active w,chosen]
  split
  · exact (not_mem_support.mp (fun h => active 0 x (b.property.2 h) (by simp))).symm
  rfl

end
end DFA.Frame
