import SWP.S05SimpleGroups.ErrorBounds
import SWP.S05SimpleGroups.PointLists

/-! # Testing element orders by bounded powers -/

namespace SWP.Recognize
open SWP.PositiveWalk SWP.Pure SWP.Cycles SWP.Counting
open SWP.Support (Action)
open SWP.Affine (gp gp_add gp_one gp_mul)
open SWP.Segment (Order)
variable {n d r k l : Nat} {G : FinGroup n} {A : Action G d} {Y : Fin r → Fin n} {x y z s : Fin n}
  {a b c e f g i j u v : Fin d} {p : Three d}

theorem prime_order (prime : Periods.Prime k) :
    Order G x k ↔ x ≠ G.one ∧ gp G x k = G.one := by
  constructor
  · intro h
    refine ⟨fun e => ?_,h.1⟩
    have dv := h.2 1 ((gp_one G x).trans e)
    exact Nat.not_le_of_gt prime.1 (Nat.le_of_dvd (by decide) dv)
  · rintro ⟨live,ret⟩
    obtain ⟨j,pos,eq,inj⟩ := Mixed.first_return G x
    have dv (l) (h : gp G x l = G.one) : j ∣ l := by
      obtain ⟨b,t,le,lt⟩ := Affine.remainder pos l
      rw [le,gp_add,gp_mul,eq,Mixed.gp_unit,G.one_mul] at h
      have e := congrArg Fin.val (inj ⟨t,lt⟩ ⟨0,pos⟩ h)
      change t = 0 at e
      rw [le,e,Nat.add_zero]
      exact Nat.dvd_mul_right _ _
    rcases prime.2 _ (dv k ret) with one|same
    · rw [one,gp_one] at eq
      exact (live eq).elim
    · exact ⟨ret,same ▸ dv⟩

def Allowed (G : FinGroup n) (x : Fin n) :=
  Order G x 1 ∨ Order G x 2 ∨ Order G x 3 ∨ Order G x 5

def Short (G : FinGroup n) (x : Fin n) :=
  gp G x 2 = G.one ∨ gp G x 3 = G.one ∨ gp G x 5 = G.one

theorem two : Periods.Prime 2 := Periods.isPrime_iff.mp (by decide)
theorem three : Periods.Prime 3 := Periods.isPrime_iff.mp (by decide)
theorem five : Periods.Prime 5 := Periods.isPrime_iff.mp (by decide)

theorem allowed : Allowed G x ↔ Short G x := by
  constructor
  · rintro (one|sq|cube|fifth)
    · have e := one.1
      rw [gp_one] at e
      exact .inl (e.symm ▸ Mixed.gp_unit G 2)
    · exact .inl sq.1
    · exact .inr (.inl cube.1)
    · exact .inr (.inr fifth.1)
  · intro h
    by_cases unit : x = G.one
    · exact .inl ⟨(gp_one _ _).trans unit,fun j _ => Nat.one_dvd j⟩
    rcases h with a|b|c
    · exact .inr (.inl ((prime_order two).mpr ⟨unit,a⟩))
    · exact .inr (.inr (.inl ((prime_order three).mpr ⟨unit,b⟩)))
    · exact .inr (.inr (.inr ((prime_order five).mpr ⟨unit,c⟩)))

def test (G : FinGroup n) (Y : Fin r → Fin n) (x : Fin n) :=
  Order G x 3 ∧ ∀ i, Allowed G (G.mul x (conjugate G (Y i) x))

def IsThree (A : Action G d) (x : Fin n) :=
  ∃ p : Three d, ∀ i, A.act x i = p.act i

/-! ## Reading short powers and rotating a triple to a specified point -/

theorem sq (A : Action G d) (x) (i) :
    A.act (gp G x 2) i = A.act x (A.act x i) := by
  rw [gp,gp_one,A.mul]

theorem cube (A : Action G d) (x) (i) :
    A.act (gp G x 3) i = A.act x (A.act x (A.act x i)) := by
  rw [gp,A.mul,sq]

theorem fifth (A : Action G d) (x) (i) :
    A.act (gp G x 5) i = A.act x (A.act x (A.act x (A.act x (A.act x i)))) := by
  rw [gp_add G x 2 3,A.mul,cube,sq]

theorem of_action (A : Action G d) (x) (j) (ret : gp G x j = G.one) (i) :
    A.act (gp G x j) i = i := by rw [ret,A.one]

theorem cube_action (A : Action G d) (h : gp G x 3 = G.one) (i) :
    A.act x (A.act x (A.act x i)) = i :=
  (cube A x i).symm.trans (of_action A x 3 h i)

theorem exact_three (alt : Alternating A) (h : IsThree A x) : Order G x 3 := by
  obtain ⟨p,act⟩ := h
  apply (prime_order three).mpr
  constructor
  · intro e
    have a := (act p.a).trans (cycle_a p.ok)
    rw [e,A.one] at a
    exact p.ok.1 a
  · apply alt.faithful
    intro i
    rw [cube,A.one,act,act,act]
    exact triple_turn _ _

theorem conjugated (h : IsThree A x) (s : Fin n) : IsThree A (conjugate G s x) := by
  obtain ⟨p,act⟩ := h
  exact ⟨⟨_,_,_,Extract.triple_map A s p.ok⟩,act_conjugate (A:=A) (x:=s)
    (a:=p.a) (b:=p.b) (c:=p.c) act⟩

theorem move_first (h : IsThree A x) (mv : A.act x a ≠ a) :
    ∃ b c, Triple a b c ∧ ∀ i, A.act x i = cycle a b c i := by
  obtain ⟨⟨b,c,e,t⟩,act⟩ := h
  change ∀ i, A.act x i = cycle b c e i at act
  by_cases eb : a = b
  · subst a; exact ⟨_,_,t,act⟩
  by_cases ec : a = c
  · subst a; exact ⟨_,_,triple_rotate t,fun i => (act i).trans (Extract.turn t i)⟩
  by_cases ee : a = e
  · subst a; exact ⟨_,_,triple_rotate (triple_rotate t),fun i =>
      (act i).trans ((Extract.turn t i).trans (Extract.turn (triple_rotate t) i))⟩
  exact (mv ((act _).trans (cycle_fixed eb ec ee))).elim

/-! ## Products with two or three common points -/

theorem same (alt : Alternating A) (t : Triple a b c) (u : Triple a b c)
    (act : ∀ i, A.act z i = cycle a b c (cycle a b c i)) : Short G z := by
  have ha : A.act z a = c := by rw [act,cycle_a u,cycle_b]
  have hb : A.act z b = a := by rw [act,cycle_b,cycle_c t]
  have hc : A.act z c = b := by rw [act,cycle_c u,cycle_a t]
  refine .inr (.inl ?_)
  apply alt.faithful
  intro i
  rw [cube,A.one]
  by_cases ia : i = a
  · rw [ia,ha,hc,hb]
  by_cases ib : i = b
  · rw [ib,hb,ha,hc]
  by_cases ic : i = c
  · rw [ic,hc,hb,ha]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ib ic,cycle_fixed ia ib ic]
  rw [fix,fix,fix]

theorem opposite (alt : Alternating A) (t : Triple a b c) (u : Triple a c b)
    (act : ∀ i, A.act z i = cycle a b c (cycle a c b i)) : Short G z := by
  have ha : A.act z a = a := by rw [act,cycle_a u,cycle_c t]
  have hb : A.act z b = b := by rw [act,cycle_c u,cycle_a t]
  have hc : A.act z c = c := by rw [act,cycle_b,cycle_b]
  refine .inl ?_
  apply alt.faithful
  intro i
  rw [sq,A.one]
  by_cases ia : i = a
  · rw [ia,ha,ha]
  by_cases ib : i = b
  · rw [ib,hb,hb]
  by_cases ic : i = c
  · rw [ic,hc,hc]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ic ib,cycle_fixed ia ib ic]
  rw [fix,fix]

theorem first_first (alt : Alternating A) (t : Triple a b c) (u : Triple a b e)
    (ec : e ≠ c)
    (act : ∀ i, A.act z i = cycle a b c (cycle a b e i)) : Short G z := by
  have ha : A.act z a = c := by rw [act,cycle_a u,cycle_b]
  have hb : A.act z b = e := by rw [act,cycle_b,cycle_fixed (Ne.symm u.2.1) (Ne.symm u.2.2) ec]
  have hc : A.act z c = a := by rw [act,cycle_fixed (Ne.symm t.2.1) (Ne.symm t.2.2) (Ne.symm ec),cycle_c t]
  have he : A.act z e = b := by rw [act,cycle_c u,cycle_a t]
  refine .inl ?_
  apply alt.faithful
  intro i
  rw [sq,A.one]
  by_cases ia : i = a
  · rw [ia,ha,hc]
  by_cases ib : i = b
  · rw [ib,hb,he]
  by_cases ic : i = c
  · rw [ic,hc,ha]
  by_cases ie : i = e
  · rw [ie,he,hb]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ib ie,cycle_fixed ia ib ic]
  rw [fix,fix]

theorem last_first (alt : Alternating A) (t : Triple a b c) (u : Triple a c e)
    (eb : e ≠ b)
    (act : ∀ i, A.act z i = cycle a b c (cycle a c e i)) : Short G z := by
  have ha : A.act z a = a := by rw [act,cycle_a u,cycle_c t]
  have hb : A.act z b = c := by rw [act,cycle_fixed (Ne.symm t.1) t.2.2 (Ne.symm eb),cycle_b]
  have hc : A.act z c = e := by rw [act,cycle_b,cycle_fixed (Ne.symm u.2.1) eb (Ne.symm u.2.2)]
  have he : A.act z e = b := by rw [act,cycle_c u,cycle_a t]
  refine .inr (.inl ?_)
  apply alt.faithful
  intro i
  rw [cube,A.one]
  by_cases ia : i = a
  · rw [ia,ha,ha,ha]
  by_cases ib : i = b
  · rw [ib,hb,hc,he]
  by_cases ic : i = c
  · rw [ic,hc,he,hb]
  by_cases ie : i = e
  · rw [ie,he,hb,hc]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ic ie,cycle_fixed ia ib ic]
  rw [fix,fix,fix]

/-! ## A single shared point gives a five-cycle -/

theorem first_last (alt : Alternating A) (t : Triple a b c) (u : Triple a e b)
    (ec : e ≠ c)
    (act : ∀ i, A.act z i = cycle a b c (cycle a e b i)) : Short G z := by
  have ha : A.act z a = e := by rw [act,cycle_a u,cycle_fixed (Ne.symm u.1) u.2.2 ec]
  have hb : A.act z b = b := by rw [act,cycle_c u,cycle_a t]
  have hc : A.act z c = a := by rw [act,cycle_fixed (Ne.symm t.2.1) (Ne.symm ec) (Ne.symm t.2.2),cycle_c t]
  have he : A.act z e = c := by rw [act,cycle_b,cycle_b]
  refine .inr (.inl ?_)
  apply alt.faithful
  intro i
  rw [cube,A.one]
  by_cases ia : i = a
  · rw [ia,ha,he,hc]
  by_cases ib : i = b
  · rw [ib,hb,hb,hb]
  by_cases ic : i = c
  · rw [ic,hc,ha,he]
  by_cases ie : i = e
  · rw [ie,he,hc,ha]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ie ib,cycle_fixed ia ib ic]
  rw [fix,fix,fix]

theorem last_last (alt : Alternating A) (t : Triple a b c) (u : Triple a e c)
    (eb : e ≠ b)
    (act : ∀ i, A.act z i = cycle a b c (cycle a e c i)) : Short G z := by
  have ha : A.act z a = e := by rw [act,cycle_a u,cycle_fixed (Ne.symm u.1) eb u.2.2]
  have hb : A.act z b = c := by rw [act,cycle_fixed (Ne.symm t.1) (Ne.symm eb) t.2.2,cycle_b]
  have hc : A.act z c = b := by rw [act,cycle_c u,cycle_a t]
  have he : A.act z e = a := by rw [act,cycle_b,cycle_c t]
  refine .inl ?_
  apply alt.faithful
  intro i
  rw [sq,A.one]
  by_cases ia : i = a
  · rw [ia,ha,he]
  by_cases ib : i = b
  · rw [ib,hb,hc]
  by_cases ic : i = c
  · rw [ic,hc,hb]
  by_cases ie : i = e
  · rw [ie,he,ha]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ie ic,cycle_fixed ia ib ic]
  rw [fix,fix]

theorem single (alt : Alternating A) (t : Triple a b c) (u : Triple a e f)
    (eb : e ≠ b) (ec : e ≠ c) (fb : f ≠ b) (fc : f ≠ c)
    (act : ∀ i, A.act z i = cycle a b c (cycle a e f i)) : Short G z := by
  have ha : A.act z a = e := by rw [act,cycle_a u,cycle_fixed (Ne.symm u.1) eb ec]
  have hb : A.act z b = c := by rw [act,cycle_fixed (Ne.symm t.1) (Ne.symm eb) (Ne.symm fb),cycle_b]
  have hc : A.act z c = a := by rw [act,cycle_fixed (Ne.symm t.2.1) (Ne.symm ec) (Ne.symm fc),cycle_c t]
  have he : A.act z e = f := by rw [act,cycle_b,cycle_fixed (Ne.symm u.2.1) fb fc]
  have hf : A.act z f = b := by rw [act,cycle_c u,cycle_a t]
  refine .inr (.inr ?_)
  apply alt.faithful
  intro i
  rw [fifth,A.one]
  by_cases ia : i = a
  · rw [ia,ha,he,hf,hb,hc]
  by_cases ib : i = b
  · rw [ib,hb,hc,ha,he,hf]
  by_cases ic : i = c
  · rw [ic,hc,ha,he,hf,hb]
  by_cases ie : i = e
  · rw [ie,he,hf,hb,hc,ha]
  by_cases ixf : i = f
  · rw [ixf,hf,hb,hc,ha,he]
  have fix : A.act z i = i := by rw [act,cycle_fixed ia ie ixf,cycle_fixed ia ib ic]
  rw [fix,fix,fix,fix,fix]

/-! ## All possible products of two three-cycles -/

theorem common (alt : Alternating A) (t : Triple a b c) (u : Triple a e f)
    (act : ∀ i, A.act z i = cycle a b c (cycle a e f i)) : Short G z := by
  by_cases eb : e = b
  · subst e
    by_cases fc : f = c
    · subst f; exact same alt t u act
    exact first_first alt t u fc act
  by_cases ec : e = c
  · subst e
    by_cases fb : f = b
    · subst f; exact opposite alt t u act
    exact last_first alt t u fb act
  by_cases fb : f = b
  · subst f; exact first_last alt t u ec act
  by_cases fc : f = c
  · subst f; exact last_last alt t u eb act
  exact single alt t u eb ec fb fc act

theorem disjoint (alt : Alternating A) (left : gp G x 3 = G.one) (right : gp G y 3 = G.one)
    (apart : ∀ i, ¬ (A.act x i ≠ i ∧ A.act y i ≠ i)) : gp G (G.mul x y) 3 = G.one := by
  have l (i) (h : A.act y i ≠ i) : A.act (G.mul x y) i = A.act y i := by
    rw [A.mul]
    exact Decidable.byContradiction (fun e => apart _ ⟨e,Extract.moves_to h⟩)
  have r (i) (h : A.act x i ≠ i) : A.act (G.mul x y) i = A.act x i := by
    have f : A.act y i = i := Decidable.byContradiction (fun e => apart _ ⟨h,e⟩)
    rw [A.mul,f]
  apply alt.faithful
  intro i
  rw [cube,A.one]
  by_cases hx : A.act x i = i
  · by_cases hy : A.act y i = i
    · have f : A.act (G.mul x y) i = i := by rw [A.mul,hy,hx]
      rw [f,f,f]
    · rw [l i hy,l _ (Extract.moves_to hy),l _ (Extract.moves_to (Extract.moves_to hy))]
      exact cube_action _ right _
  · rw [r i hx,r _ (Extract.moves_to hx),r _ (Extract.moves_to (Extract.moves_to hx))]
    exact cube_action _ left _

theorem product_short (alt : Alternating A) (l : IsThree A x) (r : IsThree A y) :
    Short G (G.mul x y) := by
  rcases casesOf (fun i => A.act x i ≠ i ∧ A.act y i ≠ i) with ⟨a,h,k⟩|apart
  · obtain ⟨b,c,t,f⟩ := move_first l h
    obtain ⟨e,g,u,v⟩ := move_first r k
    exact common alt t u (fun i => by rw [A.mul,v,f])
  · exact .inr (.inl (disjoint alt (exact_three alt l).1 (exact_three alt r).1 apart))

theorem sound (alt : Alternating A) (Y : Fin r → Fin n) (h : IsThree A x) :
    test G Y x :=
  ⟨exact_three alt h,fun i => allowed.mpr (product_short alt h (conjugated h (Y i)))⟩

/-! ## Two distinct orbits and one remaining point -/

structure Orbit (A : Action G d) (x : Fin n) (a b c : Fin d) : Prop where
  tri : Triple a b c
  ab : A.act x a = b
  bc : A.act x b = c
  ca : A.act x c = a

def Away (a b c i : Fin d) := i ≠ a ∧ i ≠ b ∧ i ≠ c

instance awayDec (a b c : Fin d) : DecidablePred (Away a b c) :=
  fun i => inferInstanceAs (Decidable (i ≠ a ∧ i ≠ b ∧ i ≠ c))

theorem orbit (h : gp G x 3 = G.one) (mv : A.act x a ≠ a) :
    Orbit A x a (A.act x a) (A.act x (A.act x a)) := by
  have last := cube_action A h a
  have ne : a ≠ A.act x (A.act x a) := fun e => mv ((congrArg (A.act x) e).trans last)
  exact ⟨⟨Ne.symm mv,ne,Ne.symm (Extract.moves_to mv)⟩,rfl,rfl,last⟩

theorem Orbit.next (o : Orbit A x a b c) (h : Away a b c i) : Away a b c (A.act x i) :=
  ⟨fun e => h.2.2 (A.inj _ _ _ (e.trans o.ca.symm)),
    fun e => h.1 (A.inj _ _ _ (e.trans o.ab.symm)),
    fun e => h.2.1 (A.inj _ _ _ (e.trans o.bc.symm))⟩

theorem Orbit.unique (o : Orbit A x a b c)
    (only : ∀ i, ¬ (Away a b c i ∧ A.act x i ≠ i)) : IsThree A x := by
  refine ⟨⟨a,b,c,o.tri⟩,fun i => ?_⟩
  change A.act x i = cycle a b c i
  by_cases ha : i = a
  · rw [ha,o.ab,cycle_a o.tri]
  by_cases hb : i = b
  · rw [hb,o.bc,cycle_b]
  by_cases hc : i = c
  · rw [hc,o.ca,cycle_c o.tri]
  rw [cycle_fixed ha hb hc]
  exact Decidable.byContradiction (fun e => only i ⟨⟨ha,hb,hc⟩,e⟩)

theorem spare (big : 7 ≤ d) (a b c e f g : Fin d) :
    ∃ u, Away a b c u ∧ Away e f g u := by
  obtain ⟨u,h⟩ := Tuple.outside (Nat.lt_of_le_of_lt (Down.count [a,b,c,e,f,g]) big)
  change u ∉ [a,b,c,e,f,g] at h
  refine ⟨u,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro eq; subst u; exact h (.head _)
  · intro eq; subst u; exact h (.tail _ (.head _))
  · intro eq; subst u; exact h (.tail _ (.tail _ (.head _)))
  · intro eq; subst u; exact h (.tail _ (.tail _ (.tail _ (.head _))))
  · intro eq; subst u; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · intro eq; subst u; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-! ## A conjugating triple through a fixed point forces orders two and three locally -/

abbrev probe (G : FinGroup n) (x s : Fin n) := G.mul x (conjugate G s x)

theorem transport (si : A.act s i = j) (xi : A.act x i = v) :
    A.act (probe G x s) j = A.act x (A.act s v) := by
  rw [← si,probe,conjugate,A.mul,A.mul,A.mul,A.undo,xi]

theorem fixed (o : Orbit A x a b c) (p : Orbit A x e f g)
    (he : Away a b c e) (hf : Away a b c f) (hg : Away a b c g)
    (hu : Away a b c u) (ku : Away e f g u) (fix : A.act x u = u)
    (act : ∀ i, A.act s i = cycle a e u i) : ¬ Short G (probe G x s) := by
  have t : Triple a e u := ⟨Ne.symm he.1,Ne.symm hu.1,Ne.symm ku.1⟩
  have sa := (act a).trans (cycle_a t)
  have su := (act u).trans (cycle_c t)
  have sb := (act b).trans (cycle_fixed (Ne.symm o.tri.1) (Ne.symm he.2.1) (Ne.symm hu.2.1))
  have sc := (act c).trans (cycle_fixed (Ne.symm o.tri.2.1) (Ne.symm he.2.2) (Ne.symm hu.2.2))
  have sf := (act f).trans (cycle_fixed hf.1 (Ne.symm p.tri.1) (Ne.symm ku.2.1))
  have sg := (act g).trans (cycle_fixed hg.1 (Ne.symm p.tri.2.1) (Ne.symm ku.2.2))
  have ab := (transport su fix).trans ((congrArg (A.act x) su).trans o.ab)
  have ba := (transport sb o.bc).trans ((congrArg (A.act x) sc).trans o.ca)
  have cf := (transport sc o.ca).trans ((congrArg (A.act x) sa).trans p.ab)
  have fe := (transport sf p.bc).trans ((congrArg (A.act x) sg).trans p.ca)
  rintro (h|h|h)
  · have r := of_action A _ _ h c
    rw [sq,cf,fe] at r
    exact he.2.2 r
  · have r := of_action A _ _ h a
    rw [cube,ab,ba,ab] at r
    exact o.tri.1 r.symm
  · have r := of_action A _ _ h a
    rw [fifth,ab,ba,ab,ba,ab] at r
    exact o.tri.1 r.symm

/-! ## A five-cycle with a moving point outside its support -/

theorem moving (o : Orbit A x a b c) (p : Orbit A x e f g)
    (he : Away a b c e) (hf : Away a b c f) (hg : Away a b c g)
    (hu : Away a b c u) (ku : Away e f g u) (mv : A.act x u ≠ u)
    (ret : gp G x 3 = G.one) (act : ∀ i, A.act s i = cycle a e f i) :
    ¬ Short G (probe G x s) := by
  have t : Triple a e f := ⟨Ne.symm he.1,Ne.symm hf.1,p.tri.1⟩
  have sa := (act a).trans (cycle_a t)
  have sf := (act f).trans (cycle_c t)
  have sb := (act b).trans (cycle_fixed (Ne.symm o.tri.1) (Ne.symm he.2.1) (Ne.symm hf.2.1))
  have sc := (act c).trans (cycle_fixed (Ne.symm o.tri.2.1) (Ne.symm he.2.2) (Ne.symm hf.2.2))
  have sg := (act g).trans (cycle_fixed hg.1 (Ne.symm p.tri.2.1) (Ne.symm p.tri.2.2))
  have ae := (transport sf p.bc).trans ((congrArg (A.act x) sg).trans p.ca)
  have ec := (transport sa o.ab).trans ((congrArg (A.act x) sb).trans o.bc)
  have cf := (transport sc o.ca).trans ((congrArg (A.act x) sa).trans p.ab)
  rintro (h|h|h)
  · have r := of_action A _ _ h a
    rw [sq,ae,ec] at r
    exact o.tri.2.1 r.symm
  · have r := of_action A _ _ h a
    rw [cube,ae,ec,cf] at r
    exact hf.1 r
  · have rest {i} (l : Away a b c i) (r : Away e f g i) : A.act s i = i :=
      (act i).trans (cycle_fixed l.1 r.1 r.2.1)
    have step {i} (l : Away a b c i) (r : Away e f g i) :
        A.act (probe G x s) i = A.act x (A.act x i) :=
      (transport (rest l r) (x:=x) rfl).trans
        (congrArg (A.act x) (rest (o.next l) (p.next r)))
    have first := step hu ku
    have second := step (o.next hu) (p.next ku)
    have last := step (o.next (o.next hu)) (p.next (p.next ku))
    have turn := cube_action A ret u
    rw [turn] at second last
    have r := of_action A _ _ h u
    rw [fifth,first,last,second,first,last] at r
    exact mv r

end SWP.Recognize
