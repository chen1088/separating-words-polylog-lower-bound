import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S06FactorActions.Dictionaries.AltInvertTrial

/-! # Inverting an arbitrary word on the success set of a dictionary -/

namespace SWP.AltInvert
open SWP.PositiveWalk SWP.Sampling SWP.Pure
open SWP.Probability.StopLaw (Atom)
open SWP.Support (Action)
open SWP.Gate (Bound)
variable {n d b h l s a k r j t Q D R B u v e : Nat} {G : FinGroup n} {A : Action G d}
  {S : Fin a → Fin n}
set_option exponentiation.threshold 1000

section
open SWP.WordMerge (Coefficients arity ShortCoefficients)
variable {U I : Dictionary a b} {C : Coefficients b}

abbrev Program (a : Nat) := PositiveWord a → PositiveWord a

def Respects (G : FinGroup n) (S : Fin a → Fin n) (P : Program a) :=
  ∀ z y, evalPositive G S z = evalPositive G S y →
    evalPositive G S (P z) = evalPositive G S (P y)

def Inverts (G : FinGroup n) (S : Fin a → Fin n) (P : Program a) :=
  ∀ z, evalPositive G S (P z) = G.inv (evalPositive G S z)

def slots (U I : Dictionary a b) (z : PositiveWord a) : List (SignedWord b) → PositiveWord a
  | [] => []
  | c::cs => z ++ (render U I c ++ slots U I z cs)

def tmpl (C : Coefficients b) (U I : Dictionary a b) (z : PositiveWord a) :=
  render U I C.1 ++ slots U I z C.2

theorem slot_value (G : FinGroup n) (S : Fin a → Fin n) (U I : Dictionary a b)
    (z : PositiveWord a) (cs : List (SignedWord b)) :
    evalPositive G S (slots U I z cs) =
      WordMerge.product G (fun c => evalPositive G S (render U I c)) (evalPositive G S z) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [slots,word_eval_append,word_eval_append,ih,WordMerge.product]

theorem respects (G : FinGroup n) (S : Fin a → Fin n) (C : Coefficients b) (U I : Dictionary a b) :
    Respects G S (tmpl C U I) := by
  intro z y eq
  rw [tmpl,tmpl,word_eval_append,word_eval_append,slot_value,slot_value,eq]

theorem template_inv (good : WordMerge.Mixed G (val G S U) C) (ok : Correct G S U I) :
    Inverts G S (tmpl C U I) := by
  have same (z) (cs : List (SignedWord b)) :
      evalPositive G S (slots U I z cs) =
        WordMerge.product G (evalWord G (val G S U)) (evalPositive G S z) cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [slots,word_eval_append,word_eval_append,ih,renders ok,WordMerge.product]
  intro z
  symm
  apply inv_eq_of_mul_eq_one
  rw [tmpl,word_eval_append,same,renders ok]
  exact good _

theorem slots_cost (su : Small U u) (si : Small I u) (z : PositiveWord a)
    (cs : List (SignedWord b)) (cost : ∀ c ∈ cs, c.length ≤ s) :
    (slots U I z cs).length ≤ cs.length*(z.length+s*u) := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have small := Nat.le_trans (render_length su si c)
      (Nat.mul_le_mul_right _ (cost c (List.Mem.head _)))
    rw [slots,List.length_append,List.length_append,← Nat.add_assoc,
      List.length_cons,Nat.succ_mul,Nat.add_comm (cs.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_left small _) (ih (fun _ h => cost _ (.tail _ h)))

def Linear (P : Program a) (r s u : Nat) :=
  ∀ z, (P z).length ≤ r*(z.length+s*u)

theorem linear (su : Small U u) (si : Small I u) (cost : ShortCoefficients C s) :
    Linear (tmpl C U I) (arity C) s u := by
  intro z
  have small := Nat.le_trans (render_length su si C.1)
    (Nat.mul_le_mul_right _ (cost _ (List.Mem.head _)))
  rw [tmpl,List.length_append,arity,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (slots_cost su si z _ (fun _ h => cost _ (.tail _ h)))
    (Nat.le_trans small (Nat.le_add_left _ _))

end

section
variable {P R : Program a}

/-! ## Merging two inverse templates with different success sets -/

def combine (P R : Program a) (z : PositiveWord a) :=
  P (R z ++ z) ++ R (z ++ P [])

theorem combine_ok (p : Respects G S P) (q : Respects G S R)
    (good : Inverts G S P ∨ Inverts G S R) :
    Inverts G S (combine P R) := by
  intro z
  rw [combine,word_eval_append]
  rcases good with ok|ok
  · have e : evalPositive G S (z ++ P []) = evalPositive G S z := by
      rw [word_eval_append,ok,evalPositive,inv_one,G.mul_one]
    rw [q _ _ e,ok,word_eval_append,inv_mul_rev,G.mul_assoc,G.inv_mul,G.mul_one]
  have e : evalPositive G S (R z ++ z) = evalPositive G S [] := by
    rw [word_eval_append,ok,G.inv_mul,evalPositive]
  rw [p _ _ e,ok,word_eval_append,inv_mul_rev,← G.mul_assoc,G.mul_inv,G.one_mul]

def step (r s) := r*(1+s)
def factor (r s) := 2*(r*(step r s+1+s))

theorem Linear.price (p : Linear P r s u) {z : PositiveWord a} (len : z.length ≤ b*u) :
    (P z).length ≤ r*(b+s)*u := by
  rw [Nat.mul_assoc r,Nat.add_mul]
  exact Nat.le_trans (p z) (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _))

theorem combine_length (p : Linear P r s u) (q : Linear R r s u) {z : PositiveWord a}
    (len : z.length ≤ u) : (combine P R z).length ≤ factor r s*u := by
  have single : z.length ≤ 1*u := by rw [Nat.one_mul]; exact len
  have first : (R z++z).length ≤ (step r s+1)*u := by
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (q.price single) len
  have last : (z++P []).length ≤ (step r s+1)*u := by
    rw [List.length_append,Nat.add_comm,Nat.succ_mul]
    exact Nat.add_le_add (p.price (b:=1) (Nat.zero_le _)) len
  rw [combine,List.length_append,factor,Nat.mul_assoc 2,Nat.two_mul]
  exact Nat.add_le_add (p.price first) (q.price last)

theorem union {U V I J : Dictionary a b} {C : WordMerge.Coefficients b}
    (low : 10 ≤ d) (le : d ≤ Q) (alt : Alternating A)
    (mixed : Inverse.Good (Inverse.Natural b Q) C)
    (good : Ready A S U I ∨ Ready A S V J) :
    Inverts G S (combine (tmpl C U I) (tmpl C V J)) := by
  apply combine_ok (respects _ _ _ _ _) (respects _ _ _ _ _)
  rcases good with h|h
  · exact Or.inl (template_inv (mixed _ G _ ⟨d,A,low,le,alt,h.1⟩) h.2)
  exact Or.inr (template_inv (mixed _ G _ ⟨d,A,low,le,alt,h.1⟩) h.2)

theorem invert {L : Dictionary a b} (h : Inverts G S P) :
    Correct G S L (fun i => P (L i)) := fun i => h (L i)

end

section
variable {U V I J : Dictionary a b}

/-! ## Preserving width and rebuilding both signs at a parent -/

def Includes (L : Dictionary a l) (U : Dictionary a b) := ∀ i, ∃ j, L j = U i

theorem Includes.cover {L : Dictionary a l} (sub : Includes L U)
    (h : Error.Covers A (val G S U)) : Error.Covers A (val G S L) := by
  intro c
  obtain ⟨i,hi⟩ := h c
  obtain ⟨j,e⟩ := sub i
  exact ⟨j,fun x => by rw [val,e]; exact hi x⟩

theorem stack (su : Small U u) (sv : Small V u) :
    ∃ L : Dictionary a (2*b), Small L u ∧ Includes L U ∧ Includes L V := by
  obtain ⟨p⟩ := Gain.pairs 2 b
  let L := fun z => if (p.left z).val = 0 then U (p.right z) else V (p.right z)
  refine ⟨L,?_,?_,?_⟩
  · intro z
    unfold L
    split
    · exact su _
    exact sv _
  · intro i
    refine ⟨Extract.pack (⟨0,by decide⟩ : Fin 2) i,?_⟩
    unfold L
    rw [p.fst,p.snd]; rfl
  intro i
  refine ⟨Extract.pack (⟨1,by decide⟩ : Fin 2) i,?_⟩
  unfold L
  rw [p.fst,p.snd]; rfl

def stage (Q r : Nat) := Q^Naming.naturalExp (1+r)*(1+factor (Q^395) (Q^Naming.naturalExp r))

theorem parent (big : 10 ≤ Q) (fit : width Q ≤ Q^r)
    {U V I J : Dictionary a (width Q)}
    (su : Small U u) (si : Small I u) (sv : Small V u) (sj : Small J u) :
    ∃ L R : Dictionary a (width Q), Small L (stage Q r*u) ∧ Small R (stage Q r*u) ∧
      ∀ n (G : FinGroup n) (S : Fin a → Fin n) d (A : Action G d),
        10 ≤ d → d ≤ Q → Alternating A →
        Ready A S U I ∨ Ready A S V J → Ready A S L R := by
  obtain ⟨B,sb,left,right⟩ := stack su sv
  have two := Nat.le_trans (show 2 ≤ 10 by decide) big
  have more : 2*width Q ≤ Q^(1+r) := by
    rw [Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul two fit
  obtain ⟨C,eq,short,mixed⟩ := Inverse.natural_names big fit
  obtain ⟨W,len,found⟩ := names big more
  let P := combine (tmpl C U I) (tmpl C V J)
  let neg := fun i => P (B i)
  let f := factor (Q^395) (Q^Naming.naturalExp r)
  have size : Small neg (f*u) := by
    intro i
    have l := combine_length (linear su si short) (linear sv sj short) (sb i)
    rw [eq] at l
    exact l
  have sz (w : SignedWord (2*width Q)) (bound : w.length ≤ Q^Naming.naturalExp (1+r)) :
      (render B neg w).length ≤ stage Q r*u := by
    have e : (1+f)*u = u+f*u := by rw [Nat.add_mul,Nat.one_mul]
    have hb := sb.mono (Nat.le_trans (Nat.le_add_right u (f*u)) (Nat.le_of_eq e.symm))
    have hn := size.mono (Nat.le_trans (Nat.le_add_left (f*u) u) (Nat.le_of_eq e.symm))
    rw [stage,Nat.mul_assoc]
    exact Nat.le_trans (render_length hb hn w) (Nat.mul_le_mul_right _ bound)
  refine ⟨fun i => render B neg (W i),fun i => render B neg (CosetWords.inverse (W i)),
    fun i => sz _ (len i),fun i => sz _ (by rw [CosetWords.inverse_length]; exact len i),?_⟩
  intro n G S d A low le alt good
  have hit := good.elim (fun h => left.cover h.1) (fun h => right.cover h.1)
  have ok : Correct G S B neg := invert (union low le alt mixed good)
  constructor
  · intro c
    obtain ⟨i,hi⟩ := found n G _ d A low le alt hit c
    refine ⟨i,?_⟩
    change ∀ x, A.act (evalPositive G S (render B neg (W i))) x = _
    rw [renders ok]
    exact hi
  intro i
  change evalPositive G S (render B neg (CosetWords.inverse (W i))) =
    G.inv (evalPositive G S (render B neg (W i)))
  rw [renders ok,renders ok,CosetWords.eval_inverse]

end

/-! ## A balanced tree over the batches, including empty branches -/

def price (a Q D r k t : Nat) :=
  (stage Q r)^t * (2^(Inverse.naturalScale r*(k*k))*(initial a Q D+1))

def Hit (A : Action G d) (S : Fin a → Fin n) (Q D : Nat) (rows : List (List (Atom a))) :=
  ∃ us ∈ rows, Success A S Q D us

theorem tree (big : 10 ≤ Q) (fit : width Q ≤ Q^r) (bits : Q ≤ 2^k)
    {rows : List (List (Atom a))} (short : ∀ us ∈ rows, Short Q D us)
    (few : rows.length ≤ 2^t) :
    ∃ U I : Dictionary a (width Q), Small U (price a Q D r k t) ∧ Small I (price a Q D r k t) ∧
      ∀ n (G : FinGroup n) (S : Fin a → Fin n) d (A : Action G d),
      10 ≤ d → d ≤ Q → Alternating A → SignedDiameterLe G S D →
      Hit A S Q D rows → Ready A S U I := by
  induction t generalizing rows with
  | zero =>
    rw [price,Nat.pow_zero,Nat.one_mul]
    cases rows with
    | nil =>
      refine ⟨fun _ => [],fun _ => [],fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,?_⟩
      rintro _ _ _ _ _ _ _ _ _ ⟨_,mem,_⟩
      exact (List.not_mem_nil mem).elim
    | cons us rest =>
      cases rest with
      | cons v vs => exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) few).elim
      | nil =>
        obtain ⟨U,su,good⟩ := list (short us (.head _))
        have su' := su.mono (Nat.le_succ _)
        obtain ⟨I,si,ok⟩ := leaf big fit bits su'
        refine ⟨U,I,su'.mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),si,?_⟩
        rintro n G S d A low le alt dia ⟨x,mem,hit⟩
        cases mem with
        | head =>
          have cover := good n G S d A low dia hit
          exact ⟨cover,ok n G S d A low le alt cover⟩
        | tail _ h => exact (List.not_mem_nil h).elim
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_two] at few
    obtain ⟨left,right,rfl,sl,sr⟩ := Signature.halve rows few
    obtain ⟨U,I,su,si,x⟩ := ih (fun _ h => short _ (Sampling.mem_append_left h _)) sl
    obtain ⟨V,J,sv,sj,y⟩ := ih (fun _ h => short _ (Sampling.mem_append_right _ h)) sr
    obtain ⟨L,R,ls,rs,ok⟩ := parent big fit su si sv sj
    have e : price a Q D r k (t+1) = stage Q r * price a Q D r k t := by
      unfold price
      rw [Nat.pow_succ,Nat.mul_comm (_^t),Nat.mul_assoc]
    rw [e]
    refine ⟨L,R,ls,rs,?_⟩
    rintro n G S d A low le alt dia ⟨us,mem,hit⟩
    apply ok n G S d A low le alt
    rcases List.mem_append.mp mem with h|h
    · exact Or.inl (x n G S d A low le alt dia ⟨us,h,hit⟩)
    exact Or.inr (y n G S d A low le alt dia ⟨us,h,hit⟩)

/-! ## One simultaneous inverse per letter, including trivial evaluations -/

def Allowed (G : FinGroup n) (S : Fin a → Fin n) (Q D : Nat) :=
  (∀ i, S i = G.one) ∨
    ∃ d, ∃ A : Action G d, 10 ≤ d ∧ d ≤ Q ∧ Alternating A ∧ SignedDiameterLe G S D

def cost (a Q D r k t : Nat) :=
  step (Q^395) (Q^Naming.naturalExp r) * price a Q D r k t

def Valid (Q D : Nat) (P : Dictionary a a) :=
  ∀ n (G : FinGroup n) (S : Fin a → Fin n), Allowed G S Q D →
    ∀ i, evalPositive G S (P i) = G.inv (S i)

theorem trivial_input (e : ∀ i, S i = G.one) (w : PositiveWord a) :
    evalPositive G S w = G.one := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalPositive,e,ih,G.one_mul]

theorem price_pos (a D r k t) (pq : 0 < Q) : 0 < price a Q D r k t := by
  have st : 0 < stage Q r := Nat.mul_pos (Nat.pow_pos pq)
    (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _))
  exact Nat.mul_pos (Nat.pow_pos st) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))

theorem root (big : 10 ≤ Q) (pd : 0 < D) (fit : width Q ≤ Q^r)
    (bits : Q ≤ 2^k) (depth : total a Q ≤ 2^t) :
    ∃ P : Dictionary a a, Small P (cost a Q D r k t) ∧ Valid Q D P := by
  obtain ⟨rows,len,short,all⟩ := sampling a big pd
  obtain ⟨U,I,su,si,ok⟩ := tree big fit bits short (Nat.le_trans (Nat.le_of_eq len) depth)
  obtain ⟨C,eq,small,mixed⟩ := Inverse.natural_names big fit
  refine ⟨fun i => tmpl C U I [i],?_,?_⟩
  · intro i
    have le : [i].length ≤ 1*price a Q D r k t := by
      rw [Nat.one_mul]
      exact price_pos _ _ _ _ _ (Nat.lt_of_lt_of_le (by decide) big)
    have bound := (linear su si small).price le
    rw [eq] at bound
    exact bound
  intro n G S allow i
  rcases allow with h|⟨d,A,low,le,alt,dia⟩
  · rw [trivial_input h,h,inv_one]
  have ready := ok n G S d A low le alt dia (all n G S d A low le alt)
  have law := mixed n G _ ⟨d,A,low,le,alt,ready.1⟩
  have ans := template_inv law ready.2 [i]
  rw [evalPositive,evalPositive,G.mul_one] at ans
  exact ans

section
variable {K : Nat}

/-! ## Polynomial bounds on width, number of leaves and cost of a level -/

def depthExp (h : Nat) := 1+(1+(2+h)+1+0+1)
def initialExp (h : Nat) := (3+1+0+1)+(1+(h+0+1)+(2+0+1)+((2+(6+1*4)+h)+(2+(6+1*4)+h)))+0+1
def stepExp (r : Nat) := 395+(0+Naming.naturalExp r+1)
def stageExp (r : Nat) := Naming.naturalExp (1+r)+
  (0+(1+(395+(stepExp r+0+1+Naming.naturalExp r+1)))+1)

theorem width_bound (big : 2 ≤ Q) : Bound Q 18 (width Q) := by
  have q := Naming.unit_bound Q
  have one : Bound Q 0 1 := .num big (by decide)
  have two : Bound Q 1 2 := .num big (by decide)
  have sixty : Bound Q 6 60 := .num big (by decide)
  have ra := sixty.prod (q.exp 4)
  have ts := two.prod ((((q.prod q).prod q).plus one big))
  exact ((two.prod ra).prod ts).prod (q.plus one big)

theorem parameters (big : 2 ≤ K) (le : Q ≤ K) (letters : a ≤ K^h) (diam : D ≤ K^h) :
    Bound K (depthExp h) (total a Q) ∧ Bound K (initialExp h) (initial a Q D+1) := by
  have q : Bound K 1 Q := ⟨Nat.le_trans le (Naming.unit_bound K).le⟩
  have sa : Bound K h a := ⟨letters⟩
  have sd : Bound K h D := ⟨diam⟩
  have one : Bound K 0 1 := .num big (by decide)
  have two : Bound K 1 2 := .num big (by decide)
  have four : Bound K 2 4 := .num big (by decide)
  have six : Bound K 3 6 := .num big (by decide)
  have sixty : Bound K 6 60 := .num big (by decide)
  have ra := sixty.prod (q.exp 4)
  have v := (four.prod ra).prod sd
  have lim := ((two.prod (sa.plus one big)).prod ((q.prod q).plus one big)).prod (v.prod v)
  exact ⟨two.prod ((q.plus ((q.prod q).prod sa) big).plus one big),
    (((six.prod q).plus one big).prod lim).plus one big⟩

theorem rates (big : 2 ≤ Q) (r) : Bound Q (stepExp r) (step (Q^395) (Q^Naming.naturalExp r)) ∧
    Bound Q (stageExp r) (stage Q r) := by
  have one : Bound Q 0 1 := .num big (by decide)
  have two : Bound Q 1 2 := .num big (by decide)
  have ar : Bound Q 395 (Q^395) := ⟨Nat.le_refl _⟩
  have co : Bound Q (Naming.naturalExp r) (Q^Naming.naturalExp r) := ⟨Nat.le_refl _⟩
  have pair : Bound Q (Naming.naturalExp (1+r)) (Q^Naming.naturalExp (1+r)) := ⟨Nat.le_refl _⟩
  have st := ar.prod (one.plus co big)
  have fac := two.prod (ar.prod ((st.plus one big).plus co big))
  exact ⟨st,pair.prod (one.plus fac big)⟩

end

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_positive ceilLog_mono)
variable {K p q c x y : Nat}

/-! ## Paying one polynomial in Q per level of the balanced tree -/

theorem scaled (h : Bound Q r x) (bits : Q ≤ 2^q) (le : q ≤ p) :
    Bound 2 (r*p) x := by
  have upper := Nat.le_trans h.le (Nat.pow_le_pow_left bits _)
  rw [← Nat.pow_mul,Nat.mul_comm q r] at upper
  exact ⟨Nat.le_trans upper (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le))⟩

theorem times (hx : Bound 2 (r*p) x) (hy : Bound 2 (s*p) y) :
    Bound 2 ((r+s)*p) (x*y) := by
  rw [Nat.add_mul]
  exact hx.prod hy

theorem levels (h : Bound Q r x) (bits : Q ≤ 2^q) (p s : Nat) :
    Bound 2 ((r*s)*(p*q)) (x^(p*s)) := by
  have out := scaled (h.exp (p*s)) bits (Nat.le_refl _)
  rw [Nat.mul_comm p s,← Nat.mul_assoc r s,Nat.mul_assoc] at out
  rw [Nat.mul_comm s p] at out
  exact out

def scale (r h : Nat) :=
  stepExp r+(stageExp r*depthExp h+(Inverse.naturalScale r+initialExp h))

theorem estimate (big : 2 ≤ Q) (le : Q ≤ K) (letters : a ≤ K^h) (diam : D ≤ K^h) (r : Nat) :
    total a Q ≤ 2^(ceilLog K*depthExp h) ∧
      cost a Q D r (ceilLog Q) (ceilLog K*depthExp h) ≤ 2^(scale r h*(ceilLog K*ceilLog Q)) := by
  have bits := (ceilLog_spec K).1
  have pq := ceilLog_positive big
  have small := ceilLog_mono le
  obtain ⟨cnt,base⟩ := parameters (Nat.le_trans big le) le letters diam
  have fit := Nat.le_trans cnt.le (Nat.pow_le_pow_left bits _)
  rw [← Nat.pow_mul] at fit
  have pb := Nat.le_mul_of_pos_right (ceilLog K) pq
  obtain ⟨root,st⟩ := rates big r
  have cr := scaled root (ceilLog_spec Q).1 (Nat.le_trans small pb)
  have ct := levels st (ceilLog_spec Q).1 (ceilLog K) (depthExp h)
  have ci := scaled base bits pb
  have cv : Bound 2 (Inverse.naturalScale r*(ceilLog K*ceilLog Q))
      (2^(Inverse.naturalScale r*(ceilLog Q*ceilLog Q))) :=
    ⟨Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small))⟩
  exact ⟨fit,(times cr (times ct (times cv ci))).le⟩

end

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {K : Nat}

/-! ## Lemma 6.25, simultaneous positive inversion for alternating evaluations -/

theorem Allowed.weaken (p : Allowed G S Q D) (le : D ≤ t) : Allowed G S Q t := by
  rcases p with quiet|⟨d,A,big,fit,alt,dia⟩
  · exact Or.inl quiet
  refine Or.inr ⟨d,A,big,fit,alt,?_⟩
  intro g
  obtain ⟨w,len,eq⟩ := dia g
  exact ⟨w,Nat.le_trans len le,eq⟩

def limit (K Q h : Nat) := 2^(scale 18 h*(ceilLog K*ceilLog Q))

/-- K bounds the ambient size, Q the alternating degrees, K^h both
the alphabet size and signed diameter. Every allowed evaluation of the
same alphabet uses exactly the same family of positive inverse words. -/
theorem inversion (big : 10 ≤ Q) (le : Q ≤ K) (letters : a ≤ K^h) :
    ∃ P : Dictionary a a, Small P (limit K Q h) ∧ Valid Q (K^h) P := by
  have two := Nat.le_trans (show 2 ≤ 10 by decide) big
  have pos := Nat.lt_of_lt_of_le (show 0 < 2 by decide) (Nat.le_trans two le)
  obtain ⟨depth,cost⟩ := estimate two le letters (Nat.le_refl (K^h)) 18
  obtain ⟨P,len,good⟩ := root big (Nat.pow_pos pos) (width_bound two).le
    (ceilLog_spec Q).1 depth
  exact ⟨P,len.mono cost,good⟩

theorem simultaneous (big : 10 ≤ Q) (le : Q ≤ K) (letters : a ≤ K^h) (diam : D ≤ K^h) :
    ∃ P : WordMerge.Candidate a, (∀ i, (P i).length ≤ limit K Q h) ∧
      ∀ n (G : FinGroup n) (S : Fin a → Fin n), Allowed G S Q D → WordMerge.Succeeds G S P := by
  obtain ⟨P,len,valid⟩ := inversion big le letters
  refine ⟨P,len,?_⟩
  intro n G S allow i
  rw [valid n G S (allow.weaken diam) i,G.mul_inv]

end

end SWP.AltInvert
