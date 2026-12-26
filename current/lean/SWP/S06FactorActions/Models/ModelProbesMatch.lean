import SWP.S06FactorActions.Models.ModelProbesMove

/-! # Matching the two visited supports without choosing a permutation extension -/

namespace SWP.ModelProbes
open SWP.PositiveWalk SWP.Counting
open SWP.ClassicalData (Offers SmallInvolution)
open SWP.ReadingShift (Representatives System)
open SWP.ReadingInterval (Spells cost letters)
open SWP.Interval (move move_add)
open SWP.Outer (Auto)
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.KernelTests (Hom)
variable {n m a b d e h t k q s u p l r v c w : Nat} {T : FinGroup m} {G : FinGroup n}
  {F : FinGroup a} {Y : Fin a → Fin m} {R : Fin s → Int → Fin a → Fin m}
  {E : Fin s → Fin n → Fin m} {B : Int → Fin a → Fin n} {S : Fin a → Fin m} {x y : Fin n}
  {i j : Int}
open SWP.Pure (Alternating cycle Triple)
open SWP.Support (Action)
open SWP.Clique (Frame Letter Face localGroup region)
variable {A : Action T d} {W : Fin 5 → Fin d} {θ α β : Fin m → Fin m} {z : Fin m}
  {f : Fin d → Fin d}

section
open SWP.Affine (gp)
variable {V : FinGroup b} {P : Action V d} {ι : Fin m → Fin b} {x₀ y₀ z₀ : Fin b}
open SWP.Clique (Record records visit sweep)

def Match (P : Action V d) (W : Fin 5 → Fin d) (x y g h : Fin b) :=
  Extract.Inside P (sweep P x W) g ∧ ∀ k s, ∃ l t,
    P.act g (visit P x (W s) k) = visit P x (W t) l ∧
    P.act h (visit P y (W s) k) = visit P y (W t) l

variable {g₁ h₁ g₂ h₂ : Fin b} {tag : Fin (records d)}

theorem Match.unit (P : Action V d) (W : Fin 5 → Fin d) (x y) :
    Match P W x y V.one V.one :=
  ⟨(Extract.inside_group _ _).1,fun k s => ⟨k,s,P.one _,P.one _⟩⟩

theorem Match.mul (p : Match P W x₀ y₀ g₁ h₁) (q : Match P W x₀ y₀ g₂ h₂) :
    Match P W x₀ y₀ (V.mul g₁ g₂) (V.mul h₁ h₂) := by
  refine ⟨(Extract.inside_group P _).2.1 _ _ p.1 q.1,?_⟩
  intro k s
  obtain ⟨l,t,c,d⟩ := q.2 k s
  obtain ⟨a,b,u,v⟩ := p.2 l t
  exact ⟨a,b,by rw [P.mul,c,u],by rw [P.mul,d,v]⟩

theorem pair (u : Record P W x₀ tag) (v : Record P W y₀ tag)
    (hz : Extract.Inside P (region W) z₀) (q) :
    Match P W x₀ y₀ (conjugate V (gp V x₀ q) z₀) (conjugate V (gp V y₀ q) z₀) :=
  u.fits v (E:=fun r (_ : Fin 1) => Interval.B V (.ofNat q) z₀ r)
    (g:=⟨0,by decide⟩) (k:=q) hz (fun _ => rfl)

theorem Match.vanish (M : Ambient A P ι) (u : Record P W x₀ tag) (v : Record P W y₀ tag)
    (fit : Match P W x₀ y₀ g₁ h₁) (unit : h₁ = V.one) : g₁ = V.one := by
  apply M.faith
  intro i
  rw [P.one]
  by_cases e : P.act g₁ i = i
  · exact e
  obtain ⟨k,s,rfl⟩ := fit.1 i e
  obtain ⟨l,t,hx,hy⟩ := fit.2 k s
  rw [unit,P.one] at hy
  exact hx.trans ((v.matching u _ _ _ _).mp hy).symm

end

section
open SWP.Affine (gp)
variable {V : FinGroup b} {P : Action V d} {ι : Fin m → Fin b} {x₀ y₀ z₀ : Fin b}
open SWP.Clique (Record records)
variable {tag : Fin (records d)} {o o' : Fin s}

/-! ## Equal return records give the same kernel on the reading group -/

def transport (ι : Fin m → Fin b) (β : Fin m → Fin m) (e : Fin n → Fin m) :=
  fun x => ι (β (e x))

theorem transport_hom (M : Ambient A P ι) (sys : System G T R E B)
    (a : Auto T β) (o) : Hom G V (transport ι β (E o)) := by
  intro x y
  unfold transport
  rw [sys.hom o,a.mul,M.map]

theorem closed {p q : Fin n → Fin b} (h : Hom G V p) (a : Hom G V q)
    (P : Action V d) (W : Fin 5 → Fin d) (x y) :
    FiniteSubgroup G (fun g => Match P W x y (p g) (q g) ∧
      Match P W x y (p (G.inv g)) (q (G.inv g))) := by
  have unit : Match P W x y (p G.one) (q G.one) := by
    rw [h.one,a.one]
    exact Match.unit _ _ _ _
  refine ⟨⟨unit,by rw [inv_one]; exact unit⟩,?_,?_⟩
  · intro g f e b
    rw [h,a,inv_mul_rev,h,a]
    exact ⟨e.1.mul b.1,b.2.mul e.2⟩
  intro g e
  rw [inv_inv]
  exact ⟨e.2,e.1⟩

theorem kernel (M : Ambient A P ι) (alt : Alternating A) (simple : NonabelianSimple T)
    (rep : Representatives T Y k R) (sys : System G T R E B)
    (hom : Hom F T Y) (loc : ∀ z, localGroup A W (Y z))
    (l : Return V ι T Y (R o) h t α x₀) (r : Return V ι T Y (R o') h t β y₀)
    (u : Record P W x₀ tag) (v : Record P W y₀ tag) :
    ∀ x, E o' x = T.one → E o x = T.one := by
  let p := transport ι α (E o)
  let q := transport ι β (E o')
  have matchAt (i : Nat) (z) : Match P W x₀ y₀ (p (B (move 0 i) z)) (q (B (move 0 i) z)) := by
    obtain ⟨j,a,rfl,lt⟩ := Affine.remainder (Nat.lt_of_le_of_lt (Nat.zero_le _) l.visit) i
    unfold p q transport
    rw [sys.at_time,sys.at_time,l.forward _ lt,r.forward _ lt]
    apply pair u v
    unfold start
    split
    · exact M.inside (loc z)
    exact (Extract.inside_group _ _).1
  have all := ReadingShift.all rep sys 1
    (closed (transport_hom M sys l.change o) (transport_hom M sys r.change o') P W x₀ y₀)
    (fun j _ z => by
      have e : move 1 j = move 0 (1+j) := (move_add 0 1 j).symm
      rw [← (ReadingInterval.at_hom simple rep sys hom _).inv z,e]
      exact ⟨matchAt _ _,matchAt _ _⟩)
  intro x hx
  have unit : q x = V.one := by unfold q transport; rw [hx,Readings.auto_one r.change,M.map.one]
  have a : p x = V.one := Match.vanish M u v (all x).1 unit
  apply l.change.inj
  rw [Readings.auto_one l.change]
  exact M.inj alt _ _ (a.trans M.map.one.symm)

end

section
open SWP.Affine (gp)
variable {V : FinGroup b} {P : Action V d} {ι : Fin m → Fin b} {x₀ y₀ z₀ : Fin b}
open SWP.Clique (Record records)
open SWP.Extract (pack unpack)

/-! ## A polynomial logarithmic order from two positions and five support records -/

def slots (k d : Nat) := (k+1)*(k+1)*records d

def Tag (P : Action V d) (W : Fin 5 → Fin d) (ι : Fin m → Fin b)
    (T : FinGroup m) (Y : Fin a → Fin m) (k : Nat) (r : Int → Fin a → Fin m)
    (addr : Fin (slots k d)) :=
  ∃ h t : Fin (k+1), ∃ c : Fin (records d), addr = pack (pack h t) c ∧
    ∃ β x, Return V ι T Y r h.val t.val β x ∧ Record P W x c

theorem tag (M : Ambient A P ι) (big : 9 ≤ d) (alt : Alternating A)
    (simple : NonabelianSimple T) (rep : Representatives T Y k R)
    (W : Fin 5 → Fin d) (j : Fin s) : ∃ z, Tag P W ι T Y k (R j) z := by
  obtain ⟨h,t,θ,α,le,w⟩ := Readings.window simple (rep.reads j) (rep.live j)
  obtain ⟨β,x,p⟩ := normalize M big alt w
  obtain ⟨c,q⟩ := Clique.record P W x
  exact ⟨_,⟨h,Nat.lt_succ_of_le le⟩,⟨t,Nat.lt_succ_of_le (Nat.le_trans
    (Nat.le_of_lt p.visit) le)⟩,c,rfl,β,x,p,q⟩

theorem compress (M : Ambient A P ι) (alt : Alternating A) (simple : NonabelianSimple T)
    (rep : Representatives T Y k R) (sys : System G T R E B)
    (hom : Hom F T Y) (loc : ∀ z, localGroup A W (Y z))
    {o o' : Fin s} {addr : Fin (slots k d)} (a : Tag P W ι T Y k (R o) addr)
    (b : Tag P W ι T Y k (R o') addr) :
    ∀ x, E o' x = T.one → E o x = T.one := by
  obtain ⟨h,t,c,rfl,α,x,l,u⟩ := a
  obtain ⟨h',t',c',e,β,y,r,v⟩ := b
  obtain ⟨p,rfl⟩ := unpack e
  obtain ⟨rfl,rfl⟩ := unpack p
  exact kernel M alt simple rep sys hom loc l r u v

def height (k d : Nat) := d*d*slots k d

theorem order (big : 9 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T)
    (rep : Representatives T Y k R) (sys : System G T R E B)
    (hom : Hom F T Y) (loc : ∀ z, localGroup A W (Y z)) : n ≤ 2^height k d := by
  obtain ⟨b,V,P,ι,M⟩ := ambient A
  obtain ⟨key,ok⟩ := CosetWords.finite_selection (fun i z => Tag P W ι T Y k (R i) z)
    (tag M big alt simple rep W)
  obtain ⟨u,le,f,cov⟩ := thin key
  have small : n ≤ m^u := by
    apply Clique.injection (fun x j => E (f j) x)
    intro x y eq
    apply sys.sep
    intro i
    obtain ⟨j,e⟩ := cov i
    have q := ok (f j)
    rw [← e] at q
    have u := compress M alt simple rep sys hom loc (ok i) q
      (G.mul x (G.inv y)) (by rw [sys.hom _,(sys.hom _).inv,eq,T.mul_inv])
    rw [sys.hom _,(sys.hom _).inv] at u
    exact cancel_right T (u.trans (T.mul_inv _).symm)
  have size := Clique.injection A.act alt.faithful
  have h := Nat.le_trans size (Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=d))) d)
  rw [← Nat.pow_mul] at h
  have p := Nat.pow_le_pow_left h u
  rw [← Nat.pow_mul] at p
  exact Nat.le_trans small (Nat.le_trans p
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)))

end

section
open SWP.Clique (pick projected Piece)
variable {J : Fin m → Fin a} {Q : Fin m → Prop}

/-! ## Five-point generators and their images in a reading window -/

theorem reduced (num : Section.Numbering (localGroup A W) Y J) (hom : Hom F T Y) :
    CosetWords.SignedGenerates F (fun i => J (pick A W i)) := by
  intro x
  obtain ⟨w,e⟩ := num.valid x
  exact ⟨w,num.inj _ _ ((CosetWords.map_eval F T Y hom _ _
    (fun i => num.decode _ (Clique.pick_letter A W i).member) w).trans e)⟩

theorem Spatial.faces (p : Spatial A θ f) (c : Cycles.Three 5)
    (q : Face A W c z) : Face A (fun i => f (W i)) c (θ z) :=
  p.cycle q

theorem piece [DecidablePred Q] (big : 9 ≤ d) (alt : Alternating A)
    (frame : Frame W) (aut : Auto T θ) (covers : ∀ z, Clique.Letter A W z → Q (θ z))
    (hz : Clique.Letter A W z) : Piece A Q (θ z) := by
  obtain ⟨f,p⟩ := spatial big alt aut
  have h : Frame (fun i => f (W i)) := fun _ _ e => frame _ _ (p.inj _ _ e)
  have one : Q T.one := by
    rw [← Readings.auto_one aut]
    exact covers _ (.inl rfl)
  have every (c) : ∃ z, Q z ∧ Face A (fun i => f (W i)) c z := by
    obtain ⟨x,b,e⟩ := Clique.makes alt frame c
    exact ⟨_,covers _ b,p.faces _ e⟩
  rcases hz with rfl|⟨i,j,k,t,e⟩
  · exact .inl (Readings.auto_one aut)
  exact .inr ⟨_,h,Clique.clique h one every,⟨i,j,k,t⟩,p.faces _ e⟩

def window (B : Int → Fin a → Fin n) (A : Action T d) (W : Fin 5 → Fin d)
    (J : Fin m → Fin a) (V : Gain.Pair (cost n) m) :=
  letters V (alphabet B (fun i => J (pick A W i)))

theorem pieces (big : 9 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T)
    (frame : Frame W) (rep : Representatives T Y k R) (sys : System G T R E B)
    (num : Section.Numbering (localGroup A W) Y J) (V : Gain.Pair (cost n) m)
    (j : Fin s) (i) :
    Piece A (projected (window B A W J V) (E j)) (E j (window B A W J V i)) := by
  let time := move 1 (V.left i).val
  change Piece _ _ (E j (B time (J (pick A W (V.right i)))))
  rw [sys.at_time]
  rcases ReadingInterval.component simple (rep.reads j) time with e|⟨θ,a,e⟩
  · exact .inl (e _)
  rw [e,num.decode _ (Clique.pick_letter _ _ _).member]
  apply piece big alt frame a _ (Clique.pick_letter _ _ _)
  intro z hz
  refine ⟨Extract.pack (V.left i) z,?_⟩
  have c : pick A W z = z := ite_eq_left hz
  unfold window letters alphabet
  rw [V.fst,V.snd]
  change E j (B time (J (pick A W z))) = _
  rw [c,sys.at_time]
  exact e _ |>.trans (congrArg θ (num.decode _ hz.member))

/-! ## A uniform movement interval for every alternating support -/

theorem all_reps (simple : NonabelianSimple T) (Y : Fin a → Fin m) (k : Nat) :
    ∃ s, ∃ R : Fin s → Int → Fin a → Fin m, Representatives T Y k R := by
  obtain ⟨b,U,aut,c⟩ := Readings.catalog T
  have cls : Readings.Classes T U := by
    refine ⟨aut,fun θ a => ?_⟩
    obtain ⟨i,h⟩ := c _ a
    exact ⟨i,id,Readings.id_auto _,h⟩
  have r : Readings.Restrictions T Y U := by
    refine ⟨aut,fun θ a => ?_⟩
    obtain ⟨i,h⟩ := c _ a
    exact ⟨i,fun j => h (Y j)⟩
  obtain ⟨s,_,u⟩ := Readings.representatives simple cls r k
  exact ⟨s,u⟩

theorem window_diameter (big : 9 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T)
    (frame : Frame W) (rep : Representatives T Y k R) (sys : System G T R E B)
    (num : Section.Numbering (localGroup A W) Y J) (hom : Hom F T Y)
    (V : Gain.Pair (cost n) m) :
    ∀ x, ∃ w : SignedWord (cost n*m),
      w.length ≤ Clique.diameter d (height k d) (Clique.reach d) ∧
        evalWord G (window B A W J V) w = x := by
  have gen := generates simple rep sys hom (reduced num hom) V
  have size := order big alt simple rep sys hom num.valid
  apply Clique.width gen _ size
  intro g ne
  rcases casesOf (fun j => E j g ≠ T.one) with ⟨j,h⟩|none
  · obtain ⟨i,mv⟩ := Pure.moves alt h
    exact Clique.detect (sys.hom j) gen (pieces big alt simple frame rep sys num V j) mv
  exact (ne (sys.sep _ _ (fun j => (Decidable.byContradiction (none j)).trans
    (sys.hom j).one.symm))).elim

def altSpan (d k : Nat) :=
  length (height k d) (Clique.diameter d (height k d) (Clique.reach d))

theorem alternating_movement (big : 9 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T)
    (frame : Frame W) (k) : Spells T (localGroup A W) k (altSpan d k) := by
  obtain ⟨F,Y,J,num,hom⟩ := Section.subgroup (Powers.span_subgroup T (pick A W))
  obtain ⟨s,R,rep⟩ := all_reps simple Y k
  obtain ⟨n,G,E,B,sys⟩ := ReadingInterval.system rep
  obtain ⟨V⟩ := Gain.pairs (cost n) m
  have all (y) : (∃ x, Y x = y) ↔ localGroup A W y := by
    constructor
    · rintro ⟨x,rfl⟩
      exact num.valid _
    exact fun h => ⟨_,num.decode y h⟩
  exact move_all simple rep sys hom all (U:=fun i => J (pick A W i)) V
    (window_diameter big alt simple frame rep sys num hom V)
    ((DyadicCalendar.ceilLog_spec n).2 _ (order big alt simple rep sys hom num.valid))

end

/-! ## A double transposition as a product of two listed three-cycles -/

theorem double (alt : Alternating A) (list : Cycles.Listing A S)
    (i j k l : Fin d) (u : Triple i j k) (v : Triple i j l) (ne : k ≠ l) :
    ∃ a b, T.mul (S a) (S b) ≠ T.one ∧
      T.mul (T.mul (S a) (S b)) (T.mul (S a) (S b)) = T.one := by
  obtain ⟨a,p⟩ := list.includeThree ⟨i,j,k,u⟩
  obtain ⟨b,q⟩ := list.includeThree ⟨i,j,l,v⟩
  change ∀ x, A.act (S a) x = Pure.cycle i j k x at p
  change ∀ x, A.act (S b) x = Pure.cycle i j l x at q
  let g := T.mul (S a) (S b)
  have e (x) : A.act g x = Pure.cycle i j k (Pure.cycle i j l x) := by
    rw [show g = T.mul _ _ from rfl,A.mul,q,p]
  have a₁ : A.act g i = k := by rw [e,Pure.cycle_a v,Pure.cycle_b]
  have a₂ : A.act g k = i := by
    rw [e,Pure.cycle_fixed (Ne.symm u.2.1) (Ne.symm u.2.2) ne,Pure.cycle_c u]
  have b₁ : A.act g j = l := by
    rw [e,Pure.cycle_b,Pure.cycle_fixed (Ne.symm v.2.1) (Ne.symm v.2.2) (Ne.symm ne)]
  have b₂ : A.act g l = j := by rw [e,Pure.cycle_c v,Pure.cycle_a u]
  refine ⟨a,b,fun eq => u.2.1 ((A.one i).symm.trans
    ((congrArg (fun w => A.act w i) eq.symm).trans a₁)),alt.faithful _ _ ?_⟩
  intro x
  change A.act (T.mul g g) x = _
  rw [A.mul,A.one]
  by_cases hi : x = i
  · rw [hi,a₁,a₂]
  by_cases hj : x = j
  · rw [hj,b₁,b₂]
  by_cases hk : x = k
  · rw [hk,a₂,a₁]
  by_cases hl : x = l
  · rw [hl,b₂,b₁]
  have fix : A.act g x = x := by rw [e,Pure.cycle_fixed hi hj hl,Pure.cycle_fixed hi hj hk]
  rw [fix,fix]

theorem alt_involution (big : 9 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    SmallInvolution T (a*a) := by
  let f := Clique.initial (Nat.le_trans (by decide : 5 ≤ 9) big)
  have fr : Frame f := Clique.initial_frame _
  let i : Fin 5 := ⟨0,by decide⟩
  let j : Fin 5 := ⟨1,by decide⟩
  let k : Fin 5 := ⟨2,by decide⟩
  let l : Fin 5 := ⟨3,by decide⟩
  obtain ⟨x,y,ne,sq⟩ := double alt list (f i) (f j) (f k) (f l)
    (fr.map ⟨i,j,k,by decide,by decide,by decide⟩)
    (fr.map ⟨i,j,l,by decide,by decide,by decide⟩)
    (fun e => (show k ≠ l by decide) (fr _ _ e))
  obtain ⟨U⟩ := Gain.pairs a a
  refine ⟨_,ne,sq,a*a,Nat.le_refl _,fun t => T.mul (S (U.left t)) (S (U.right t)),?_⟩
  intro θ aut
  obtain ⟨p,e⟩ := invariant big alt list _ aut x
  obtain ⟨q,h⟩ := invariant big alt list _ aut y
  exact ⟨Extract.pack p q,by dsimp only; rw [U.fst,U.snd,e,h,aut.mul]⟩

/-! ## Selecting an offered subgroup on five points per alternating probe -/

theorem local_size (alt : Alternating A) (W : Fin 5 → Fin d) :
    coreCard (localGroup A W) ≤ d^5 := by
  obtain ⟨p,num⟩ := Section.enumerate (localGroup A W)
  apply Clique.injection (fun i j => A.act (p i) (W j))
  intro i j eq
  apply num.inj
  apply alt.faithful
  intro z
  by_cases hz : region W z
  · obtain ⟨k,rfl⟩ := hz
    exact eq k
  rw [(Clique.localized A W _ (num.valid i)).fix hz,
    (Clique.localized A W _ (num.valid j)).fix hz]

abbrev subgroups (A : Action T d) (W : Fin a → Fin 5 → Fin d) :=
  fun i => localGroup A (W i)

theorem alt_offers (big : 9 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T)
    (list : Cycles.Listing A S) :
    ∃ U : Fin a → Fin 5 → Fin d, Offers T S (subgroups A U) (a*d^5) (altSpan d) := by
  obtain ⟨U,h⟩ := CosetWords.finite_selection (fun i W => Frame W ∧ Clique.Letter A W (S i))
    (Clique.contains (Nat.le_trans (by decide : 5 ≤ 9) big) alt list)
  refine ⟨U,fun i => Powers.span_subgroup T (Clique.pick A (U i)),fun i => (h i).2.member,?_,
    fun i => alternating_movement big alt simple (h i).1⟩
  rw [← Probability.sumFin_const]
  exact Probability.sumFin_mono (fun i => local_size alt (U i))

end SWP.ModelProbes
