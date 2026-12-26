import DFA.LinearSignal

/-!
# A circuit on simultaneous assignments

The unconditional values of a guessed pair are allowed to change
with the height of the tree. Each gate compares to the unconditional
value at that height. Only the successful program needs a fixed point.
-/
namespace DFA.Linear
noncomputable section
open Classical Sampling Uniform Selector
variable {G X : Type} [Group G] {a : X → G} {x y : G × G} {d : ℕ}

def Short (a : X → G) (d : ℕ) (v : G × G) :=
  Cost (Set.range a) d v.1 ∧ Cost (Set.range a) d v.2

lemma letter (a : X → G) (x : X) : Cost (Set.range a) 1 (a x) := .letter (Set.mem_range_self _)

lemma read_cost (h : Short a d x) (m : Name X) :
    Cost (Set.range a) (2*d+4) (read a x m) := by
  rcases m with _|⟨i,j⟩
  · exact .one _ _
  exact (((letter a i).conjugate h.1).mul ((letter a j).conjugate h.2)).weaken (by omega)

lemma node_cost (p : 1 ≤ d) (h : Short a d x) (k : Short a d y) (r : Rule X) :
    Cost (Set.range a) (64*d) (node a r x y) := by
  have u := (letter a r.1.1).conjugate h.1
  have v := (letter a r.1.2).conjugate h.2
  have w := ((read_cost k r.2.1).conjugate u).mul ((read_cost k r.2.2).conjugate v)
  exact ((u.mul v).mul w.inv).weaken (by omega)

lemma gate_cost (p : 1 ≤ d) (h : Short a d x) (k : Short a d y) (r : Rule X × Rule X) :
    Short a (64*d) (gate a r x y) := ⟨node_cost p h k _,node_cost p h k _⟩

variable {T : Type} [Group T]

def pairMap (f : G →* T) (x : G × G) : T × T := (f x.1,f x.2)

lemma read_map (f : G →* T) (a : X → G) (z : G × G) (m : Name X) :
    f (read a z m) = read (f ∘ a) (pairMap f z) m := by
  rcases m with _|⟨i,j⟩ <;> simp only [read,Copies,pairMap,Function.comp_apply,map_one,map_mul,map_inv]

lemma node_map (f : G →* T) (a : X → G) (r : Rule X) (x y : G × G) :
    f (node a r x y)=node (f ∘ a) r (pairMap f x) (pairMap f y) := by
  simp only [node,Copies,Function.comp_apply,map_mul,map_inv,read_map,pairMap]

lemma gate_map (f : G →* T) (a : X → G) (r : Rule X × Rule X) (x y : G × G) :
    pairMap f (gate a r x y) = gate (f ∘ a) r (pairMap f x) (pairMap f y) :=
  Prod.ext (node_map _ _ _ _ _) (node_map _ _ _ _ _)

lemma atHeight_map (f : G →* T) (a : X → G) (p : Program X) (n : ℕ) :
    pairMap f (atHeight a p n) = atHeight (f ∘ a) p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atHeight,gate_map,ih,atHeight]

lemma output_map (f : G →* T) (a : X → G) (p : Program X) (n : ℕ) :
    f (output a p n) = output (f ∘ a) p n := by rw [output,read_map,atHeight_map,output]

end
end DFA.Linear

namespace DFA.Linear
noncomputable section
open Classical Sampling Uniform Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
   {a : X → ∀ i, G i} {z y : (∀ i, G i) × (∀ i, G i)}
   {P Q P' Q' : I → Prop} {b d n t : ℕ}

def view (z : (∀ i, G i) × (∀ i, G i)) (i : I) := pairMap (Pi.evalMonoidHom G i) z

def Signal (a : X → ∀ i, G i) (P Q : I → Prop) (d : ℕ) (z : (∀ i, G i) × (∀ i, G i)) :=
  ∃ w, Short a d w ∧ (∀ i, P i → view w i=view z i) ∧ ∀ i, Q i → view w i=1

lemma Signal.weaken (h : Signal a P Q d z) (le : d ≤ n) : Signal a P Q n z := by
  obtain ⟨u,⟨x,y⟩,w⟩ := h
  exact ⟨u,⟨x.weaken le,y.weaken le⟩,w⟩

lemma Signal.reduce (h : Signal a P Q d z) (pos : ∀ i, P' i → P i) (neg : ∀ i, Q' i → Q i) :
    Signal a P' Q' d z := by
  obtain ⟨u,c,e,f⟩ := h
  exact ⟨u,c,fun i hi => e i (pos i hi),fun i hi => f i (neg i hi)⟩

lemma Signal.both (h : Signal a P Q d z) (k : Signal a P' Q' d y) (p : 1 ≤ d)
    (r : Rule X × Rule X) : Signal a (fun i => P i ∧ P' i) (fun i => Q i ∨ Q' i)
      (64*d) (gate a r z y) := by
  obtain ⟨u,cu,pu,qu⟩ := h
  obtain ⟨v,cv,pv,qv⟩ := k
  refine ⟨_,gate_cost p cu cv r,?_,?_⟩
  · intro i hi
    unfold view at *
    rw [gate_map,gate_map,pu _ hi.1,pv _ hi.2]
  intro i hi
  unfold view at *
  rw [gate_map]
  rcases hi with hi | hi
  · rw [qu _ hi,gate_left]
  rw [qv _ hi,gate_right]

lemma Signal.complement (h : Signal a P (fun i => ¬P i) d z)
    (base : Signal a (fun _ => True) (fun _ => False) d z) :
    Signal a (fun i => ¬P i) (fun i => ¬¬P i) (2*d) z := by
  obtain ⟨u,cu,pu,qu⟩ := h
  obtain ⟨v,cv,pv,_⟩ := base
  refine ⟨v*u⁻¹,⟨(cv.1.mul cu.1.inv).weaken (by omega),(cv.2.mul cu.2.inv).weaken (by omega)⟩,?_,?_⟩
  · intro i hi
    change view v i * (view u i)⁻¹ = view z i
    rw [qu i hi,pv i trivial,inv_one,mul_one]
  intro i hi
  change view v i * (view u i)⁻¹ = 1
  rw [pu i (not_not.mp hi),pv i trivial,mul_inv_cancel]

lemma Signal.readout (h : Signal a P Q d z) (m : Name X) :
    Partial (Set.range a) P Q (2*d+4) (read a z m) := by
  obtain ⟨u,c,pu,qu⟩ := h
  unfold view at pu qu
  refine ⟨_,read_cost c m,?_,?_⟩
  · intro i hi
    let f := Pi.evalMonoidHom G i
    change f (read a u m) = f (read a z m)
    rw [read_map,read_map,pu _ hi]
  intro i hi
  let f := Pi.evalMonoidHom G i
  change f (read a u m) = 1
  rw [read_map,qu _ hi,read_one]


variable {p : Program X} {s : ℕ}

def rate (n b : ℕ) := 128^n*b

lemma rate_ge (n b : ℕ) : b ≤ rate n b :=
  Nat.le_mul_of_pos_left _ (by positivity)

lemma rate_next (n b : ℕ) : rate (n+1) b = 2*(64*rate n b) := by
  rw [rate,rate,pow_succ']
  ring

def vanish (w : List ((∀ i, G i) × (∀ i, G i))) (i : I) :=
  ∃ u∈w, view u i=1

theorem trial (le : 1≤b) (n : ℕ) (w : List ((∀ i, G i) × (∀ i, G i)))
    (len : w.length≤2^n) (ok : ∀ u∈w, Short a b u ∧
      ∀ i, P i → view u i = view (atHeight a p 0) i) :
    Signal a P (vanish w) (rate n b) (atHeight a p n) := by
  induction n generalizing w with
  | zero =>
    rw [rate,pow_zero,one_mul]
    cases w with
    | nil =>
      refine ⟨_,⟨(letter a p.1.1).weaken le,(letter a p.1.2).weaken le⟩,fun _ _ => rfl,?_⟩
      intro i hi
      simp [vanish] at hi
    | cons u t =>
      have e0 : t=[] := List.length_eq_zero_iff.mp (by simpa using len)
      subst t
      obtain ⟨c,k⟩ := ok u List.mem_cons_self
      exact ⟨u,c,k,fun _ h => by simpa [vanish] using h⟩
  | succ n ih =>
    let x := w.take (2^n)
    let y := w.drop (2^n)
    have join : w=x++y := (List.take_append_drop (2^n) w).symm
    have lx : x.length≤2^n := by simp [x]
    have ly : y.length≤2^n := by
      rw [pow_succ] at len
      simp only [y,List.length_drop]
      omega
    have f := ih x lx (fun _ hu => ok _ (by rw [join]; exact List.mem_append_left _ hu))
    have g := ih y ly (fun _ hu => ok _ (by rw [join]; exact List.mem_append_right _ hu))
    rw [atHeight,rate_next]
    apply ((f.both g (le.trans (rate_ge _ _)) p.2.1).weaken (by omega :
      64*rate n b ≤ 2*(64*rate n b))).reduce (fun _ hp => ⟨hp,hp⟩)
    rintro i ⟨u,hu,zero⟩
    rw [join,List.mem_append] at hu
    exact hu.imp (fun h => ⟨u,h,zero⟩) (fun h => ⟨u,h,zero⟩)

def Ready (a : X → ∀ i, G i) (p : Program X) (n b : ℕ) (P : I → Prop) :=
  Signal a P (fun i => ¬P i) (rate n b) (atHeight a p n)

theorem truth (a : X → ∀ i, G i) (p : Program X) (n : ℕ) (le : 1≤b) :
    Ready a p n b (fun _ => True) := by
  have f := trial (a:=a) (p:=p) (P:=fun _ => True) le n [] (by simp) (by simp)
  exact f.reduce (fun _ _ => trivial) (fun _ h => False.elim (h trivial))

lemma Ready.join (h : Ready a p n b P) (g : Ready a p n b Q) (le : 1≤b) :
    Signal a (fun i => P i ∧ Q i) (fun i => ¬(P i ∧ Q i))
      (64*rate n b) (atHeight a p (n+1)) :=
  (Signal.both h g (le.trans (rate_ge _ _)) p.2.1).reduce (fun _ hp => hp)
    (fun _ hn => not_and_or.mp hn)

lemma Ready.stretch (h : Ready a p n b P) (le : 1≤b) :
    Signal a P (fun i => ¬P i) (64*rate n b) (atHeight a p (n+1)) :=
  (h.join h le).reduce (fun _ hp => ⟨hp,hp⟩) (fun _ hn hp => hn hp.1)

theorem boolean (le : 1≤b) (eq : ∀ P, Atom (Set.range a) t P → Ready a p s b P)
    (h : Depth (Atom (Set.range a) t) d P) : Ready a p (s+d) b P := by
  induction h with
  | atom e => exact eq _ e
  | truth => exact truth _ _ _ le
  | @neg P j _ ih =>
    rw [Ready,Nat.add_succ,rate_next]
    apply (ih.stretch le).complement
    exact ((truth a p (s+j) le).stretch le).reduce (fun _ _ => trivial) (by simp)
  | both _ _ ih ik =>
    rw [Ready,Nat.add_succ,rate_next]
    exact ((ih.join ik le).weaken (by omega))
  | later _ ih =>
    rw [Ready,Nat.add_succ,rate_next]
    exact ((ih.stretch le).weaken (by omega))

end
end DFA.Linear
