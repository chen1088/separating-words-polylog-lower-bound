import DFA.FactorKernel

/-!
# Passing an alternating quotient to a block or the set of blocks

The kernel on the set of blocks need not be transitive on a block.
We pass to the full setwise stabilizer of a suitable block instead.
-/
namespace DFA.DiameterProof.Cubic.Factors
noncomputable section
open Classical Function Equiv Subgroup Descent Sampling
variable {G A : Type} [Group G] [Group A] {n d : ℕ}
  {u : G →* Sym n} {r : G →* Sym d} {b : Fin n → Fin d} {p : G →* A}

def Tracks (u : G →* Sym n) (p : G →* A) :=
  ∀ x y : Fin n, ∃ g : G, p g=1 ∧ u g x=y

lemma Tracks.trans (h : Tracks u p) : Transitive u := by
  intro x y
  obtain ⟨g,_,e⟩ := h x y
  exact ⟨g,e⟩

lemma Tracks.descend (h : Tracks u p) (onto : Surjective b) (eq : Commutes u r b) :
    Tracks r p := by
  intro i j
  obtain ⟨x,rfl⟩ := onto i
  obtain ⟨y,rfl⟩ := onto j
  obtain ⟨g,e,rfl⟩ := h x y
  exact ⟨g,e,(eq g x).symm⟩

def keep (r : G →* Sym d) (i : Fin d) : Subgroup G := (MulAction.stabilizer (Sym d) i).comap r

lemma keep_stable (eq : Commutes u r b) (i : Fin d) :
    Stable (u.comp (keep r i).subtype) (fun x => b x=i) := by
  intro g x
  change b x=i ↔ b (u g.val x)=i
  have e : r g.val i=i := g.property
  rw [eq]
  exact ⟨fun h => (congrArg (r g.val) h).trans e,fun h => (r g.val).injective (h.trans e.symm)⟩

def inside (eq : Commutes u r b) (i : Fin d) : keep r i →* Perm {x // b x=i} :=
  onPart _ _ (keep_stable eq i)

def restrict (eq : Commutes u r b) (i : Fin d) : r.ker →* Perm {x // b x=i} :=
  onPart _ _ (stable_piece eq i)

lemma detects (eq : Commutes u r b) (inj : Injective u) (g : r.ker)
    (all : ∀ i, g ∈ (restrict eq i).ker) : g=1 := by
  apply Subtype.ext
  apply inj
  rw [Subgroup.coe_one,map_one]
  apply Perm.ext
  intro x
  have e : restrict eq (b x) g = 1 := all (b x)
  exact congrArg (fun a : Perm {y // b y=b x} => (a ⟨x,rfl⟩).val) e

lemma in_keep (r : G →* Sym d) (i : Fin d) : r.ker ≤ keep r i := by
  intro g hg
  change r g i=i
  rw [MonoidHom.mem_ker.mp hg]
  rfl

lemma still_onto (s : Surjective (p.comp r.ker.subtype)) (i : Fin d) :
    Surjective (p.comp (keep r i).subtype) := by
  intro z
  obtain ⟨g,hg⟩ := s z
  exact ⟨⟨g.val,in_keep r i g.property⟩,hg⟩

lemma inside_kernel [IsSimpleGroup A] (na : Nonabelian A) (eq : Commutes u r b)
    (s : Surjective (p.comp r.ker.subtype)) (i : Fin d)
    (inc : (restrict eq i).ker ≤ (p.comp r.ker.subtype).ker) :
    (inside eq i).ker ≤ (p.comp (keep r i).subtype).ker := by
  let v := p.comp (keep r i).subtype
  let L := (r.comp (keep r i).subtype).ker
  have onto : Surjective (v.comp L.subtype) := by
    intro z
    obtain ⟨g,hg⟩ := s z
    exact ⟨⟨⟨g.val,in_keep r i g.property⟩,g.property⟩,hg⟩
  have sv : Surjective v := still_onto s i
  refine (either sv (inside eq i).ker).resolve_right ?_
  intro w
  have both := meet sv na w onto
  obtain ⟨z,nz⟩ := exists_ne (1 : A)
  obtain ⟨g,hg⟩ := both z
  let k : r.ker := ⟨g.val.val,g.property.2⟩
  have a : restrict eq i k = inside eq i g.val := Perm.ext fun _ => Subtype.ext rfl
  have c : k ∈ (restrict eq i).ker := a.trans (show inside eq i g.val=1 from g.property.1)
  exact nz (hg.symm.trans (MonoidHom.mem_ker.mp (inc c)))

lemma inside_tracks (h : Tracks u p) (eq : Commutes u r b) (i : Fin d) :
    ∀ x y : {x // b x=i}, ∃ g : keep r i,
      p.comp (keep r i).subtype g=1 ∧ inside eq i g x=y := by
  intro x y
  obtain ⟨g,w,hg⟩ := h x.val y.val
  have fix : r g i=i := by
    calc
      r g i = r g (b x.val) := congrArg (r g) x.property.symm
      _ = b (u g x.val) := (eq g x.val).symm
      _ = i := (congrArg b hg).trans y.property
  exact ⟨⟨g,fix⟩,w,Subtype.ext hg⟩

lemma numbered {X : Type} [Fintype X] {f : G →* Perm X}
    (tr : ∀ x y : X, ∃ g : G, p g=1 ∧ f g x=y) :
    Tracks (number f) p := by
  let e := Fintype.equivFin X
  intro x y
  obtain ⟨g,hg,eq⟩ := tr (e.symm x) (e.symm y)
  refine ⟨g,hg,?_⟩
  change e (f g (e.symm x))=y
  rw [eq,e.apply_symm_apply]

lemma shrink [IsSimpleGroup A] (na : Nonabelian A) (s : Surjective p) (tr : Tracks u p)
    (inj : Injective u) (blk : HasBlocks u) :
    ∃ m : ℕ, 0<m ∧ m<n ∧ ∃ U : Subgroup (Sym m), ∃ v : U →* A,
      Surjective v ∧ Tracks U.subtype v := by
  have pass {k : ℕ} {H : Type} [Group H] (f : H →* Sym k) (q : H →* A)
      (sq : Surjective q) (t : Tracks f q) (le : f.ker ≤ q.ker) :
      ∃ U : Subgroup (Sym k), ∃ v : U →* A, Surjective v ∧ Tracks U.subtype v := by
    obtain ⟨v,sv,h⟩ := factors sq le
    refine ⟨f.range,v,sv,fun x y => ?_⟩
    obtain ⟨g,e,w⟩ := t x y
    exact ⟨f.rangeRestrict g,(h g).trans e,w⟩
  obtain ⟨d,lo,hi,r,b,onto,eq⟩ := blk
  rcases either s r.ker with le|full
  · exact ⟨d,by omega,hi,pass r p s (tr.descend onto eq) le⟩
  obtain ⟨i,inc⟩ := one_factor full na (fun i => (restrict eq i).ker)
    (fun _ => inferInstance) (detects eq inj)
  have z := pieces tr.trans onto eq i
  have pos : 0<piece b i := Nat.pos_of_ne_zero fun a => by rw [a,mul_zero] at z; omega
  have lt : piece b i<n := by nlinarith
  refine ⟨piece b i,pos,lt,pass (number (inside eq i)) _ (still_onto full i)
    (numbered (inside_tracks tr eq i)) ?_⟩
  exact fun g hg => inside_kernel na eq full i inc ((number_one _ g).mp hg)

end
end DFA.DiameterProof.Cubic.Factors
