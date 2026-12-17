import DFA.ElementarySteps

/-!
# Six elements suffice in the linear case
-/
namespace DFA.Revision.MatrixGroup.Elementary
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}  {i j k : I}

open Equiv

open Block

variable {g : G}

def Shuffle (τ : G →* Square I F) (g : G) :=
  ∃ p : Perm I, ∀ i, run τ g (axis F i)=axis F (p i)

omit [Fintype I] in
lemma axis_equal (F : Type) [Field F] (h : axis F i=axis F j) : i=j := by
  by_contra ne
  have y := congrFun h i
  simp [axis_val,ne] at y

lemma At.move (h : At τ L i j a) (m : g∈L) (p : Perm I)
    (move : ∀ i, run τ g (axis F i)=axis F (p i)) :
    At τ L (p i) (p j) a := by
  obtain ⟨x,hx,e⟩ := h
  have eq : τ g*transvection i j a=transvection (p i) (p j) a*τ g := by
    ext k l
    have axis (s) : τ g *ᵥ axis F s=axis F (p s) := move _
    rw [← entry (τ g*transvection i j a),← entry (transvection (p i) (p j) a*τ g),← mulVec_mulVec,← mulVec_mulVec,
      action,axis l,action,mulVec_add,mulVec_smul,axis l,axis i]
    simp only [MatrixGroup.axis_val,p.injective.eq_iff]
  refine ⟨_,L.mul_mem (L.mul_mem m hx) (L.inv_mem m),?_⟩
  rw [map_mul,map_mul,e,eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]

lemma move_link {i' j' : I} (m : g∈L) (s : Shuffle τ g)
    (x : run τ g (axis F i)=axis F i') (y : run τ g (axis F j)=axis F j')
    (v : Link τ L i j) : Link τ L i' j' := by
  obtain ⟨p,h⟩ := s
  rw [← axis_equal F ((h i).symm.trans x),← axis_equal F ((h j).symm.trans y)]
  exact fun a => (v a).move m p h

lemma move_row {i' : I} (m : g∈L) (s : Shuffle τ g)
    (x : run τ g (axis F i)=axis F i') (v : Row τ L i) : Row τ L i' := by
  obtain ⟨p,h⟩ := s
  rw [← axis_equal F ((h i).symm.trans x)]
  intro j ne a
  obtain ⟨j,rfl⟩ := p.surjective j
  exact (v j (fun bad => ne (congrArg p bad)) a).move m p h

variable {n : ℕ} {u : (Fin n × Unit) ↪ I}

lemma shifted (r : Rotations τ π u) (hn : 8≤n) :
    ∃ g∈π.ker, Shuffle τ g ∧ Shift τ u hn g := by
  obtain ⟨x,ox,step⟩ := skip hn
  obtain ⟨g,hg,a⟩ := r x
  exact ⟨g,hg,⟨_,a⟩,fun c => by rw [a,inside,ox],
    fun i hi lo c => by rw [a,inside,step i hi lo]⟩

lemma triple (r : Rotations τ π u) (hn : 8≤n) :
    ∃ g∈π.ker, Shuffle τ g ∧
      run τ g (axis F (u (origin hn,())))=axis F (u (initial hn 0,())) ∧
      run τ g (axis F (u (initial hn 0,())))=axis F (u (initial hn 1,())) := by
  let i := origin hn
  let j := initial hn 0
  let k := initial hn 1
  have ij : i≠j := by simp [i,j,origin,initial]
  have ik : i≠k := by simp [i,k,origin,initial]
  have jk : j≠k := by simp [j,k,initial]
  let x : Block.Even n := ⟨swap i k*swap i j,Perm.mem_alternatingGroup.mpr
    (by rw [map_mul,Perm.sign_swap ik,Perm.sign_swap ij,neg_mul_neg,one_mul])⟩
  obtain ⟨g,m,a⟩ := r x
  have e : x.val i=j := by simp [x,swap_apply_of_ne_of_ne ij.symm jk]
  have f : x.val j=k := by simp [x]
  exact ⟨g,m,⟨_,a⟩,by rw [a,inside,e],by rw [a,inside,f]⟩

lemma complete [Fintype F] [IsSolvable Q] (r : Rotations τ π u) (hn : 8≤n)
    (onto : Surjective u) (full : FullLinear τ) (size : 3≤Fintype.card I) :
    Forces π.ker 6 (All τ) := by
  let i := u (origin hn,())
  let j := u (initial hn 0,())
  let k := u (initial hn 1,())
  have ij : i≠j := by simp [i,j,origin,initial]
  have ik : i≠k := by simp [i,k,origin,initial]
  have jk : j≠k := by simp [j,k,initial]
  obtain ⟨g,mg,p,v⟩ := shifted r hn
  obtain ⟨h,mh,q,x,y⟩ := triple r hn
  have a : Forces π.ker 1 (fun L => g∈L) := Forces.of_one mg (fun _ l => l)
  have b : Forces π.ker 1 (fun L => h∈L) := Forces.of_one mh (fun _ l => l)
  apply ((links full size ij jk ik).both (a.both b)).use
  rintro L ⟨⟨one,two⟩,s,t⟩
  have base : Row τ L i := by
    intro z ne
    obtain ⟨⟨z,⟨⟩⟩,rfl⟩ := onto z
    have small (l : Fin 2) (c : Unit) : Link τ L i (u (initial hn l,c)) := by
      fin_cases l
      · exact one
      exact two
    exact spread v (Link τ L i) small (fun _ _ e => move_link s p (v.1 ()) e)
      z (by rintro rfl; exact ne rfl) ()
  have first : Row τ L j := move_row t q x base
  have second : Row τ L k := move_row t q y first
  intro z
  obtain ⟨⟨z,⟨⟩⟩,rfl⟩ := onto z
  by_cases h : z=origin hn
  · subst z; exact base
  refine spread v (Row τ L) ?_ (fun _ _ e => move_row s p e) z h ()
  intro l c
  fin_cases l
  · exact first
  exact second

lemma generated [Fintype F] [IsSolvable Q] (full : FullLinear τ) (faith : Injective τ)
    (hn : 8≤Fintype.card I) : Forces π.ker 6 (Enough τ) := by
  let n := Fintype.card I
  let e : Fin n × Unit ≃ I := (Equiv.prodPUnit (Fin n)).trans (Fintype.equivFin I).symm
  have r : Rotations τ π e.toEmbedding :=
    rotations hn faith (fun x => full _ (Block.injective _ x))
  apply (complete r hn e.surjective full (by omega)).use
  intro L all
  have ne : e (origin hn,())≠e (initial hn 0,()) := by simp [origin,initial]
  exact ⟨strong all faith ne,oneLine all ne⟩

end
end DFA.Revision.MatrixGroup.Elementary
