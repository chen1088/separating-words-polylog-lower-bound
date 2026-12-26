import DFA.IsometrySection

/-!
# Ordering the two halves of a hyperbolic basis
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] [Group T] {q d : ℕ}
variable {A : Type} [Fintype A] {H : Geometry I F} {n : ℕ}

open Block

omit [DecidableEq I] in
lemma tail (u : (Fin n × Bool) ↪ I) (lo : 0<n) (hi : Fintype.card I≤2*n+2) :
    ∃ s t, ∀ i, i∈Set.range u ∨ i=s ∨ i=t := by
  let U := (Set.range u)ᶜ
  have few : Fintype.card U ≤ Fintype.card Bool := by
    unfold U
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool]
    omega
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le few
  let w := extend j (fun x : U => x.val) (fun _ => u (⟨0,lo⟩,false))
  refine ⟨w false,w true,fun i => ?_⟩
  by_cases h : i∈Set.range u
  · exact .inl h
  let x : U := ⟨i,h⟩
  have act : w (j x)=i := j.injective.extend_apply _ _ x
  cases e : j x
  · exact .inr (.inl (by rw [← e,act]))
  exact .inr (.inr (by rw [← e,act]))

lemma hyperbolic {u : (Fin n × Bool) ↪ I} (p : Paired H u)
    (lo : 0<n) (hi : Fintype.card I≤2*n+2) : Nonempty (Hyperbolic H n) := by
  let name := extend (index (m:=n)) u (fun _ => u (⟨0,lo⟩,false))
  have val (a : Fin n × Bool) : name (index a)=u a := index_inj.extend_apply _ _ a
  have take (k : ℕ) (h : k<2*n) : ∃ a : Fin n × Bool, index a=k := by
    let i : Fin n := ⟨k/2,by omega⟩
    rcases (show k=2*i.val ∨ k=2*i.val+1 by simp [i]; omega) with e|e
    · exact ⟨(i,false),e.symm⟩
    exact ⟨(i,true),e.symm⟩
  have fresh (k : ℕ) (hk : k<2*n) : name k∉earlier name k := by
    rintro ⟨l,hl,eq⟩
    obtain ⟨a,rfl⟩ := take k hk
    obtain ⟨b,rfl⟩ := take l (hl.trans hk)
    rw [val,val] at eq
    exact hl.ne (congrArg index (u.injective eq))
  obtain ⟨s,t,h⟩ := tail u lo hi
  have last (i : I) : i∈earlier name (2*n) ∨ i=s ∨ i=t := by
    rcases h i with ⟨x,rfl⟩|other
    · exact .inl ⟨index x,index_bound x,val x⟩
    exact .inr other
  refine ⟨⟨⟨name,fresh,s,t,last⟩,?_⟩⟩
  intro k hk
  change H.Pair (name (2*k)) (name (2*k+1))
  rw [show name (2*k)=_ from val (⟨k,hk⟩,false),show name (2*k+1)=_ from val (⟨k,hk⟩,true)]
  exact p _

lemma paired_order (a b : A → I) (ha : Injective a) (hb : Injective b)
    (dis : ∀ x y, a x≠b y) (pair : ∀ x, H.Pair (a x) (b x))
    (lo : 0<Fintype.card A) (hi : Fintype.card I≤2*Fintype.card A+2) :
    Nonempty (Hyperbolic H (Fintype.card A)) := by
  let e := (Fintype.equivFin A).symm
  let u : (Fin (Fintype.card A) × Bool) ↪ I :=
    ⟨fun t => if t.2 then b (e t.1) else a (e t.1),by
      rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
      · exact Prod.ext (e.injective (ha h)) rfl
      · exact (dis _ _ h).elim
      · exact (dis _ _ h.symm).elim
      exact Prod.ext (e.injective (hb h)) rfl⟩
  exact hyperbolic (u:=u) (fun i => pair (e i)) lo hi

end
end DFA.Revision.ClassicalData
