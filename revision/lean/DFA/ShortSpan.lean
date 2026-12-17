import DFA.RankChange

/-!
# Spans of short iterates

A space of dimension h sees no new directions after the words
of lengths less than h. With a one-letter alphabet this gives
a test for equality of two scalar sequences from linear systems.
-/
namespace DFA.Revision.LinearOrbit
noncomputable section
open Classical Function Module Submodule

variable {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
    {w : List X → V} {n : ℕ}

def level (F : Type) [Field F] [Module F V] (w : List X → V) (n : ℕ) :=
  Submodule.span F {v | ∃ u, u.length<n ∧ v=w u}

lemma level_mono {i j : ℕ} (h : i≤j) : level F w i ≤ level F w j := by
  apply Submodule.span_mono
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,hu.trans_le h,rfl⟩

lemma stop (step : ∀ x, ∃ A : Module.End F V, ∀ u, w (x::u)=A (w u))
    (eq : level F w (n+1)≤level F w n) (u : List X) :
    w u ∈ level F w n := by
  induction u with
  | nil => exact eq (subset_span ⟨[],by simp,rfl⟩)
  | cons x u ih =>
    obtain ⟨A,hA⟩ := step x
    rw [hA]
    apply eq
    have t : level F w n ≤ (level F w (n+1)).comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      exact subset_span (show A (w v) ∈ {z | ∃ t, t.length<n+1 ∧ z=w t} from
        ⟨x::v,by simp [hv],(hA v).symm⟩)
    exact t ih

variable [FiniteDimensional F V]

lemma rise (step : ∀ x, ∃ A : Module.End F V, ∀ u, w (x::u)=A (w u)) (n : ℕ) :
    (∀ u, w u∈level F w n) ∨ n≤finrank F (level F w n) := by
  induction n with
  | zero => exact .inr (Nat.zero_le _)
  | succ n ih =>
    have inc : level F w n≤level F w (n+1) := level_mono (Nat.le_succ _)
    rcases ih with prev|low
    · exact .inl fun u => inc (prev u)
    by_cases high : finrank F (level F w (n+1))≤finrank F (level F w n)
    · exact .inl fun u => inc (stop step (eq_of_le_of_finrank_le inc high).ge u)
    right
    omega

theorem short (step : ∀ x, ∃ A : Module.End F V, ∀ u, w (x::u)=A (w u))
    (bound : finrank F V≤n) (u : List X) : w u∈level F w n := by
  rcases rise step n with all|low
  · exact all u
  have eq : level F w (n+1)≤level F w n :=
    (Submodule.eq_of_le_of_finrank_le (level_mono (Nat.le_succ _))
      ((level F w (n+1)).finrank_le.trans (bound.trans low))).ge
  exact stop step eq u

theorem vanishing (A : Module.End F V) (v : ℕ → V) (step : ∀ i, v (i+1)=A (v i))
    (d : finrank F V≤n) (L : V →ₗ[F] F)
    (zero : ∀ i<n, L (v i)=0) (i : ℕ) : L (v i)=0 := by
  let y (u : List Unit) := v u.length
  have all := short (w:=y) (fun _ => ⟨A,fun u => step u.length⟩) d (List.replicate i ())
  have inc : level F y n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,h,rfl⟩
    exact LinearMap.mem_ker.mpr (zero _ h)
  simpa only [y,List.length_replicate] using LinearMap.mem_ker.mp (inc all)

theorem compare (A B : Module.End F V) (x y : ℕ → V)
    (sx : ∀ i, x (i+1)=A (x i)) (sy : ∀ i, y (i+1)=B (y i))
    (f g : V →ₗ[F] F) (agree : ∀ i<2*finrank F V, f (x i)=g (y i)) (i : ℕ) :
    f (x i)=g (y i) := by
  let L := f.comp (LinearMap.fst F V V)-g.comp (LinearMap.snd F V V)
  apply sub_eq_zero.mp
  exact vanishing (A.prodMap B) (fun i => (x i,y i)) (fun j => Prod.ext (sx j) (sy j))
    (by rw [finrank_prod,two_mul]) L (fun j hj => sub_eq_zero.mpr (agree j hj)) i

end
end DFA.Revision.LinearOrbit
