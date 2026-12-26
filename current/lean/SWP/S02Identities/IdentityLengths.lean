import SWP.S02Identities.Existence
import SWP.S02Identities.TableCounts

/-! Least lengths by finite search, using a factorial witness as a cutoff.
    The computation is intended as a specification, not a practical search. -/
namespace SWP
namespace Least

private def anyP {A : Type} (P : A → Prop) (test : ∀ x, Decidable (P x)) :
    (xs : List A) → Decidable (∃ x, x ∈ xs ∧ P x)
  | [] => isFalse (fun ⟨_,h,_⟩ => nomatch h)
  | a :: xs =>
    match test a with
    | isTrue ha => isTrue ⟨a,List.Mem.head _,ha⟩
    | isFalse ha =>
      match anyP P test xs with
      | isTrue h => isTrue (h.elim fun x hx => ⟨x,List.Mem.tail _ hx.1,hx.2⟩)
      | isFalse hn => isFalse (by
          rintro ⟨x,hx,h⟩
          cases hx with
          | head => exact ha h
          | tail _ ht => exact hn ⟨x,ht,h⟩)

private def allP {A : Type} (P : A → Prop) (test : ∀ x, Decidable (P x)) :
    (xs : List A) → Decidable (∀ x, x ∈ xs → P x)
  | [] => isTrue (fun _ h => nomatch h)
  | a :: xs =>
    match test a with
    | isFalse ha => isFalse (fun h => ha (h a (List.Mem.head _)))
    | isTrue ha =>
      match allP P test xs with
      | isFalse hn => isFalse (fun h => hn (fun x hx => h x (List.Mem.tail _ hx)))
      | isTrue hs => isTrue (by
          intro x hx
          cases hx with
          | head => exact ha
          | tail _ ht => exact hs _ ht)

private def forallFin {k : Nat} (P : Fin k → Prop) (test : ∀ x, Decidable (P x)) :
    Decidable (∀ x, P x) :=
  match allP P test (Catalog.points k) with
  | isTrue h => isTrue (fun x => h x (Catalog.point x))
  | isFalse h => isFalse (fun g => h (fun x _ => g x))

private def letters : List Letter := [.x,.y]
private theorem full : ∀ a, a ∈ letters := by
  intro a
  cases a with
  | x => exact List.Mem.head _
  | y => exact List.Mem.tail _ (List.Mem.head _)

private def permDecision {k : Nat} (t : Table (Fin k)) : Decidable (PermTable t) :=
  let P := fun a => ∀ x y, t x a = t y a → x = y
  let check : ∀ a, Decidable (P a) := fun a =>
    forallFin _ (fun x => forallFin _ (fun y => inferInstanceAs (Decidable (t x a = t y a → x = y))))
  match allP P check letters with
  | isFalse no => isFalse (fun h => no (fun a _ => (h a).1))
  | isTrue yes => isTrue (by
      intro a
      have inj := yes a (full a)
      refine ⟨inj,?_⟩
      intro y
      obtain ⟨x,_,e⟩ := onto_image (fun _ => True) (fun x => t x a) (fun _ _ => trivial)
        (fun x z _ _ => inj x z) y trivial
      exact ⟨x,e⟩)

private theorem perm_congr {k : Nat} {s t : Table (Fin k)}
    (e : ∀ p a, s p a = t p a) (ht : PermTable t) : PermTable s := by
  intro a
  constructor
  · intro p q h
    rw [e,e] at h
    exact (ht a).1 p q h
  · intro q
    obtain ⟨p,hp⟩ := (ht a).2 q
    exact ⟨p,(e p a).trans hp⟩

private def checked {k : Nat} (u v : Word) (t : Table (Fin k)) :=
  ∀ p, run t p u = run t p v

private def pointTest {k : Nat} (u v : Word) (t : Table (Fin k)) : Decidable (checked u v t) :=
  forallFin _ (fun p => inferInstanceAs (Decidable (run t p u = run t p v)))

private def valid (perm : Bool) {k : Nat} (u v : Word) (t : Table (Fin k)) :=
  (perm = true → PermTable t) → checked u v t

private def imp {P Q : Prop} (p : Decidable P) (q : Decidable Q) : Decidable (P → Q) :=
  match q with
  | isTrue h => isTrue (fun _ => h)
  | isFalse no => match p with
    | isTrue yes => isFalse (fun f => no (f yes))
    | isFalse np => isTrue (fun h => (np h).elim)

private def validTest (perm : Bool) {k : Nat} (u v : Word) (t : Table (Fin k)) :
    Decidable (valid perm u v t) :=
  imp (imp (inferInstanceAs (Decidable (perm = true))) (permDecision t)) (pointTest u v t)

def Matches (perm : Bool) (k : Nat) (u v : Word) : Prop :=
  u ≠ v ∧ ∀ t : Table (Fin k), valid perm u v t

private def matchesDecision (perm : Bool) (k : Nat) (u v : Word) :
    Decidable (Matches perm k u v) := by
  letI : Decidable (∀ t : Table (Fin k), valid perm u v t) :=
    match allP (valid perm u v) (validTest perm u v) (SWP.tableEnum (N := k) letters) with
    | isFalse no => isFalse (fun h => no (fun t _ => h t))
    | isTrue yes => isTrue (by
        intro t ht p
        obtain ⟨s,hs,e⟩ := SWP.tableEnum_total letters full t
        have h := yes s hs (fun hp => perm_congr e (ht hp)) p
        rw [Catalog.agree_run e, Catalog.agree_run e] at h
        exact h)
  unfold Matches
  infer_instance

theorem matches_perm {k : Nat} {u v : Word} : Matches true k u v ↔ SIdentity k u v := by
  exact ⟨fun h => ⟨h.1,fun t ht => h.2 t (fun _ => ht)⟩,
    fun h => ⟨h.1,fun t ht => h.2 t (ht rfl)⟩⟩

theorem matches_map {k : Nat} {u v : Word} : Matches false k u v ↔ TIdentity k u v := by
  exact ⟨fun h => ⟨h.1,fun t => h.2 t (fun e => nomatch e)⟩,
    fun h => ⟨h.1,fun t _ => h.2 t⟩⟩

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => Catalog.expand letters fun a => (words n).map (List.cons a)

private theorem listed (u : Word) : u ∈ words u.length := by
  induction u with
  | nil => exact List.Mem.head _
  | cons a u ih =>
    rw [List.length_cons,words]
    apply Catalog.member (full a)
    exact Sweep.mem_map_of ih (List.cons a)

def At (perm : Bool) (k n : Nat) : Prop :=
  ∃ u v, Matches perm k u v ∧ u.length = n ∧ v.length = n

private def atTest (perm : Bool) (k n : Nat) : Decidable (At perm k n) :=
  let pair := fun u v => Matches perm k u v ∧ u.length = n ∧ v.length = n
  let one := fun u => ∃ v, v ∈ words n ∧ pair u v
  let check : ∀ u, Decidable (one u) := fun u => anyP (pair u) (fun v => by
    letI := matchesDecision perm k u v
    unfold pair
    infer_instance) (words n)
  match anyP one check (words n) with
  | isTrue h => isTrue (by obtain ⟨u,_,v,_,hv⟩ := h; exact ⟨u,v,hv⟩)
  | isFalse no => isFalse (by
      rintro ⟨u,v,h,hu,hv⟩
      have a := listed u
      have b := listed v
      rw [hu] at a
      rw [hv] at b
      exact no ⟨u,a,v,b,h,hu,hv⟩)

private def first (P : Nat → Prop) (test : ∀ i, Decidable (P i)) : Nat → Nat
  | 0 => 0
  | b+1 =>
    let m := first P test b
    if @decide (P m) (test m) then m else b+1

private theorem first_spec (P : Nat → Prop) (test : ∀ i, Decidable (P i)) (b : Nat) :
    first P test b ≤ b ∧ ∀ i, i ≤ b → P i → P (first P test b) ∧ first P test b ≤ i := by
  induction b with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro i hi pi
    rw [Nat.eq_zero_of_le_zero hi] at pi
    exact ⟨pi,Nat.zero_le _⟩
  | succ b ih =>
    let m := first P test b
    have hm : m ≤ b := ih.1
    rw [first]
    change (if @decide (P m) (test m) then m else b+1) ≤ b+1 ∧
      ∀ i, i ≤ b+1 → P i → P (if @decide (P m) (test m) then m else b+1) ∧
        (if @decide (P m) (test m) then m else b+1) ≤ i
    cases h : @decide (P m) (test m) with
    | true =>
      have yes : P m := @of_decide_eq_true _ (test m) h
      refine ⟨Nat.le_succ_of_le hm,?_⟩
      intro i hi pi
      cases Nat.eq_or_lt_of_le hi with
      | inl e => exact ⟨yes,Nat.le_trans (Nat.le_succ_of_le hm) (Nat.le_of_eq e.symm)⟩
      | inr lt => exact ih.2 i (Nat.le_of_lt_succ lt) pi
    | false =>
      have no : ¬ P m := @of_decide_eq_false _ (test m) h
      refine ⟨Nat.le_refl _,?_⟩
      intro i hi pi
      cases Nat.eq_or_lt_of_le hi with
      | inl e => rw [e] at pi; exact ⟨pi,Nat.le_of_eq e.symm⟩
      | inr lt => exact (no (ih.2 i (Nat.le_of_lt_succ lt) pi).1).elim

def length (perm : Bool) (k : Nat) := first (At perm k) (atTest perm k) (baseline k)

theorem spec (perm : Bool) (k : Nat) : At perm k (length perm k) ∧
    ∀ n, At perm k n → length perm k ≤ n := by
  have hbase : At perm k (baseline k) := by
    cases perm with
    | false =>
      obtain ⟨u,v,h,hu,hv⟩ := witness k
      exact ⟨u,v,matches_map.mpr h,hu,hv⟩
    | true =>
      obtain ⟨u,v,h,hu,hv⟩ := permutation_identity_exists k
      exact ⟨u,v,matches_perm.mpr h,hu,hv⟩
  have h := first_spec (At perm k) (atTest perm k) (baseline k)
  refine ⟨(h.2 _ (Nat.le_refl _) hbase).1,?_⟩
  intro n hn
  cases Nat.le_total n (baseline k) with
  | inl le => exact (h.2 n le hn).2
  | inr le => exact Nat.le_trans h.1 le
end Least

def hT (k : Nat) := Least.length false k
def hS (k : Nat) := Least.length true k

theorem hT_spec (k : Nat) :
    (∃ u v, TIdentity k u v ∧ u.length = hT k ∧ v.length = hT k) ∧
    ∀ u v, TIdentity k u v → u.length = v.length → hT k ≤ u.length := by
  obtain ⟨⟨u,v,h,a,b⟩,minor⟩ := Least.spec false k
  exact ⟨⟨u,v,Least.matches_map.mp h,a,b⟩,fun x y hx eq =>
    minor _ ⟨x,y,Least.matches_map.mpr hx,rfl,eq.symm⟩⟩

theorem hS_spec (k : Nat) :
    (∃ u v, SIdentity k u v ∧ u.length = hS k ∧ v.length = hS k) ∧
    ∀ u v, SIdentity k u v → u.length = v.length → hS k ≤ u.length := by
  obtain ⟨⟨u,v,h,a,b⟩,minor⟩ := Least.spec true k
  exact ⟨⟨u,v,Least.matches_perm.mp h,a,b⟩,fun x y hx eq =>
    minor _ ⟨x,y,Least.matches_perm.mpr hx,rfl,eq.symm⟩⟩
end SWP
