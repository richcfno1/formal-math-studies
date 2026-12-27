import Recursion
import Collision

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

open scoped Classical
variable {T : Matrix I I F}

def Follows (a b : I → F) (Z T A B : Matrix I I F) (n : ℕ) : Prop :=
  Diag a A ∧ Diag b B ∧ ∀ i j, i < j → gap i j ≤ n →
    (A*B-B*A) i j = Z i j ∧ FreeAt a A B i j = T i j

def completion (a b : I → F) (Z T A B : Matrix I I F) : Prop :=
  Solves a b Z A B ∧ ∀ i j, i < j → FreeAt a A B i j = T i j

theorem step_free (hs : Separate a b) {n : ℕ} (h : Follows a b Z T A B n) :
    ∃ C D, Follows a b Z T C D (n+1) := by
  obtain ⟨ha,hb,he⟩ := h
  have hv (i j : I) : ∃ u v : F,
      ((¬ i < j ∨ gap i j ≤ n) → u = A i j ∧ v = B i j) ∧
      (i < j → gap i j ≤ n+1 →
        (a i-a j)*v - (b i-b j)*u = Z i j - rest A B i j + rest B A i j ∧
        (if a i = a j then v else u) = T i j) := by
    by_cases hh : i < j ∧ n < gap i j
    · have hq := hs i j hh.1
      obtain ⟨u,v,eq,ef⟩ := scalar_solve (a i-a j) (b i-b j)
        (Z i j - rest A B i j + rest B A i j) (T i j)
        (by simpa only [ne_eq,sub_eq_zero] using hq)
      exact ⟨u,v,fun g => (g.elim (fun hl => hl hh.1) (fun hl => hh.2.not_ge hl)).elim,
        fun _ _ => ⟨eq,by simpa only [sub_eq_zero] using ef⟩⟩
    refine ⟨A i j,B i j,fun _ => ⟨rfl,rfl⟩,fun hij _ => ?_⟩
    have hg := he i j hij (le_of_not_gt (fun h₀ => hh ⟨hij,h₀⟩))
    exact ⟨(comm_entry ha hb hij).mp hg.1,hg.2⟩
  choose u v hg hf using hv
  let C := Matrix.of u
  let D := Matrix.of v
  have hC : Diag a C := by
    constructor
    · intro i j h
      exact (hg i j (Or.inl (fun ht => h ht.le))).1.trans (ha.1 i j h)
    · intro i
      exact (hg i i (Or.inl (lt_irrefl _))).1.trans (ha.2 i)
  have hD : Diag b D := by
    constructor
    · intro i j h
      exact (hg i j (Or.inl (fun ht => h ht.le))).2.trans (hb.1 i j h)
    · intro i
      exact (hg i i (Or.inl (lt_irrefl _))).2.trans (hb.2 i)
  have h₁ : Reads C A n := fun i j _ hx => (hg i j (Or.inr hx)).1
  have h₂ : Reads D B n := fun i j _ hx => (hg i j (Or.inr hx)).2
  refine ⟨C,D,hC,hD,fun i j hij hl => ?_⟩
  rw [comm_entry hC hD hij,rest_eq h₁ h₂ hl,rest_eq h₂ h₁ hl]
  exact hf i j hij hl

theorem gap_bound (i j : I) : gap i j ≤ Fintype.card I :=
  (Nat.sub_le _ _).trans (Finset.card_le_univ _)

theorem fill_free (hs : Separate a b) (hz : Strict Z) (T : Matrix I I F) :
    ∃ A B, completion a b Z T A B := by
  have aux (n : ℕ) : ∃ A B, Follows a b Z T A B n := by
    induction n with
    | zero =>
      have hd (d : I → F) : Diag d (Matrix.diagonal d) :=
        ⟨fun i j h => Matrix.diagonal_apply_ne _ (fun g => h g.le), Matrix.diagonal_apply_eq d⟩
      exact ⟨_,_,hd a,hd b,fun _ _ h ht => ((gap_pos h).not_ge ht).elim⟩
    | succ n ih =>
      obtain ⟨A,B,h⟩ := ih
      exact step_free hs h
  obtain ⟨A,B,h1,h2,he⟩ := aux (Fintype.card I)
  refine ⟨A,B,⟨h1,h2,?_⟩,fun i j h => (he i j h (gap_bound ..)).2⟩
  ext i j
  by_cases h : i < j
  · exact (he i j h (gap_bound ..)).1
  exact (strict_comm h1.1 h2.1 i j h).trans (hz i j h).symm

theorem determined {C D : Matrix I I F} (hs : Separate a b)
    (h : completion a b Z T A B) (g : completion a b Z T C D) : A = C ∧ B = D := by
  obtain ⟨⟨ha,hb,he⟩,hf⟩ := h
  obtain ⟨⟨hc,hd,hg⟩,hh⟩ := g
  have aux (n : ℕ) : Reads A C n ∧ Reads B D n := by
    induction n with
    | zero =>
      exact ⟨fun _ _ h ht => ((gap_pos h).not_ge ht).elim,
        fun _ _ h ht => ((gap_pos h).not_ge ht).elim⟩
    | succ n ih =>
      have step (i j : I) (hij : i < j) (hl : gap i j ≤ n+1) :
          A i j = C i j ∧ B i j = D i j := by
        have h1 := (comm_entry ha hb hij).mp (congrFun (congrFun he i) j)
        have h2 := (comm_entry hc hd hij).mp (congrFun (congrFun hg i) j)
        rw [rest_eq ih.1 ih.2 hl,rest_eq ih.2 ih.1 hl] at h1
        exact scalar_unique (t := T i j) (by simpa only [ne_eq,sub_eq_zero] using hs i j hij)
          h1 h2 (by simpa only [sub_eq_zero,FreeAt] using hf i j hij)
          (by simpa only [sub_eq_zero,FreeAt] using hh i j hij)
      exact ⟨fun i j h ht => (step i j h ht).1,fun i j h ht => (step i j h ht).2⟩
  have unique {X Y : Matrix I I F} {d : I → F} (hx : Diag d X) (hy : Diag d Y)
      (hr : Reads X Y (Fintype.card I)) : X = Y := by
    ext i j
    by_cases h : i ≤ j
    · rcases h.eq_or_lt with rfl|hij
      · exact (hx.2 i).trans (hy.2 i).symm
      exact hr i j hij (gap_bound ..)
    exact (hx.1 i j h).trans (hy.1 i j h).symm
  exact ⟨unique ha hc (aux _).1,unique hb hd (aux _).2⟩

theorem onto_iff : Onto a b ↔ Separate a b := by
  refine ⟨onto_separate,?_⟩
  intro hs Z hz
  obtain ⟨A,B,h⟩ := fill_free hs hz 0
  exact ⟨A,B,h.1⟩

end Pinned
