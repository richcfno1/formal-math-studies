import WallCount
import Transforms

namespace Water
open Finset
open scoped Classical
variable {N m d r k q : ℕ} {w : Weight (N+1) m}

theorem mark_pivot (e : Exchangeable w) {f : Word (N+1) m}
    (h : 0 < w f) (i : Fin (N+1)) (d : ℕ) :
    Marked w d (walls f i d) 0 0 := by
  let σ := Equiv.swap i (Fin.last N)
  refine ⟨f ∘ σ,by rwa [e],?_,?_⟩
  · rw [pattern_zero]
    simp
  · rw [walls_perm,show σ (Fin.last N) = i by simp [σ]]

theorem supports (a : ∀ f, 0 ≤ w f)
    (l : k ≤ q) (t : r+q ≤ N) (u : 0 < A w d (N-q) q) : 0 < A w d r k := by
  obtain ⟨f,h,p⟩ := (mass_witness a).mp u
  apply (mass_witness a).mpr
  refine ⟨f,h,?_,?_⟩
  · intro j x
    exact p.1 j (by omega)
  · intro j x y
    exact p.2 j x (by omega)

theorem threshold_support (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (h : 0 < d)
    (t : r+k ≤ N) :
    0 < A w d r k ↔ ∃ f i, 0 < w f ∧ k ≤ walls f i d ∧ r + walls f i d ≤ N := by
  constructor
  · intro v
    obtain ⟨f,b,p⟩ := (mass_witness a).mp v
    have l : Marked w d (walls f (Fin.last N) d) r k := ⟨f,b,p,rfl⟩
    obtain ⟨j,u,_⟩ := finish e a h t l
    exact ⟨f,Fin.last N,b,j,u⟩
  · rintro ⟨f,i,b,l,v⟩
    have y := (finish e a h (by omega) (mark_pivot e b i d)).2.2
    exact supports a l v y

def Possible (w : Weight (N+1) m) (u : ℕ → ℝ) (q : ℕ) :=
  ∃ f i j, 0 < w f ∧ j+1 < m ∧ u j < u (j+1) ∧ walls f i (j+1) = q

theorem available (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) {u : ℕ → ℝ} (l : Monotone u)
    (t : r+k ≤ N) :
    0 < array w u r k ↔ ∃ q, Possible w u q ∧ k ≤ q ∧ r+q ≤ N := by
  have z (j : ℕ) : 0 ≤ inc u j := sub_nonneg.mpr (l (Nat.le_succ _))
  have p (j : ℕ) : 0 ≤ A w (j+1) r k := mass_nonneg a _
  unfold array
  rw [sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (z j) (p j))]
  constructor
  · rintro ⟨j,v,b⟩
    rw [mem_range] at v
    have y := pos_of_mul_pos_left b (p j)
    have g := pos_of_mul_pos_right b (z j)
    obtain ⟨f,i,d,o,n⟩ := (threshold_support e a (by omega) t).mp g
    exact ⟨_,⟨f,i,j,d,by omega,sub_pos.mp y,rfl⟩,o,n⟩
  · rintro ⟨_,⟨f,i,j,d,o,b,rfl⟩,g,n⟩
    exact ⟨j,mem_range.mpr (by omega),mul_pos (sub_pos.mpr b)
      ((threshold_support e a (by omega) t).mpr ⟨f,i,d,g,n⟩)⟩

end Water
