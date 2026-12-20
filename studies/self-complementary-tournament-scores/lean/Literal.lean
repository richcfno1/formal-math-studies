import Realization
import Stockmeyer

namespace Score
noncomputable section
open Finset
open scoped Classical

def Tournament.arc {n : ℕ} (T : Tournament n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ e : Game n, T.winner e = i ∧ j ∈ e.val

def Tournament.connected {n : ℕ} (T : Tournament n) : Prop :=
  ∀ i j, Relation.ReflTransGen T.arc i j

theorem cuts_iff_paths {n : ℕ} (T : Tournament n) : T.strong ↔ T.connected := by
  constructor
  · intro h i j
    let U := univ.filter (fun k => Relation.ReflTransGen T.arc i k)
    have inside (k : Fin n) : k ∈ U ↔ Relation.ReflTransGen T.arc i k := by simp [U]
    by_contra g
    have neg : j ∉ U := (inside j).not.mpr g
    obtain ⟨e,p,q⟩ := h U (card_pos.mpr ⟨i,(inside i).mpr .refl⟩)
      (by simpa using card_lt_univ_of_notMem neg)
    apply q
    intro k hk
    by_cases eq : T.winner e = k
    · exact eq ▸ p
    exact (inside k).mpr (((inside _).mp p).tail ⟨eq,e,rfl,hk⟩)
  · intro h U pos small
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show U.card < (univ : Finset (Fin n)).card by simpa)
    by_contra! no
    have closed (k : Fin n) (p : Relation.ReflTransGen T.arc i k) : k ∈ U := by
      induction p with
      | refl => exact hi
      | tail _ a ih =>
        obtain ⟨_,e,rfl,hk⟩ := a
        exact no e ih hk
    exact hj (closed j (h i j))

def Sequences (strong : Prop) (n : ℕ) (s : List ℕ) :=
  s.length = n ∧ s.Pairwise (· ≤ ·) ∧
    (∀ i : ℕ, i < n/2 → s[i]! + s[n-1-i]! = n-1) ∧
    ∃ T : Tournament n, (∀ i, T.wins i = s[i.val]!) ∧ (strong → T.connected)

def number (strong : Prop) (n : ℕ) := Nat.card {s // Sequences strong n s}

theorem literal_eq (strict : Prop) (n : ℕ) : number strict n =
    Nat.card {s // Scores strict n s} := by
  have q : Sequences strict n = Scores strict n := by
    funext s
    apply propext
    rw [scores_iff]
    simp only [Sequences,Actual,data,cuts_iff_paths]
  unfold number
  rw [q]

theorem literal :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      let g := (2:ℝ)^n / Real.sqrt (Real.sqrt ((n:ℝ)^3))
      c * g ≤ (number False n:ℝ) ∧ (number False n:ℝ) ≤ C * g ∧
      c * g ≤ (number True n:ℝ) ∧ (number True n:ℝ) ≤ C * g := by
  simp only [literal_eq]
  exact stockmeyer

end
end Score
