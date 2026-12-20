import Formula

namespace Reversal

def piece (w : ℕ → Fin 5) (x m : ℕ) : Word :=
  List.ofFn (fun i : Fin m => w (x + i.val))

theorem piece_length (w : ℕ → Fin 5) (x m : ℕ) : (piece w x m).length = m := by
  simp [piece]

theorem piece_start (w : ℕ → Fin 5) (x m : ℕ) : Starts w x (piece w x m) := by
  intro j hj
  simp [piece]

theorem divided (w : ℕ → Fin 5) (x k : ℕ) :
    ∃ ys : List Word, ys.length = k ∧ ys.flatten.length = k ∧
      (∀ y ∈ ys, y ≠ [] ∧ Factor w y.reverse) ∧ Starts w x ys.flatten := by
  induction k generalizing x with
  | zero => exact ⟨[],rfl,rfl,by simp,fun i hi => by simp at hi⟩
  | succ k ih =>
    obtain ⟨ys,hy,hf,rev,h⟩ := ih (x+1)
    refine ⟨[w x]::ys,by simp [hy],by simp [hf],?_,?_⟩
    · intro y hmem
      rcases List.mem_cons.mp hmem with rfl|mem
      · refine ⟨by simp,x,?_⟩
        simp only [List.reverse_singleton]
        intro i hi
        have : i = 0 := by simp at hi; omega
        subst i
        simp
      exact rev y mem
    · rw [List.flatten_cons,starts_append]
      refine ⟨?_,h⟩
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst i
      simp

theorem occurrence_of_copy {w : ℕ → Fin 5} {x k m : ℕ} (hm : 0 < m)
    (h : Copy w x (m+k) m) : Occurs w k := by
  obtain ⟨ys,hy,hf,rev,g⟩ := divided w (x+m) k
  refine ⟨piece w x m,ys,List.length_pos_iff.mp (by rwa [piece_length]),hy,rev,x,?_⟩
  rw [starts_append,starts_append,List.length_append,piece_length,hf]
  refine ⟨⟨piece_start w x m,g⟩,?_⟩
  intro j hj
  rw [piece_length] at hj
  have u := h (x+j) (by omega) (by omega)
  rw [show x+j+(m+k)=x+(m+k)+j by omega] at u
  exact (piece_start w x m j (by rwa [piece_length])).trans u

theorem avoidance_iff {w : ℕ → Fin 5} {k : ℕ} (ho : Oriented w) :
    ¬ Occurs w k ↔ GapFree w k :=
  ⟨fun f _ _ hm h => f (occurrence_of_copy hm h),avoidance ho⟩

end Reversal
