import Window

/-!
# Optimal diagonal weights on a chain

A dynamic program has an ordered pair of states at each boundary. The
recurrence takes a maximum over pairs, and the weight of a path is the
product of the individual two-by-two Birkhoff coefficients.
-/
namespace Projective
open Finset Matrix
noncomputable section

variable {I K : Type}

def peak {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) : ℝ :=
  f (Classical.choose (exists_max_image univ f univ_nonempty))

theorem le_peak {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) (j : J) :
    f j ≤ peak f :=
  (Classical.choose_spec (exists_max_image univ f univ_nonempty)).2 j (mem_univ j)

theorem peak_at {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) : ∃ j, peak f = f j :=
  ⟨_,rfl⟩

def optimum (t : Fin 2 → K) : {I : Type} → Cascade K I → (Fin 2 → I) → ℝ
  | _, .last A, r => weight A.data r t
  | _, @Cascade.next _ _ _ _ _ A C, r =>
    peak (fun s => weight A.data r s * optimum t C s)

/-- Matrices obtained by inserting nonnegative nonzero diagonal weights. -/
def gated : {I : Type} → Cascade K I → Matrix I K ℝ → Prop
  | _, .last A, M => M = A.data
  | _, @Cascade.next _ _ _ _ _ A C, M => ∃ d B, Gate d ∧ gated C B ∧ M = mix A.data B d

/-- The same construction using at most two active indices at every boundary. -/
def thin : {I : Type} → Cascade K I → Matrix I K ℝ → Prop
  | _, .last A, M => M = A.data
  | _, @Cascade.next _ _ _ _ _ A C, M => ∃ d B, Sparse d ∧ thin C B ∧ M = mix A.data B d

theorem thin_gated {C : Cascade K I} {M : Matrix I K ℝ} (h : thin C M) : gated C M := by
  induction C with
  | last A => exact h
  | next A C ih =>
    rw [thin] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    exact ⟨d,B,hd.1,ih hB,rfl⟩

theorem gated_positive {C : Cascade K I} {M : Matrix I K ℝ} (h : gated C M) : Positive M := by
  induction C with
  | last A => rw [gated] at h; rw [h]; exact A.bound.1
  | next A C ih =>
    rw [gated] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    exact pos_mix A.bound.1 (ih hB) hd

theorem optimum_bound {C : Cascade K I} {M : Matrix I K ℝ} (h : gated C M)
    (r : Fin 2 → I) (t : Fin 2 → K) : weight M r t ≤ optimum t C r := by
  induction C with
  | last A => rw [gated] at h; rw [h]; exact le_rfl
  | next A C ih =>
    rw [gated] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    obtain ⟨s,hs⟩ := window_upper A.bound.1 (gated_positive hB) hd r t
    rw [optimum]
    apply hs.trans
    exact (mul_le_mul_of_nonneg_left (ih hB s) (weight_nonneg A.bound.1 r s)).trans
      (le_peak (fun s => weight A.data r s * optimum t C s) s)

theorem optimum_thin (C : Cascade K I) (r : Fin 2 → I) (t : Fin 2 → K) :
    ∃ M, thin C M ∧ weight M r t = optimum t C r := by
  induction C with
  | last A => exact ⟨A.data,rfl,rfl⟩
  | next A C ih =>
    rw [optimum]
    obtain ⟨s,hs⟩ := peak_at (fun s => weight A.data r s * optimum t C s)
    obtain ⟨B,hB,hB'⟩ := ih s
    obtain ⟨d,hd,e⟩ := window_attained A.bound.1 (gated_positive (thin_gated hB)) r s t
    exact ⟨mix A.data B d,⟨d,B,hd,hB,rfl⟩,by rw [e,hs,hB']⟩

variable [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

def pathValue (C : Cascade K I) : ℝ :=
  peak (fun r => peak (fun t => optimum t C r))

theorem path_bound {C : Cascade K I} {M : Matrix I K ℝ} (h : gated C M) :
    tau M ≤ pathValue C := by
  obtain ⟨r,t,e⟩ := max_rectangle (gated_positive h)
  rw [e]
  exact (optimum_bound h r t).trans <| (le_peak (fun t => optimum t C r) t).trans
    (le_peak (fun r => peak (fun t => optimum t C r)) r)

/-- The maximum over all gates is attained by sparse ones. -/
theorem path_optimum (C : Cascade K I) :
    (∀ M, gated C M → tau M ≤ pathValue C) ∧ ∃ M, thin C M ∧ tau M = pathValue C := by
  refine ⟨fun _ h => path_bound h,?_⟩
  obtain ⟨r,hr⟩ := peak_at (fun r => peak (fun t => optimum t C r))
  obtain ⟨t,ht⟩ := peak_at (fun t => optimum t C r)
  obtain ⟨M,hM,he⟩ := optimum_thin C r t
  have h := thin_gated hM
  refine ⟨M,hM,(path_bound h).antisymm ?_⟩
  rw [pathValue,hr,ht,← he]
  have hp := gated_positive h
  exact exact_le (tau_exact (pos_slice hp r t)) (slice_cap (tau_exact hp).1 r t)

end
end Projective
