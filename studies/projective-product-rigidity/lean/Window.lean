import Binary

/-! # A variational recurrence on pairs of indices -/
namespace Projective
open Finset Matrix
noncomputable section
variable {H I J K : Type} {A : Matrix I J ℝ} {B : Matrix J K ℝ}

def weight (A : Matrix I J ℝ) (r : Fin 2 → I) (s : Fin 2 → J) : ℝ :=
  tau (slice A r s)

theorem weight_nonneg (hA : Positive A) (r : Fin 2 → I) (s : Fin 2 → J) :
    0 ≤ weight A r s := (tau_exact (pos_slice hA r s)).1.2.1

theorem slice_cap {a : ℝ} (h : Cap A a) (r : Fin 2 → I) (s : Fin 2 → J) :
    Cap (slice A r s) a :=
  ⟨pos_slice h.1 r s,h.2.1,h.2.2.1,fun i j k l => h.2.2.2 (r i) (r j) (s k) (s l)⟩

theorem max_rectangle [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (hA : Positive A) :
    ∃ r s, tau A = weight A r s := by
  obtain ⟨hc,i,j,k,l,he⟩ := tau_exact hA
  refine ⟨![i,j],![k,l],?_⟩
  exact ((tau_eq (slice_cap hc ![i,j] ![k,l])).mpr ⟨0,1,0,1,he⟩).symm

variable [Fintype J]

theorem window_upper (hA : Positive A) (hB : Positive B) {d : J → ℝ} (hd : Gate d)
    (r : Fin 2 → I) (t : Fin 2 → K) :
    ∃ s : Fin 2 → J, weight (mix A B d) r t ≤ weight A r s * weight B s t := by
  obtain ⟨hc,i,j,k,l,he⟩ := tau_exact (pos_slice (pos_mix hA hB hd) r t)
  obtain ⟨s,u,hu,hg⟩ := pair_reduction hA hB hd (i := r i) (j := r j)
    (k := t k) (l := t l) (a := weight (mix A B d) r t) he
  have ha := pos_stretch (pos_slice hA r s) hu
  have hb := pos_slice hB s t
  have hm := (tau_exact (pos_mul ha hb)).1
  have h := submultiplicative ha hb
  rw [tau_stretch (pos_slice hA r s) hu] at h
  refine ⟨s,le_trans ?_ h⟩
  by_contra! hn
  have e := gap_lt hm.1 hm.2.1 hc.2.2.1 hn i j k l
  exact (lt_of_le_of_lt (hm.2.2.2 i j k l) e).not_ge hg

/-- Zeros are allowed in the gate. Outside two chosen indices all entries vanish. -/
def Sparse (d : J → ℝ) : Prop :=
  Gate d ∧ ∃ s : Fin 2 → J, ∀ j, (∀ t, j ≠ s t) → d j = 0

theorem lift_gate (A : Matrix I J ℝ) (B : Matrix J K ℝ) (s : Fin 2 → J)
    {u : Fin 2 → ℝ} (hu : ∀ t, 0 < u t) :
    ∃ d : J → ℝ, Sparse d ∧ ∀ i k, mix A B d i k = ∑ t, u t * (A i (s t) * B (s t) k) := by
  classical
  let d := fun j => ∑ t : Fin 2, if s t = j then u t else 0
  have hn (j : J) (t : Fin 2) (_ : t ∈ univ) : 0 ≤ if s t = j then u t else 0 := by
    split
    · exact (hu t).le
    · exact le_rfl
  refine ⟨d,⟨⟨fun j => sum_nonneg (hn j),s 0,?_⟩,s,?_⟩,?_⟩
  · exact (sum_pos_iff_of_nonneg (hn _)).mpr ⟨0,mem_univ _,by simpa using hu 0⟩
  · intro j hj
    exact sum_eq_zero fun t _ => ite_eq_right (hj t).symm
  · intro i k
    rw [mix_entry]
    simp only [d,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by simp

theorem window_attained (hA : Positive A) (hB : Positive B)
    (r : Fin 2 → I) (s : Fin 2 → J) (t : Fin 2 → K) :
    ∃ d : J → ℝ, Sparse d ∧ weight (mix A B d) r t = weight A r s * weight B s t := by
  obtain ⟨u,hu,he⟩ := binary_optimum (pos_slice hA r s) (pos_slice hB s t)
  obtain ⟨d,hd,hd'⟩ := lift_gate A B s hu
  have e : slice (mix A B d) r t = mix (slice A r s) (slice B s t) u := by
    ext i k
    rw [mix_entry]
    exact hd' (r i) (t k)
  exact ⟨d,hd,by rw [weight,e]; exact he⟩

end
end Projective
