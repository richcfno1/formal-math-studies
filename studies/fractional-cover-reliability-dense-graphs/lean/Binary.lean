import Independent
import Parameters

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V}

def form (s : Finset V) : Label V := fun x => if x ∈ s then 0 else 2

theorem formInj : Function.Injective (@form V) := by
  intro a b h
  ext x
  have z := congrFun h x
  unfold form at z
  split at z <;> split at z <;> simp_all

theorem formCover {s : Finset V} : Cover G (form s) ↔ Free G s := by
  constructor
  · intro h x u y v e
    have z := h x y e
    simp [form,u,v] at z
  intro h x y e
  by_cases u : x ∈ s
  · have : y ∉ s := fun b => (h x u y b) e
    simp [form,this]
  simp [form,u]

variable [Fintype V]

def binary (G : SimpleGraph V) := (valid G).filter (fun c => mult c 1=0)

theorem binaryEq (G : SimpleGraph V) : binary G = (independent G).image form := by
  ext c
  simp only [binary,valid,Finset.mem_filter,Finset.mem_univ,true_and,oneLabel,Finset.mem_image,
    independent]
  constructor
  · rintro ⟨h,b⟩
    let s := Finset.univ.filter (fun x => c x=0)
    have q : form s=c := by
      ext x
      have := b x
      simp only [form,s,Finset.mem_filter,Finset.mem_univ,true_and]
      split <;> omega
    exact ⟨s,formCover.mp (q.symm ▸ h),q⟩
  rintro ⟨s,h,rfl⟩
  exact ⟨formCover.mpr h,fun x => by simp [form]; split <;> decide⟩

theorem binaryCount (G : SimpleGraph V) : (binary G).card = (independent G).card := by
  rw [binaryEq,Finset.card_image_of_injective _ formInj]

theorem binaryContribution (G : SimpleGraph V) (e : ℝ) :
    ∑ c ∈ binary G, weight ((1-e)/2) e c =
      (independent G).card * ((1-e)/2)^Fintype.card V := by
  rw [← binaryCount,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro c h
  have u : mult c 1=0 := (Finset.mem_filter.mp h).2
  have l := counts c
  rw [weight,show 1-(1-e)/2-e=(1-e)/2 by ring,u,pow_zero,mul_one,← pow_add,
    show mult c 2 + mult c 0 = Fintype.card V by omega]

theorem binaryLower (G : SimpleGraph V) {e : ℝ} (h : Small (Fintype.card V) e) :
    (independent G).card * ((1-e)/2)^Fintype.card V ≤ prob G ((1-e)/2) e := by
  rw [← binaryContribution,prob]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun c _ _ => weightPos h.second.valid c)

theorem binaryUpper (G : SimpleGraph V) {e : ℝ} (h : Small (Fintype.card V) e) :
    prob G ((1-e)/2) e ≤
      (independent G).card * ((1-e)/2)^Fintype.card V + 3^(Fintype.card V)*e := by
  rw [validSplit _ _ _ (fun c => mult c 1=0),←binaryContribution]
  apply add_le_add le_rfl
  apply unionBound (G:=G) (Finset.filter_subset _ _) h.1.le
  intro c hc
  have l : 1 ≤ mult c 1 := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hc).2
  rw [weight,show 1-(1-e)/2-e=(1-e)/2 by ring,mul_comm _ (e^_),mul_assoc,← pow_add]
  have a := h.second.1.le
  have b : (1-e)/2 ≤ 1 := by linarith [h.1]
  exact (mul_le_of_le_one_right (pow_nonneg h.1.le _) (pow_le_one₀ a b)).trans
    (by simpa using pow_le_pow_of_le_one h.1.le h.upper l)

theorem fewer {e : ℝ} (h : Small (Fintype.card V) e)
    (u : (independent G).card < (independent H).card) :
    prob G ((1-e)/2) e < prob H ((1-e)/2) e := by
  have a : ((independent G).card:ℝ)+1 ≤ (independent H).card := by exact_mod_cast u
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) h.loss (Fintype.card V)
  have z := pow_nonneg h.second.1.le (Fintype.card V)
  refine (binaryUpper G h).trans_lt (lt_of_lt_of_le ?_ (binaryLower H h))
  linarith [h.2.2,mul_le_mul_of_nonneg_right a z]

end
end FRel
