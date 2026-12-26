import Green

/-!
Binary protocols. A baseline and experiments with at most two unit shunts
already determine all binary experiments even on a dense graph.
-/

namespace Shunt
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (A B : Net V) {g : V → ℝ}

def Binary (g : V → ℝ) := ∀ i, g i = 0 ∨ g i = 1

def pair (a b i : V) : ℝ := if i = a ∨ i = b then 1 else 0

def SparseMatch : Prop :=
  response A 0 = response B 0 ∧ ∀ i j, response A (pair i j) = response B (pair i j)

def Match : Prop := response A 0 = response B 0 ∧ kernel A = kernel B

omit [Fintype V] [DecidableEq V] in
theorem binary_nn (hg : Binary g) (i : V) : 0 ≤ g i := by
  rcases hg i with h | h <;> simp [h]

omit [Fintype V] in
theorem pair_binary (i j : V) : Binary (pair i j) := by
  intro k
  unfold pair
  split <;> simp

theorem binary_contrast (hg : Binary g) :
    contrast A B g = (response A g - response A 0) - (response B g - response B 0) := by
  rw [contrast_eq A B (binary_nn hg)]
  have hz : ∑ i, shift A B g i = 0 := by
    apply sum_eq_zero
    intro i _
    rcases hg i with h | h <;> simp [shift,h]
  rw [hz,sub_zero]

theorem contrast_pos (hg : Binary g) (hle : ∀ i j, g i = 1 → g j = 1 →
    kernel A i j ≤ kernel B i j) {a b : V}
    (ha : g a = 1) (hb : g b = 1) (hlt : kernel A a b < kernel B a b) :
    0 < contrast A B g := by
  have hp (C : Net V) (i : V) (hi : g i = 1) : 0 < flow C g i :=
    flow_pos C (binary_nn hg) (by rw [hi]; exact zero_lt_one)
  have hnn (i j : V) : 0 ≤ (kernel B i j - kernel A i j) * flow A g i * flow B g j := by
    rcases hg i with h | h
    · simp [flow,h]
    rcases hg j with k | k
    · simp [flow,k]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hle i j h k)) (hp A _ h).le) (hp B _ k).le
  apply sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j)
  refine ⟨a,mem_univ _,sum_pos' (fun j _ => hnn a j) ⟨b,mem_univ _,?_⟩⟩
  exact mul_pos (mul_pos (sub_pos.mpr hlt) (hp A _ ha)) (hp B _ hb)

theorem pair_rule (h : SparseMatch A B) (a b : V)
    (hle : ∀ i j, (i = a ∨ i = b) → (j = a ∨ j = b) → kernel A i j ≤ kernel B i j) :
    kernel B a b ≤ kernel A a b := by
  by_contra! hlt
  have hp := pair_binary a b
  have hc := contrast_pos A B hp (fun i j hi hj => hle i j
      (by by_contra hn; simp [pair,hn] at hi) (by by_contra hn; simp [pair,hn] at hj))
    (by simp [pair]) (by simp [pair]) hlt
  rw [binary_contrast A B hp, h.1, h.2, sub_self] at hc
  exact lt_irrefl _ hc

theorem sparse_symm (h : SparseMatch A B) : SparseMatch B A :=
  ⟨h.1.symm, fun i j => (h.2 i j).symm⟩

theorem diag_rule (h : SparseMatch A B) (a : V) : kernel B a a ≤ kernel A a a := by
  by_contra! hlt
  apply hlt.not_ge
  apply pair_rule A B h a a
  rintro i j (rfl|rfl) (rfl|rfl) <;> exact hlt.le

theorem entry_rule (h : SparseMatch A B) (a b : V) : kernel B a b ≤ kernel A a b := by
  by_contra! hlt
  apply hlt.not_ge
  apply pair_rule A B h a b
  rintro i j (rfl|rfl) (rfl|rfl)
  · exact diag_rule B A (sparse_symm A B h) _
  · exact hlt.le
  · rw [kernel_symm A, kernel_symm B]
    exact hlt.le
  · exact diag_rule B A (sparse_symm A B h) _

theorem match_of_sparse (h : SparseMatch A B) : Match A B := by
  refine ⟨h.1,?_⟩
  funext i j
  exact le_antisymm (entry_rule B A (sparse_symm A B h) i j) (entry_rule A B h i j)

theorem match_diff (h : Match A B) (hg : ∀ i, 0 ≤ g i) :
    response A g - response B g = ∑ i, shift A B g i := by
  have hd := contrast_eq A B hg
  have hz : contrast A B g = 0 := by simp [contrast,h.2]
  rw [hz,h.1] at hd
  linarith

theorem binary_iff : SparseMatch A B ↔ ∀ g : V → ℝ, Binary g → response A g = response B g := by
  constructor
  · intro h g hg
    have hc := binary_contrast A B hg
    simp [contrast,(match_of_sparse A B h).2,h.1] at hc
    linarith
  · intro h
    exact ⟨h 0 (fun _ => Or.inl rfl), fun i j => h _ (pair_binary i j)⟩

theorem match_iff : Match A B ↔ SparseMatch A B := by
  refine ⟨fun h => (binary_iff A B).mpr ?_, match_of_sparse A B⟩
  intro g hg
  have hc := binary_contrast A B hg
  simp [contrast,h.2,h.1] at hc
  linarith

theorem recover_green (h : Match A B) (hb : base A = base B) : green A = green B := by
  funext i j
  have he := congrFun (congrFun h.2 i) j
  unfold kernel at he
  rw [hb] at he
  have hpos := mul_pos (base_pos B i) (base_pos B j)
  exact add_right_cancel ((div_left_inj₀ hpos.ne').mp he)

theorem recover_nodal (h : green A = green B) : nodal A 0 = nodal B 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := nodal_surjective B (g := 0) (fun _ => le_rfl) (nodal A 0 x)
  have he : y = x := by
    funext i
    rw [← green_action B i y, hy, ← h, green_action]
  rw [he] at hy
  exact hy.symm

theorem recover_edge (h : nodal A 0 = nodal B 0) : A.edge = B.edge := by
  funext i j
  by_cases he : i = j
  · subst i; rw [A.diag, B.diag]
  have hi (C : Net V) : nodal C 0 (pulse j) i = -C.edge i j := by
    simp [nodal_apply,pulse,he]
  rw [← neg_inj, ← hi A, ← hi B, h]

/-- Resolving the unknown baseline voltages recovers every physical parameter. -/
theorem recover (h : Match A B) (hb : base A = base B) : A = B := by
  have hn := recover_nodal A B (recover_green A B h hb)
  have hf : A.feed = B.feed := by
    change voltage A 0 = voltage B 0 at hb
    rw [← volt_eq A (g := 0) (fun _ => le_rfl), hb, hn, volt_eq B (g := 0) (fun _ => le_rfl)]
  have hl : A.leak = B.leak := by
    funext i
    have hz := congrFun (DFunLike.congr_fun hn (fun _ => 1)) i
    simpa [nodal_apply,hf] using hz
  have hp : A.bypass = B.bypass := by
    have hx := h.1
    change voltage A 0 = voltage B 0 at hb
    unfold response at hx
    rw [hf,hb] at hx
    exact add_right_cancel hx
  exact Net.ext hf hl (recover_edge A B hn) hp

end
end Shunt
