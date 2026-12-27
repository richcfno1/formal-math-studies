import Interior

/-! Which additional inequalities are guaranteed to preserve a greatest
curve under arbitrary strike caps? The converse already holds at half
marginals. Endpoints are fixed, so normalize their coefficients to zero. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}
variable {a U : VectorR} {b δ : ℝ}

def Bound (A : Finset ℕ) (p a U : VectorR) (b : ℝ) (C : VectorR) :=
  Realizes A p C ∧ (∀ j < A.card+2, C j ≤ U j) ∧ value (A.card+2) a C ≤ b

def Safe (A : Finset ℕ) (a : VectorR) :=
  ∀ p U b, (∃ C, Bound A p a U b C) →
    ∃ D, Bound A p a U b D ∧ ∀ C, Bound A p a U b C → C ≤ D

def capRows (n : ℕ) (a U : VectorR) (b : ℝ) : Finset Line :=
  insert ⟨a,b,0⟩ ((range n).image fun j => cap j (U j))

theorem bounded_iff : Bound A p a U b C ↔ Feasible A p (capRows (A.card+2) a U b) 0 C := by
  unfold Bound Feasible Fits capRows
  simp only [forall_mem_insert,forall_mem_image,mem_range]
  apply and_congr_right
  intro _
  rw [and_comm]
  exact and_congr (by simp [slack]) (forall_congr' fun _ => forall_congr' fun hj =>
    (cap_iff hj).symm)

theorem safe_of_single (h : Single (A.card+2) a) : Safe A a := by
  rintro p U b ⟨C,hc⟩
  have g : Directed (A.card+2) (capRows (A.card+2) a U b) := by
    unfold Directed capRows
    rw [forall_mem_insert]
    exact ⟨h,fun _ hr => by obtain ⟨j,_,rfl⟩ := mem_image.mp hr; exact cap_single _ _ _⟩
  have ht := universal g (bounded_iff.mp hc).pass
  exact ⟨_,bounded_iff.mpr ht.1,fun _ hd => ht.2 _ (bounded_iff.mp hd)⟩

def base (n : ℕ) (δ : ℝ) := room n δ (fun _ => 0)

def twin (n : ℕ) (δ : ℝ) (i j : ℕ) :=
  fun k => bump n δ i k + δ*basis j k

theorem value_step (a C : VectorR) (δ : ℝ) (hi : i < n) :
    value n a (fun k => C k + δ*basis i k) = value n a C + δ*a i := by
  simp only [value,mul_add,sum_add_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp [basis,mul_comm]
  · intro k _ hk
    simp [basis,hk]
  · simp [hi]

theorem bump_step (a : VectorR) (δ : ℝ) (hi : i < n+2) :
    value (n+2) a (bump n δ i) = value (n+2) a (base n δ) + δ*a i :=
  value_step _ _ _ hi

theorem twin_max (hδ : 0 ≤ δ) (hij : i ≠ j) (k : ℕ) :
    twin n δ i j k = max (bump n δ i k) (bump n δ j k) := by
  simp only [twin,bump,basis]
  split_ifs with hi hj
  · exact False.elim (hij (hi.symm.trans hj))
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_self]; ring

theorem unsafe_pair (hi : 0 < i) (hi' : i < A.card) (hj : 0 < j) (hj' : j < A.card)
    (hij : i ≠ j) (ha : 0 < a i) (hb : 0 < a j) :
    ∃ U b C D, Bound A half a U b C ∧ Bound A half a U b D ∧
    ¬ ∃ E, Bound A half a U b E ∧ C ≤ E ∧ D ≤ E := by
  obtain ⟨δ,hδ,hs⟩ := slack_size A.card
  let C := bump A.card δ i
  let D := bump A.card δ j
  let U := twin A.card δ i j
  let N := A.card+2
  let b := max (value N a C) (value N a D)
  have he (k : ℕ) : U k = max (C k) (D k) := twin_max hδ.le hij k
  refine ⟨U,b,C,D,⟨realize (bump_valid hδ.le hs hi hi'),
    fun k _ => by rw [he]; exact le_max_left _ _,le_max_left _ _⟩,
    ⟨realize (bump_valid hδ.le hs hj hj'),
    fun k _ => by rw [he]; exact le_max_right _ _,le_max_right _ _⟩,?_⟩
  rintro ⟨E,⟨_,hu,hb'⟩,hl,hr⟩
  have hx : value N a E = value N a U := value_eq (fun k hk =>
    le_antisymm (hu k hk) (by rw [he]; exact max_le (hl k) (hr k))) _
  have hg : b < value N a U := by
    have hi₂ : i < A.card+2 := by omega
    have hj₂ : j < A.card+2 := by omega
    unfold b C D U N twin
    rw [value_step _ _ _ hj₂,bump_step _ _ hi₂,bump_step _ _ hj₂,max_lt_iff]
    constructor <;> linarith [mul_pos hδ ha,mul_pos hδ hb]
  exact (not_lt.mpr hb') (hx ▸ hg)

theorem safe_iff (h₀ : a 0 = 0) (h₁ : a A.card = 0) (h₂ : a (A.card+1) = 0) :
    Safe A a ↔ Single (A.card+2) a := by
  refine ⟨?_,safe_of_single⟩
  have he (k : ℕ) (hk : k < A.card+2) (ha : 0 < a k) : 0 < k ∧ k < A.card := by
    have hh : k ≠ 0 := by rintro rfl; linarith
    have hh' : k ≠ A.card := by rintro rfl; linarith
    have hh'' : k ≠ A.card+1 := by rintro rfl; linarith
    omega
  intro h i hi j hj ha hb
  by_contra hij
  obtain ⟨hi₀,hi₁⟩ := he i hi ha
  obtain ⟨hj₀,hj₁⟩ := he j hj hb
  obtain ⟨U,b,C,D,hc,hd,hn⟩ := unsafe_pair hi₀ hi₁ hj₀ hj₁ hij ha hb
  obtain ⟨E,he',hm⟩ := h half U b ⟨C,hc⟩
  exact hn ⟨E,he',hm C hc,hm D hd⟩

end Risk
