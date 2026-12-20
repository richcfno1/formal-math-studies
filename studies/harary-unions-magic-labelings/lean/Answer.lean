import Counting

namespace Magic

variable {V : Vertex 1 → ℕ} {E : Edge 1 → ℕ} {c : ℕ}

theorem splitFour {a b d e m : ℕ} (p : m < a ∧ a ≤ m+4) (q : m < b ∧ b ≤ m+4)
    (r : m < d ∧ d ≤ m+4) (s : m < e ∧ e ≤ m+4)
    (l : a ≠ b) (f : a ≠ d) (g : a ≠ e) (h : b ≠ d) (i : b ≠ e) (j : d ≠ e) :
    a+b=d+e ∨ a+d=b+e ∨ a+e=b+d := by
  omega

theorem lone (h : Total V E c) (m : ℕ) (z : ∀ i, m < V (0,i) ∧ V (0,i) ≤ m+4) : False := by
  have v (i j : Fin 4) (n : i ≠ j) : V (0,i) ≠ V (0,j) := by
    intro t
    exact n (Prod.mk.inj (Sum.inl.inj (h.1 (a₁:=.inl (0,i)) (a₂:=.inl (0,j)) t))).2
  have w (i j : Fin 6) (n : i ≠ j) : E (0,i) ≠ E (0,j) := by
    intro t
    exact n (Prod.mk.inj (Sum.inr.inj (h.1 (a₁:=.inr (0,i)) (a₂:=.inr (0,j)) t))).2
  have a := splitFour (z 0) (z 1) (z 2) (z 3) (v _ _ (by decide)) (v _ _ (by decide))
    (v _ _ (by decide)) (v _ _ (by decide)) (v _ _ (by decide)) (v _ _ (by decide))
  have b := h.2.2 (0,0)
  have d := h.2.2 (0,1)
  have e := h.2.2 (0,2)
  have f := h.2.2 (0,3)
  norm_num [value,Fin.sum_univ_succ,star] at b d e f
  have := w 0 1 (by decide)
  have := w 2 3 (by decide)
  have := w 4 5 (by decide)
  omega

theorem impossible (k : ℕ) : ¬ ESuper 1 k ∧ ¬ VSuper 1 k := by
  constructor
  · rintro ⟨a,b,h,g⟩
    apply lone h 6
    intro i
    have s := (h.2.1 (a (0,i))).mp ⟨.inl (0,i),rfl⟩
    have n : ¬ (0 < a (0,i) ∧ a (0,i) ≤ 0+6*1) := by
      intro t
      obtain ⟨j,l⟩ := (g _).mpr t
      have m := h.1 (a₁:=.inr j) (a₂:=.inl (0,i)) l
      contradiction
    omega
  rintro ⟨a,b,h,g⟩
  exact lone h 0 fun i => (g _).mp ⟨_,rfl⟩

theorem classification (t : ℕ) (n : 0 < t) :
    ((∃ k, ESuper t k) ↔ 1 < t) ∧ ((∃ k, VSuper t k) ↔ 1 < t) := by
  by_cases p : 1 < t
  · exact ⟨⟨fun _ => p,fun _ => ⟨_,(both p).1⟩⟩,
      ⟨fun _ => p,fun _ => ⟨_,(both p).2⟩⟩⟩
  have t1 : t=1 := by omega
  subst t
  exact ⟨⟨fun ⟨k,e⟩ => ((impossible k).1 e).elim,fun u => (p u).elim⟩,
    ⟨fun ⟨k,e⟩ => ((impossible k).2 e).elim,fun u => (p u).elim⟩⟩

end Magic
