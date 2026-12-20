import Current

open Finset
namespace Zigzag
noncomputable section

theorem coordinates {n i : ℕ} (h : W n i ≠ 0) :
    2*(a i:ℝ) = i + r n ∧ 2*(b i:ℝ) = i - r n ∧
    2*(X n i:ℝ) = n - (i:ℝ) + 2*r n ∧ 2*(Y n i:ℝ) = n - (i:ℝ) - 2*r n := by
  have he := (support h).2.2
  have ha : 2*(a i:ℤ) = i + ↑(n%2) := by unfold a; omega
  have hb : 2*(b i:ℤ) = i - ↑(n%2) := by unfold b; omega
  have hx : 2*X n i = n - (i:ℤ) + 2*↑(n%2) := by unfold X; omega
  have hy : 2*Y n i = n - (i:ℤ) - 2*↑(n%2) := by unfold Y; omega
  unfold r
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast ha
  · have H := congrArg (fun x : ℤ => (x:ℝ)) hb
    push_cast at H
    exact H
  · have H := congrArg (fun x : ℤ => (x:ℝ)) hx
    push_cast at H
    exact H
  · have H := congrArg (fun x : ℤ => (x:ℝ)) hy
    push_cast at H
    exact H

theorem scaled {n : ℕ} (hn : 5 ≤ n) (i : ℕ) :
    s n i * n = 2*i-(n:ℝ) ∧ t n * n = 1 ∧ r n * t n * n = r n := by
  have H : (n:ℝ) ≠ 0 := by positivity
  simp [s,t,H]

theorem up_scale {n i : ℕ} (hn : 5 ≤ n) (h : W n i ≠ 0) :
    up (s n i) (t n) (r n) * (n:ℝ)^4 = 16 * upN n i := by
  obtain ⟨ha,hb,hx,hy⟩ := coordinates h
  obtain ⟨hs,ht,hr⟩ := scaled hn i
  have ha' : (1+s n i+4*t n+2*r n*t n)*n = 4*((a i:ℝ)+1) := by linarith
  have hx' : (1-s n i+4*r n*t n)*n = 4*(X n i:ℝ) := by linarith
  have hb' : (1+s n i+4*t n-2*r n*t n)*n = 4*((b i:ℝ)+1) := by linarith
  have hy' : (1-s n i-4*r n*t n)*n = 4*(Y n i:ℝ) := by linarith
  unfold up upN
  calc
    _ = ((1+s n i+4*t n+2*r n*t n)*n) * ((1-s n i+4*r n*t n)*n) *
          ((1+s n i+4*t n-2*r n*t n)*n) * ((1-s n i-4*r n*t n)*n) / 16 := by ring
    _ = _ := by rw [ha',hb',hx',hy']; ring

theorem dn_scale {n i : ℕ} (hn : 5 ≤ n) (h : W n i ≠ 0) :
    dn (s n i) (t n) (r n) * (n:ℝ)^4 = 16 * dnN n i := by
  obtain ⟨ha,hb,hx,hy⟩ := coordinates h
  obtain ⟨hs,ht,hr⟩ := scaled hn i
  have ha' : (s n i-r n*t n)*n = 2*((a i:ℝ)-X n i) := by linarith
  have hx' : (s n i-r n*t n-2*t n)*n = 2*((a i:ℝ)-X n i-1) := by linarith
  have hb' : (s n i+r n*t n)*n = 2*((b i:ℝ)-Y n i) := by linarith
  have hy' : (s n i+r n*t n-2*t n)*n = 2*((b i:ℝ)-Y n i-1) := by linarith
  unfold dn dnN
  calc
    _ = ((s n i-r n*t n)*n) * ((s n i-r n*t n-2*t n)*n) *
          ((s n i+r n*t n)*n) * ((s n i+r n*t n-2*t n)*n) := by ring
    _ = _ := by rw [ha',hb',hx',hy']; ring

theorem balance {n : ℕ} (hn : 5 ≤ n) (i : ℕ) :
    W n i * up (s n i) (t n) (r n) =
      W n (i+2) * dn (s n (i+2)) (t n) (r n) := by
  apply mul_right_cancel₀ (by positivity : (n:ℝ)^4 ≠ 0)
  calc
    _ = 16 * (W n i * upN n i) := by
      by_cases h : W n i = 0
      · simp [h]
      rw [mul_assoc,up_scale hn h]
      ring
    _ = _ := by
      rw [current hn]
      by_cases h : W n (i+2) = 0
      · simp [h]
      rw [mul_assoc (W n (i+2)) (dn _ _ _),dn_scale hn h]
      ring

end
end Zigzag
