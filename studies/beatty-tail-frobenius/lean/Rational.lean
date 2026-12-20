import Windows

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


variable {m s : ℕ}
def rationalOrder (m s : ℕ) := ⌈((m:ℝ)-1)/((s:ℝ)-1)⌉₊

theorem rational_residue (hs : 0<s) (h : defect ((m:ℝ)/s) x r) :
    ∃ k : ℤ, r*s=k := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i*m-x*s,?_⟩
  have hs' : (s:ℝ)≠0 := by positivity
  push_cast
  field_simp


theorem rational_le (hs : 0<s) (h : defect ((m:ℝ)/s) x r)
    {k : ℕ} (hk : r<(k:ℝ)/s) : r≤((k:ℝ)-1)/s := by
  obtain ⟨z,hz⟩ := rational_residue hs h
  have hs' : (0:ℝ)<s := by positivity
  have he := (lt_div_iff₀ hs').mp hk
  rw [hz] at he
  have : z<(k:ℤ) := by exact_mod_cast he
  apply (le_div_iff₀ hs').mpr
  rw [hz]
  exact_mod_cast (show z≤(k:ℤ)-1 by omega)

theorem rational_find (hm : 0<m) (hs : 0<s) (h : Nat.Coprime m s) (k b : ℤ) :
    ∃ z : ℤ, b≤z ∧ z≤b+m ∧ defect ((m:ℝ)/s) z ((k:ℝ)/s) := by
  let A := m.gcdA s
  let B := m.gcdB s
  have e : (1:ℤ)=(m:ℤ)*A+(s:ℤ)*B := by
    simpa [h.gcd_eq_one] using Nat.gcd_eq_gcd_ab m s
  let c := b+B*k
  let j := ⌈(c:ℝ)/m⌉
  have hm' : (0:ℝ)<m := by positivity
  have h1 : (c:ℝ)≤j*m := (div_le_iff₀ hm').mp (Int.le_ceil _)
  have h2 : ((j:ℝ)-1)*m<c := (lt_div_iff₀ hm').mp
    (by unfold j;linarith [Int.ceil_lt_add_one ((c:ℝ)/m)])
  have h3 : c≤j*m := by exact_mod_cast h1
  have h4 : (j-1)*m<c := by exact_mod_cast h2
  refine ⟨j*m-B*k,by unfold c at h3;linarith,by unfold c at h4;linarith,
    ⟨A*k+j*s,?_⟩⟩
  have er : (1:ℝ)=(m:ℝ)*A+(s:ℝ)*B := by exact_mod_cast e
  have hs' : (s:ℝ)≠0 := by positivity
  push_cast
  field_simp
  linear_combination (k:ℝ)*er

theorem rational_windows (hs : 1<s) (hm : s<m) (h : Nat.Coprime m s) :
    Upper ((m:ℝ)/s) (rationalOrder m s) ∧ Lower ((m:ℝ)/s) (rationalOrder m s) := by
  have hs' : (1:ℝ)<s := by exact_mod_cast hs
  have hm' : (s:ℝ)<m := by exact_mod_cast hm
  have hp : (0:ℝ)<s := by linarith
  have hq : 0<((s:ℝ)-1)/s := div_pos (by linarith) hp
  have hq' : ((s:ℝ)-1)/s<1 := (div_lt_one hp).mpr (by linarith)
  have h1 := Nat.le_ceil (((m:ℝ)-1)/((s:ℝ)-1))
  have h2 := Nat.ceil_lt_add_one (show 0≤((m:ℝ)-1)/((s:ℝ)-1)
    from div_nonneg (by linarith) (by linarith))
  have ht := sub_pos.mpr hs'
  constructor
  · refine ⟨_,m,hq,hq',by omega,?_,fun x => ?_⟩
    · intro b
      obtain ⟨z,hz,hb,h'⟩ := rational_find (by omega) (by omega) h ((s:ℤ)-1) b
      push_cast at h'
      exact ⟨z,_,hz,hb,h',le_rfl,hq'⟩
    obtain ⟨r,hr,h3,h4⟩ := residue (show 0<(m:ℝ)/s from div_pos (by linarith) hp) x
    refine ⟨r,hr,h3,le_trans (rational_le (by omega) hr h4) ?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ ht).mp h1) hp.le
  refine ⟨_,m,hq,by omega,?_,fun b => ?_⟩
  · intro x r hr hh
    exact rational_le (by omega) hr (by rwa [div_self hp.ne'])
  obtain ⟨z,hz,hb,h'⟩ := rational_find (by omega) (by omega) h ((m:ℤ)-1) b
  push_cast at h'
  refine ⟨z,_,hz,hb,h',?_,(div_lt_div_iff_of_pos_right hp).mpr (by linarith)⟩
  rw [← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hp).mpr ((lt_div_iff₀ ht).mp (by
    unfold rationalOrder;linarith))

end Beatty
