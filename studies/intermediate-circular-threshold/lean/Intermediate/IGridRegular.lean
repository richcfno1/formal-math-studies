import Intermediate.IGridOrdinaryBound

namespace IGrid

theorem regular_bound {m A h B k D : Nat} {α : Type}
    {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
    (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    (gs : Guards m A mask) (ha : 240 ≤ A) (hb : B=A*h)
    (i p s : Nat) (hp : 0<p) (sm : p<64*A*B)
    (lo : k*B ≤ i) (hi : i+p+s ≤ (k+D+1)*B)
    (e : ∀ j, j<s → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    s ≤ p/A ∧ (p<B → s≤10) ∧ (p<4*B → s≤24) ∧ (p<5*B → s≤A/2+14) ∧ s<A := by
  have := sh.left
  have := sh.low
  have hA : 0 < A := by omega
  have hB : 0 < B := hb.symm ▸ Nat.mul_pos hA (by omega)
  by_cases little : s≤10
  · have hs : s ≤ p/A := by
      by_cases lt : p < 10*A
      · by_cases bad : p/A < s
        · exact False.elim (regular_small G sh hb i p hp lt lo (by omega)
            (fun j hj => e j (by omega)))
        omega
      have ge := (Nat.le_div_iff_mul_le hA).mpr (Nat.le_of_not_lt lt)
      omega
    exact ⟨hs,by omega⟩
  obtain ⟨d,pe⟩ := regular_align G sh hb i p hp lo (by omega) (fun j hj => e _ (by omega))
  have dp : 0 < d := by
    by_cases dz : d=0
    · rw [dz,Nat.mul_zero] at pe; omega
    omega
  have dh : d < 64*A := by
    rw [pe,Nat.mul_comm B d] at sm
    exact (Nat.mul_lt_mul_right hB).mp sm
  have ge := Nat.le_mul_of_pos_right B dp
  have maxlen : s < A := by
    apply Nat.lt_of_not_le
    intro le
    obtain ⟨u,hu,move⟩ := gs.guard d dp dh
    obtain ⟨a,as',col⟩ := within_row i (6*u+3) (A:=A) (by omega)
    exact regular_fail G sh hb i p s lo hi e u d hu pe
      (fun z low high => G.move sh low high hu (move z)) ⟨a,by omega,col⟩
  have first : p < 4*B → s ≤ 24 := by
    intro lt
    have dl : d < 4 := (Nat.mul_lt_mul_right hB).mp (by rw [Nat.mul_comm d B,←pe]; exact lt)
    apply Nat.le_of_not_lt
    intro hit
    obtain ⟨a,u,au,hu,even,col⟩ := even_hit sh ha i
    exact regular_fail G sh hb i p s lo hi e u d hu pe
      (fun _ low high => G.move_even sh low high hu even (by omega)) ⟨a,by omega,col⟩
  have second : p < 5*B → s ≤ A/2+14 := by
    intro lt
    by_cases before : p < 4*B
    · have := first before; omega
    have dl : d < 5 := (Nat.mul_lt_mul_right hB).mp (by rw [Nat.mul_comm d B,←pe];exact lt)
    have dg : 4 ≤ d := (Nat.mul_le_mul_right_iff hB).mp (by rw [Nat.mul_comm d B,←pe];omega)
    have dist : p=B*4 := by rw [pe,show d=4 by omega]
    apply Nat.le_of_not_lt
    intro hit
    obtain ⟨a,u,au,hu,which,col⟩ := four_hit sh ha i
    exact regular_fail G sh hb i p s lo hi e u 4 hu dist
      (fun _ low high => G.move_four sh gs low high hu which) ⟨a,by omega,col⟩
  refine ⟨?_,by omega,first,second,maxlen⟩
  by_cases short : p < 4*B
  · have := first short
    have h : h ≤ p/A := (Nat.le_div_iff_mul_le hA).mpr (by rw [Nat.mul_comm h,←hb];omega)
    omega
  · have h : 4*h ≤ p/A := (Nat.le_div_iff_mul_le hA).mpr (by
      rw [Nat.mul_assoc,Nat.mul_comm h,←hb];omega)
    omega

end IGrid
