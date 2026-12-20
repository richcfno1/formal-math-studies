import Lower
import Construction

namespace Rainbow

def lastA : Col := ⟨![E,B,X,R,E],![R,E,E,E,B]⟩
def lastB : Col := ⟨![B,R,B,R,E],![E,E,B,E,R]⟩

variable {k : ℕ}

theorem light (hk : 4 ≤ k) (h : k%10=2 ∨ k%10=8) : Attains k (4*k) := by
  rcases h with a|a
  · rw [show 4*k=4*(k-1)+cost (tile 1) by rw [tile_cost]; omega]
    exact construction hk 0 1 _ (Or.inl rfl) (by omega) (by decide +kernel)
  rw [show 4*k=4*(k-1)+cost (tile 3) by rw [tile_cost]; omega]
  exact construction hk 4 (-1) _ (Or.inr rfl) (by simp only [mul_neg,mul_one]; omega)
    (by decide +kernel)

theorem heavy (hk : 4 ≤ k) (h : k%10=0 ∨ k%10=4 ∨ k%10=6) : Attains k (4*k+2) := by
  rcases h with a|a|a
  · rw [show 4*k+2=4*(k-1)+cost lastA by have : cost lastA=6 := rfl; omega]
    exact construction hk 2 (-1) _ (Or.inr rfl) (by simp only [mul_neg,mul_one]; omega)
      (by decide +kernel)
  · rw [show 4*k+2=4*(k-1)+cost lastA by have : cost lastA=6 := rfl; omega]
    exact construction hk 2 1 _ (Or.inl rfl) (by omega) (by decide +kernel)
  rw [show 4*k+2=4*(k-1)+cost lastB by have : cost lastB=6 := rfl; omega]
  exact construction hk 4 1 _ (Or.inl rfl) (by omega) (by decide +kernel)

theorem baseline {w : ℕ} (a : Attains k w) : 4*k ≤ w := by
  obtain ⟨g,h,rfl⟩ := columns.mp a
  have b := balance h
  have t : window k (fun i => high (g i)) 0 + 4*k =
       window k (fun i => low (g i)) 0 + window k (fun i => cost (g i)) 0 := by
    unfold window
    rw [show 4*k=∑ _ ∈ Finset.range k, (4:ℕ) by simp [mul_comm],
      ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [high,low]
    omega
  omega

theorem classification (hk : 4 ≤ k) (h : k%2=0) :
    Minimum k (if k%10=2 ∨ k%10=8 then 4*k else 4*k+2) := by
  split
  · rename_i w
    exact ⟨light hk w,fun _ a => baseline a⟩
  rename_i w
  exact ⟨heavy hk (by omega),fun _ a => lower hk h (by omega) (by omega) a⟩

theorem exactValue (hk : 4 ≤ k) (a : k%10=0 ∨ k%10=4) :
    Minimum k (4*k+2) ∧ proposed k=4*k+3 := by
  have t := classification hk (by omega)
  split at t
  · omega
  refine ⟨t,?_⟩
  unfold proposed
  split_ifs <;> omega

theorem infinite (n : ℕ) :
    (Minimum (10*n+4) (4*(10*n+4)+2) ∧ proposed (10*n+4)=4*(10*n+4)+3) ∧
    (Minimum (10*n+10) (4*(10*n+10)+2) ∧ proposed (10*n+10)=4*(10*n+10)+3) :=
  ⟨exactValue (by omega) (by omega),exactValue (by omega) (by omega)⟩

theorem counterexample : ¬ Sharpness := by
  intro C
  have h := (C 4 (by decide)).2 18 (heavy (by decide) (by decide))
  exact (by decide : ¬ proposed 4 ≤ 18) h

end Rainbow
