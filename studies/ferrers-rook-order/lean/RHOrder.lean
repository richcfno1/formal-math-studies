import RHRoots

/-!
# Discrete convex order on the roots
-/

namespace Rook
noncomputable section
variable {M L : Multiset ℤ} {x y t : ℤ}

def put (M : Multiset ℤ) (t : ℤ) := (M.map fun x => max (t-x) 0).sum
def call (M : Multiset ℤ) (t : ℤ) := (M.map fun x => max (x-t) 0).sum

def Wider (M L : Multiset ℤ) :=
  M.card = L.card ∧ M.sum = L.sum ∧ ∀ t, put L t ≤ put M t

def energy (M : Multiset ℤ) := (M.map fun x => x^2).sum

theorem energy_nonneg (M : Multiset ℤ) : 0 ≤ energy M := by
  apply Multiset.sum_nonneg
  intro _ h
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp h
  exact sq_nonneg z

theorem put_call (M : Multiset ℤ) (t : ℤ) :
    put M t - call M t = M.card * t - M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp [put,call]
  | cons x M ih =>
    unfold put call at *
    simp only [Multiset.sum_cons,Multiset.map_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul]
    omega

theorem call_equal (h : Wider M L) (he : put M t = put L t) : call M t = call L t := by
  have hm := put_call M t
  rw [h.1,h.2.1] at hm
  have := put_call L t
  omega

theorem put_zero (M : Multiset ℤ) (t : ℤ) : put M t = 0 ↔ ∀ x ∈ M, t ≤ x := by
  have hnn (W : Multiset ℤ) : 0 ≤ put W t := by
    apply Multiset.sum_nonneg
    intro _ hx
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_right _ _
  induction M using Multiset.induction_on with
  | empty => simp [put]
  | cons x M ih =>
    rw [Multiset.forall_mem_cons]
    refine Iff.trans ?_ (and_congr_right fun _ => ih)
    have := hnn M
    rw [show put (x ::ₘ M) t = max (t-x) 0 + put M t by simp [put]]
    omega

theorem call_zero (M : Multiset ℤ) (t : ℤ) : call M t = 0 ↔ ∀ x ∈ M, x ≤ t := by
  have hnn (W : Multiset ℤ) : 0 ≤ call W t := by
    apply Multiset.sum_nonneg
    intro _ hx
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_right _ _
  induction M using Multiset.induction_on with
  | empty => simp [call]
  | cons x M ih =>
    rw [Multiset.forall_mem_cons]
    refine Iff.trans ?_ (and_congr_right fun _ => ih)
    have := hnn M
    rw [show call (x ::ₘ M) t = max (x-t) 0 + call M t by simp [call]]
    omega

theorem curvature (M : Multiset ℤ) (t : ℤ) :
    put M (t+1) + put M (t-1) = 2 * put M t + M.count t := by
  induction M using Multiset.induction_on with
  | empty => simp [put]
  | cons x M ih =>
    unfold put at *
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.count_cons,Nat.cast_add]
    split <;> simp only [Nat.cast_one,Nat.cast_zero] <;> omega

theorem put_unique (he : ∀ t, put M t = put L t) : M = L := by
  apply Multiset.ext.mpr
  intro t
  have h := curvature M t
  simp only [he] at h
  have := curvature L t
  omega

theorem tails (h : Wider M L) :
    ∃ a b, (∀ t ≤ a, put M t = put L t) ∧ (∀ t ≥ b, put M t = put L t) := by
  have bound (T : Multiset ℤ) : ∃ a b, ∀ x ∈ T, a ≤ x ∧ x ≤ b := by
    induction T using Multiset.induction_on with
    | empty => exact ⟨0,0,by simp⟩
    | cons x M ih =>
      obtain ⟨a,b,h⟩ := ih
      refine ⟨min a x,max b x,?_⟩
      rw [Multiset.forall_mem_cons]
      exact ⟨by omega,fun y hy => by have := h y hy; omega⟩
  obtain ⟨a,b,hb⟩ := bound (M+L)
  refine ⟨a,b,fun t ht => ?_,fun t ht => ?_⟩
  · rw [(put_zero M t).mpr (fun x hx => ht.trans (hb _ (Multiset.mem_add.mpr (.inl hx))).1),
      (put_zero L t).mpr (fun x hx => ht.trans (hb _ (Multiset.mem_add.mpr (.inr hx))).1)]
  have hm := put_call M t
  have hl := put_call L t
  rw [h.1,h.2.1,(call_zero M t).mpr (fun x hx =>
    (hb _ (Multiset.mem_add.mpr (.inl hx))).2.trans ht)] at hm
  rw [(call_zero L t).mpr (fun x hx =>
    (hb _ (Multiset.mem_add.mpr (.inr hx))).2.trans ht)] at hl
  omega

theorem block (h : Wider M L) (he : M ≠ L) :
    ∃ x y : ℤ, x+1 < y ∧ put M x = put L x ∧ put M y = put L y ∧
      L.count x < M.count x ∧ L.count y < M.count y ∧
      ∀ t, x < t → t < y → put L t < put M t := by
  have ht : ∃ t, put L t < put M t := by
    by_contra! hn
    exact he (put_unique fun t => le_antisymm (hn t) (h.2.2 t))
  obtain ⟨z,hz⟩ := ht
  obtain ⟨a,b,ha,hb⟩ := tails h
  have hl : ∃ d : ℕ, put M (z-d) = put L (z-d) := ⟨(z-a).toNat, ha _ (by omega)⟩
  have hr : ∃ d : ℕ, put M (z+d) = put L (z+d) := ⟨(b-z).toNat, hb _ (by omega)⟩
  let x := z - (Nat.find hl : ℤ)
  let y := z + (Nat.find hr : ℤ)
  have hx : put M x = put L x := Nat.find_spec hl
  have hy : put M y = put L y := Nat.find_spec hr
  have hx' : x < z := by
    have : x ≠ z := by intro e; rw [e] at hx; omega
    unfold x at *
    omega
  have hy' : z < y := by
    have : y ≠ z := by intro e; rw [e] at hy; omega
    unfold y at *
    omega
  have hs (t : ℤ) (h1 : x < t) (h2 : t < y) : put L t < put M t := by
    apply lt_of_le_of_ne (h.2.2 t)
    intro e
    by_cases ht : t ≤ z
    · apply Nat.find_min hl (m := (z-t).toNat) (by unfold x at h1; omega)
      rwa [show z - ((z-t).toNat:ℤ) = t by omega, eq_comm]
    apply Nat.find_min hr (m := (t-z).toNat) (by unfold y at h2; omega)
    rwa [show z + ((t-z).toNat:ℤ) = t by omega, eq_comm]
  refine ⟨x,y,by omega,hx,hy,?_,?_,hs⟩
  · have := hs (x+1) (by omega) (by omega)
    have := h.2.2 (x-1)
    have := curvature M x
    have := curvature L x
    omega
  · have := hs (y-1) (by omega) (by omega)
    have := h.2.2 (y+1)
    have := curvature M y
    have := curvature L y
    omega

end
end Rook
