import RHOrder

/-!
# Realizable steps in convex order

At either endpoint of a positive interval, deleting one copy preserves
the support condition for the remaining roots.
-/

namespace Rook
noncomputable section
variable {M L W : Multiset ℤ} {x y : ℤ}

def Loose (M : Multiset ℤ) (x : ℤ) : Prop :=
  2 ≤ M.count x ∨ ∀ t ∈ M, (x ≤ 0 → x ≤ t) ∧ (1 ≤ x → t ≤ x)

def Final (M : Multiset ℤ) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, Loose M x → Loose M y → y ≤ x+1

def Shift (M T : Multiset ℤ) : Prop :=
  ∃ x y : ℤ, ∃ W : Multiset ℤ, x+1 < y ∧ Valid W ∧
    M = x ::ₘ y ::ₘ W ∧ T = (x+1) ::ₘ (y-1) ::ₘ W

theorem endpoint_loose (h : Wider M L) (hl : Valid L) (he : put M x = put L x)
    (hx : L.count x < M.count x) : Loose M x := by
  by_cases hr : 2 ≤ M.count x
  · exact Or.inl hr
  have hn := Multiset.count_eq_zero.mp (show L.count x = 0 by omega)
  refine Or.inr fun t ht => ⟨fun hx' => ?_,fun hx' => ?_⟩
  · have hz : put L x = 0 := (put_zero _ _).mpr fun s hs =>
      le_of_not_gt (fun hlt => hn (hl _ hs x (by omega)))
    exact (put_zero _ _).mp (he.trans hz) _ ht
  · have hz : call L x = 0 := (call_zero _ _).mpr fun s hs =>
      le_of_not_gt (fun hlt => hn (hl _ hs x (by omega)))
    exact (call_zero _ _).mp ((call_equal h he).trans hz) _ ht

theorem keep_remaining (h : Valid M) (hxy : x+1 < y) (hx : Loose M x)
    (hy : Loose M y) (he : M = x ::ₘ y ::ₘ W) : Valid W := by
  intro s hs t ht
  have hs' : s ∈ M := by rw [he]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)
  have hg := h s hs' t ht
  by_contra hn
  have hn' := Multiset.count_eq_zero.mpr hn
  have hgb : t = x ∨ t = y := by simpa [he,hn] using hg
  rcases hgb with rfl | rfl
  · rcases hx with hx | hx
    · rw [he, Multiset.count_cons_self, Multiset.count_cons] at hx
      split at hx <;> omega
    have := hx _ hs'
    have : s ≠ t := by rintro rfl; exact hn hs
    omega
  · rcases hy with hy | hy
    · rw [he, Multiset.count_cons, Multiset.count_cons_self] at hy
      split at hy <;> omega
    have := hy _ hs'
    have : s ≠ t := by rintro rfl; exact hn hs
    omega

theorem take_pair (h : Valid M) (hxy : x+1 < y) (hx : x ∈ M) (hy : y ∈ M)
    (hl : Loose M x) (hr : Loose M y) :
    ∃ W, M = x ::ₘ y ::ₘ W ∧ Valid W := by
  obtain ⟨V,he⟩ := Multiset.exists_cons_of_mem hx
  have hy' : y ∈ V := by simpa [he,show y ≠ x by omega] using hy
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hy'
  exact ⟨W,he,keep_remaining h hxy hl hr he⟩

theorem inside (h : Valid (x ::ₘ y ::ₘ W)) (hxy : x+1 < y) :
    x+1 ∈ W ∧ y-1 ∈ W := by
  have hmem (z : ℤ) (hx : x < z) (hy : z < y) : z ∈ W := by
    have hz := between h (x := x) (y := y) (by simp) (by simp) hx.le hy.le
    exact (Multiset.mem_cons.mp ((Multiset.mem_cons.mp hz).resolve_left hx.ne')).resolve_left hy.ne
  exact ⟨hmem _ (by omega) hxy, hmem _ (by omega) (by omega)⟩

theorem step_valid (hm : Valid M) (hs : Shift M L) : Valid L := by
  obtain ⟨x,y,W,hxy,hw,rfl,rfl⟩ := hs
  have hi := inside hm hxy
  exact valid_insert (valid_insert hw hi.2) (Multiset.mem_cons_of_mem hi.1)

theorem step_potential (hxy : x+1 < y) (t : ℤ) :
    put (x ::ₘ y ::ₘ W) t = put ((x+1) ::ₘ (y-1) ::ₘ W) t +
      if x < t ∧ t < y then 1 else 0 := by
  simp only [put,Multiset.map_cons,Multiset.sum_cons]
  split <;> omega

theorem step_order (hs : Shift M L) : Wider M L := by
  obtain ⟨x,y,W,hxy,_,rfl,rfl⟩ := hs
  refine ⟨by simp,by simp only [Multiset.sum_cons]; omega,fun t => ?_⟩
  rw [step_potential hxy]
  split <;> omega

theorem step_energy (hs : Shift M L) : (energy L).toNat < (energy M).toNat := by
  obtain ⟨x,y,W,hxy,_,rfl,rfl⟩ := hs
  have he : energy (x ::ₘ y ::ₘ W) =
      energy ((x+1) ::ₘ (y-1) ::ₘ W) + 2*(y-x-1) := by
    simp only [energy,Multiset.map_cons,Multiset.sum_cons]
    ring
  have := energy_nonneg ((x+1) ::ₘ (y-1) ::ₘ W)
  omega

theorem directed_step (hm : Valid M) (hl : Valid L) (h : Wider M L) (hne : M ≠ L) :
    ∃ T, Shift M T ∧ Wider T L := by
  obtain ⟨x,y,hxy,he,hf,hx,hy,hs⟩ := block h hne
  obtain ⟨W,hw,hv⟩ := take_pair hm hxy
    (Multiset.count_pos.mp (by omega)) (Multiset.count_pos.mp (by omega))
    (endpoint_loose h hl he hx) (endpoint_loose h hl hf hy)
  let T := (x+1) ::ₘ (y-1) ::ₘ W
  have hstep : Shift M T := ⟨x,y,W,hxy,hv,hw,rfl⟩
  have hd := step_order hstep
  refine ⟨T,hstep,hd.1.symm.trans h.1,hd.2.1.symm.trans h.2.1,fun t => ?_⟩
  have he' : put M t = put T t + if x < t ∧ t < y then 1 else 0 := by
    rw [hw]
    exact step_potential hxy t
  split at he'
  · next hp => have := hs t hp.1 hp.2; omega
  have := h.2.2 t
  omega

end
end Rook
