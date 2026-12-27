import Circular

/-! A tight equation for every edge, then a one-step translation of each partial sum. -/
namespace Marriage

open Finset

variable {n : ℕ} [NeZero n] {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Equiv.Perm (Fin n)} {X : Fin n → Fin n → K} {u : K}

omit [IsStrictOrderedRing K] in
theorem colors_fair (p : Equiv.Perm (Fin n)) {f : Fin n → K} (hf : ∀ s, 0 ≤ f s)
    (ht : ∑ s, f s = u) : Fair (forward p) (reverse p) (colors p f) u := by
  have h : ∀ j, ∑ i, colors p f i j = u := by
    intro j
    rw [down_sum p j]
    simpa [colors] using ht
  refine ⟨fun _ _ => hf _, fun i => ?_, h, fun i j => ?_⟩
  · rw [across_sum p i]
    simpa [colors] using ht
  rw [readings h]
  simp [band,rline,cline,colors]

omit [IsStrictOrderedRing K] [LinearOrder K] [NeZero n] in
theorem band_next (f : Fin n → K) (s : Fin n) :
    band f (s.val + 1) = band f s.val + f s := by
  have hs : f s = ∑ t : Fin n, if t = s then f t else 0 := by simp
  rw [band,band,hs,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy t.val s.val with e|e|e
  · simp [e,Nat.lt_succ_of_lt e, show t ≠ s from fun h => e.ne (congrArg Fin.val h)]
  · simp [Fin.ext e]
  · simp [e.not_gt, Nat.not_lt.mpr e, show t ≠ s from fun h => e.ne (congrArg Fin.val h.symm)]

omit [IsStrictOrderedRing K] [LinearOrder K] [NeZero n] in
theorem band_add (f g : Fin n → K) (k : ℕ) :
    band (fun s => f s + g s) k = band f k + band g k := by
  rw [band,band,band,← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split <;> simp

theorem all_bands (h : Fair (forward p) (reverse p) X u) (i : Fin n) (s : Fin n) :
    band (rline p X i) s.val = band (cline p X (p i+s)) s.val ∧
    band (rline p X i) (s.val+1) = band (cline p X (p i+s)) (s.val+1) := by
  have one := colors_fair p (f := fun _ => (1 : K)) (fun _ => zero_le_one) rfl
  have pos := combine h one
  have e := tight (circular_strict p).1 (circular_strict p).2 pos
    (i := i) (j := p i+s) (add_pos_of_nonneg_of_pos (h.1 _ _) zero_lt_one)
  have z := sub_eq_zero.mpr e
  change slack (forward p) (reverse p) (fun i j => X i j + colors p (fun _ => 1) i j)
    (u + ∑ _ : Fin n, (1 : K)) i (p i+s) = 0 at z
  rw [readings pos.2.2.1, sub_eq_zero] at z
  rw [add_sub_cancel_left] at z
  change band (fun t => rline p X i t + 1) s.val = band (fun t => cline p X (p i+s) t + 1) s.val at z
  rw [band_add,band_add] at z
  have first : band (rline p X i) s.val = band (cline p X (p i+s)) s.val :=
    add_right_cancel z
  refine ⟨first, ?_⟩
  rw [band_next,band_next,first]
  simp [rline,cline]

theorem next_band (h : Fair (forward p) (reverse p) X u) (i : Fin n) (s : Fin n) :
    band (rline p X i) (s.val+1) =
      band (rline p X (p.symm (p i + 1))) (s.val+1) := by
  by_cases top : s.val+1 = n
  · have last : ∀ r, band (rline p X r) n = u := by
      intro r
      simp [band,rline,← across_sum p r (fun j => X r j),h.2.1]
    rw [top,last,last]
  let t : Fin n := ⟨s.val+1, by omega⟩
  have e : s+1 = t := by
    apply Fin.ext
    exact Fin.val_add_one_of_lt' (by omega)
  have a := (all_bands h i t).1
  have b := (all_bands h (p.symm (p i + 1)) s).2
  have eq : p (p.symm (p i + 1)) + s = p i + t := by
    rw [p.apply_symm_apply,add_assoc, add_comm (1:Fin n),e]
  rw [eq] at b
  exact a.trans b.symm

end Marriage
