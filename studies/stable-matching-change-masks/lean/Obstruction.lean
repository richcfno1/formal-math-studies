import Mask

/-! A positive half-integral point with no common stable matching on its support. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

variable {p q r : Equiv.Perm V} {a b i : V}

theorem lock_row (ha : p a = q a) (hi : p i ≠ q i) (hab : a ≠ b) (hib : i ≠ b)
    {d : V} (h : Stable (worker p q a b d) (firm p q a b i) r)
    (e : r a = p a) (g : r i = q i) : False := by
  have ia : i ≠ a := fun eq => hi (eq ▸ ha)
  have e₁ : q i ≠ p a := by rw [ha]; exact q.injective.ne ia
  have e₃ : p i ≠ p a := p.injective.ne ia
  have m := h i (p a)
  rw [g, ← e, r.symm_apply_apply, e] at m
  have b₁ : (twist q a b).symm (p a) = b := by simp [twist, ha]
  simp only [worker,firm,left, ia, ↓reduceIte, twist_out _ ia hib, b₁,
    p.symm_apply_apply] at m
  exact m.elim (bridge_wins (Ne.symm hi) (Ne.symm e₃) (Ne.symm e₁)).not_ge
    (bridge_wins hab hib ia).not_ge

theorem lock_col (ha : p a = q a) (hi : p i ≠ q i) (hab : a ≠ b) (hib : i ≠ b)
    {d : V} (h : Stable (worker p q a b (p i)) (firm p q a b d) r)
    (g : r a = q b) (e : r i = p i) (hb : p b = q b) : False := by
  have ia : i ≠ a := fun eq => hi (eq ▸ ha)
  have e₂ : p i ≠ q b := by rw [← hb]; exact p.injective.ne hib
  have e₃ : p i ≠ p a := p.injective.ne ia
  have e₄ : p a ≠ q b := by rw [← hb]; exact p.injective.ne hab
  have m := h a (p i)
  rw [g, ← e, r.symm_apply_apply, e] at m
  have k₁ : i ≠ (twist q a b).symm (p i) := by
    rw [Ne, Equiv.eq_symm_apply, twist_out _ ia hib]
    exact Ne.symm hi
  have k₂ : a ≠ (twist q a b).symm (p i) := by
    rw [Ne, Equiv.eq_symm_apply]
    simpa [twist] using Ne.symm e₂
  have t : twist q a b a = q b := by simp [twist]
  simp only [worker,firm,left,e₃, ↓reduceIte, t, p.symm_apply_apply] at m
  exact m.elim (bridge_wins (Ne.symm e₄) e₃ e₂).not_ge (bridge_wins k₁ k₂ (Ne.symm ia)).not_ge

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem in_support {w : K} {j : V} (e : pair p q w i j ≠ 0) :
    j = p i ∨ j = q i := by
  by_contra! z
  simp [pair,atom, Ne.symm z.1, Ne.symm z.2] at e

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem obstruction (ha : p a = q a) (hb : p b = q b) (hi : p i ≠ q i) (hab : a ≠ b)
    {w : K} (s : ∀ v, pair p (twist q a b) w v (r v) ≠ 0)
    (h : Stable (worker p q a b (p i)) (firm p q a b i) r)
    (k : Stable (worker q p a b (p i)) (firm q p a b i) r) : False := by
  have ia : i ≠ a := fun eq => hi (eq ▸ ha)
  have ib : i ≠ b := fun eq => hi (eq ▸ hb)
  have l := in_support (s i)
  rw [twist_out _ ia ib] at l
  have t := in_support (s a)
  have e : twist q a b a = q b := by simp [twist]
  rw [e] at t
  rcases t with g|g
  · rcases l with f|f
    · exact lock_row ha.symm (Ne.symm hi) hab ib k (g.trans ha) f
    exact lock_row ha hi hab ib h g f
  let v := r.symm (p i)
  have rv : r v = p i := r.apply_symm_apply _
  have va : v ≠ a := by
    intro eq
    have eq' := (congrArg r eq).trans (g.trans hb.symm)
    exact ib (p.injective (rv.symm.trans eq'))
  have vb : v ≠ b := by
    intro eq
    have z := in_support (s b)
    have f : twist q a b b = q a := by simp [twist]
    rw [f, ← ha, ← eq, rv] at z
    exact z.elim (fun e => ib ((p.injective e).trans eq)) (fun e => ia (p.injective e))
  have z := in_support (s v)
  rw [twist_out _ va vb, rv] at z
  rcases z with z|z
  · have eq := p.injective z
    exact lock_col ha hi hab ib h g (by rw [eq]; exact rv.trans z) hb
  have ne : q v ≠ p v := by
    intro e
    have eq := p.injective (z.trans e)
    exact hi (z.trans (congrArg q eq.symm))
  have k' : Stable (worker q p a b (q v)) (firm q p a b i) r := by rw [← z]; exact k
  exact lock_col ha.symm ne hab vb k' (g.trans hb.symm) (rv.trans z) hb.symm

end Marriage
