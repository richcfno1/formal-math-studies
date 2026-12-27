import Simplex

/-! One transposition of row labels forces unbounded denominators. -/
namespace Marriage

open Finset

variable {n : ℕ} [NeZero n] {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Equiv.Perm (Fin n)} {X : Fin n → Fin n → K} {u : K}

variable {q : Equiv.Perm (Fin n)}

def Shared (p q : Equiv.Perm (Fin n)) (X : Fin n → Fin n → K) (u : K) : Prop :=
  Fair (forward p) (reverse p) X u ∧ Fair (forward q) (reverse q) X u

theorem common_atom (p q : Equiv.Perm (Fin n)) (a : Fin n) :
    (∃ r, Stable (forward p) (reverse p) r ∧ Stable (forward q) (reverse q) r) ↔
      ∀ i, q i - p i = q a - p a := by
  constructor
  · rintro ⟨r,h,k⟩
    have hx := atom_fair (circular_strict p).1 (circular_strict p).2 h
      (show (0 : ℤ) ≤ 1 by decide)
    have hy := atom_fair (circular_strict q).1 (circular_strict q).2 k
      (show (0 : ℤ) ≤ 1 by decide)
    obtain ⟨f,_,_,e,period⟩ := (common_simplex p q a _ _).mp ⟨hx,hy⟩
    have one : f (r a - p a) = 1 := by
      have hh := congrFun (congrFun e a) (r a)
      simpa [atom,colors] using hh.symm
    intro i
    have z := congrFun (congrFun e a) (r a + drift p q a i)
    rw [colors, show r a + drift p q a i - p a = (r a - p a) + drift p q a i by abel,
      ← period, one] at z
    by_contra ne
    have d : drift p q a i ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
    simp [atom,d] at z
  intro e
  have eq : ∀ i j, j - q i = j - p i - (q a - p a) := by
    intro i j
    rw [← e i]
    abel
  refine ⟨p, fun i j => Or.inl (by simp [forward]), ?_⟩
  intro i j
  by_cases h : (j-q i).val < (p i-q i).val
  · right
    have t : j - q (p.symm j) = p i - q i := by rw [eq,eq,p.apply_symm_apply]; simp
    unfold reverse
    rw [t]
    omega
  exact Or.inl (le_of_not_gt h)

theorem force_uniform (p q : Equiv.Perm (Fin n)) {a i : Fin n} (d : drift p q a i = 1) :
    Shared p q X u ↔ ∃ w, 0 ≤ w ∧ (n : K) * w = u ∧ X = (fun _ _ => w) := by
  constructor
  · intro h
    obtain ⟨f,hf,ts,e,period⟩ := (common_simplex p q a X u).mp h
    have mono : ∀ s, f s = f 0 := periodic_one fun s => by simpa [d] using period i s
    refine ⟨f 0, hf 0, ?_, ?_⟩
    · rw [show f = (fun _ => f 0) from funext mono] at ts
      simpa using ts
    rw [e]
    funext r c
    exact mono _
  rintro ⟨w,hw,ht,rfl⟩
  have total : ∑ _ : Fin n, w = u := by simpa using ht
  exact ⟨colors_fair p (fun _ => hw) total, colors_fair q (fun _ => hw) total⟩

noncomputable def adjacent (n : ℕ) [NeZero n] := Equiv.swap (0 : Fin n) 1

theorem adjacent_step (hn : 3 ≤ n) :
    drift (Equiv.refl _) (adjacent n) ⟨2,by omega⟩ 1 = 1 := by
  let t : Fin n := ⟨2,by omega⟩
  have e : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have n₀ : t ≠ 0 := by simp [t]
  have n₁ : t ≠ 1 := by
    intro eq
    have h := congrArg Fin.val eq
    rw [e] at h
    exact (by decide : (2:ℕ) ≠ 1) h
  change drift (Equiv.refl _) (adjacent n) t 1 = 1
  simp [drift,adjacent,Equiv.swap_apply_of_ne_of_ne n₀ n₁]

theorem denominator (hn : 3 ≤ n) {d : ℤ} (hd : 0 ≤ d) :
    (∃ X, Shared (Equiv.refl _) (adjacent n) X d) ↔ (n : ℤ) ∣ d := by
  constructor
  · rintro ⟨X,hx⟩
    obtain ⟨w,_,e,_⟩ := (force_uniform _ _ (adjacent_step hn)).mp hx
    exact ⟨w,e.symm⟩
  rintro ⟨w,rfl⟩
  have pos : (0 : ℤ) < n := by omega
  have hw := nonneg_of_mul_nonneg_right hd pos
  exact ⟨_, (force_uniform _ _ (adjacent_step hn)).mpr ⟨w,hw,rfl,rfl⟩⟩

end Marriage
