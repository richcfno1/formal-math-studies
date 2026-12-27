import Band

/-! Intersection classified by all row displacements relative to an anchor row. -/
namespace Marriage

open Finset

variable {n : ℕ} [NeZero n] {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Equiv.Perm (Fin n)} {X : Fin n → Fin n → K} {u : K}

omit [LinearOrder K] [IsStrictOrderedRing K] [CommRing K] in
theorem periodic_one {f : Fin n → K} (h : ∀ i, f i = f (i+1)) (i : Fin n) : f i = f 0 := by
  obtain ⟨a,ha⟩ := i
  induction a with
  | zero => rfl
  | succ a ih =>
    let t : Fin n := ⟨a, by omega⟩
    have eq : t+1 = (⟨a+1,ha⟩ : Fin n) := Fin.ext (Fin.val_add_one_of_lt' ha)
    rw [← eq, ← h]
    exact ih t.isLt

theorem flat_bands (h : Fair (forward p) (reverse p) X u) (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    band (rline p X i) k = band (rline p X (p.symm 0)) k := by
  cases k with
  | zero => simp [band]
  | succ k =>
    have hh : ∀ a, band (rline p X (p.symm a)) (k+1) =
        band (rline p X (p.symm (a+1))) (k+1) := by
      intro a
      simpa using next_band h (p.symm a) ⟨k,by omega⟩
    simpa using periodic_one (f := fun a => band (rline p X (p.symm a)) (k+1)) hh (p i)

theorem simplex (p : Equiv.Perm (Fin n)) (X : Fin n → Fin n → K) (u : K) :
    Fair (forward p) (reverse p) X u ↔
    ∃ f : Fin n → K, (∀ s, 0 ≤ f s) ∧ (∑ s, f s) = u ∧ X = colors p f := by
  refine ⟨?_, fun ⟨f,hf,ht,e⟩ => e.symm ▸ colors_fair p hf ht⟩
  intro h
  refine ⟨X (p.symm 0), h.1 _,h.2.1 _,?_⟩
  funext i j
  let s := j-p i
  have e := flat_bands h i (s.val+1) s.isLt
  rw [band_next,band_next,flat_bands h i _ s.isLt.le, add_right_inj] at e
  simpa [s,rline,colors] using e

variable {q : Equiv.Perm (Fin n)}

def drift (p q : Equiv.Perm (Fin n)) (a i : Fin n) := (q a - p a) - (q i - p i)

theorem common_simplex (p q : Equiv.Perm (Fin n)) (a : Fin n) (X : Fin n → Fin n → K) (u : K) :
    Fair (forward p) (reverse p) X u ∧ Fair (forward q) (reverse q) X u ↔
    ∃ f : Fin n → K, (∀ s, 0 ≤ f s) ∧ (∑ s, f s) = u ∧ X = colors p f ∧
      ∀ i s, f s = f (s + drift p q a i) := by
  rw [simplex,simplex]
  constructor
  · rintro ⟨⟨f,hf,tf,e⟩,⟨g,_,_,d⟩⟩
    refine ⟨f,hf,tf,e, fun i s => ?_⟩
    have eq : ∀ r t, f (t - p r) = g (t - q r) :=
      fun r t => congrFun (congrFun (e.symm.trans d) r) t
    have k := eq i (s+p i)
    have l := eq a (s+p i-q i+q a)
    rw [add_sub_cancel_right] at k l
    rw [k, ← l]
    congr 1
    unfold drift
    abel
  rintro ⟨f,hf,tf,e,h⟩
  let g := fun s => f (q a - p a + s)
  have ht : ∑ s, g s = u := by
    let t : Equiv.Perm (Fin n) := across (Equiv.refl _) (q a - p a)
    exact (Equiv.sum_comp t f).trans tf
  refine ⟨⟨f,hf,tf,e⟩,g,(fun _ => hf _),ht,e.trans ?_⟩
  funext i j
  change f (j-p i) = f (q a - p a + (j-q i))
  rw [h i (j-p i)]
  congr 1
  unfold drift
  abel

end Marriage
