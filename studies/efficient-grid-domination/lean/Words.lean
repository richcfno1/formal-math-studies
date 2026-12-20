import Plane

namespace Grid

variable {r : ℕ}

def bits (f : Fin r → Bool) (t : ℤ) : Prop :=
  ∃ i : Fin r, (i.val : ℤ)=t ∧ f i=true

def extend (f : Fin r → Bool) (t : ℤ) : Prop :=
  if t<0 then ¬bits f (-1-t) else if t<r then bits f t else ¬bits f (2*r-1-t)

theorem read (f : Fin r → Bool) (i : Fin r) :
    extend f i.val ↔ f i=true := by
  simp only [extend,bits,show ¬ (i.val:ℤ)<0 by omega,show (i.val:ℤ)<r by omega,
    ite_false,ite_true]
  exact ⟨fun ⟨j,e,p⟩ => (show j=i by exact Fin.ext (by omega)) ▸ p,fun h => ⟨i,rfl,h⟩⟩

theorem lower_flip (f : Fin r → Bool) {q : ℤ} (a : 0≤q) (b : q<r) :
    extend f (-1-q) ↔ ¬extend f q := by
  simp [extend,show -1-q<0 by omega,show -1-(-1-q)=q by omega,not_lt.mpr a,b]

theorem upper_flip (f : Fin r → Bool) {q : ℤ} (a : 0≤q) (b : q<r) :
    extend f (r+q) ↔ ¬extend f (r-1-q) := by
  simp [extend,show ¬ (r:ℤ)+q<0 by omega,show ¬ (r:ℤ)+q<r by omega,
    show 2*(r:ℤ)-1-(r+q)=r-1-q by omega,show ¬(r:ℤ)-1-q<0 by omega,
    show (r:ℤ)-1-q<r by omega]

theorem periodic (f : Fin r → Bool) {q : ℤ} (a : 0≤q) (b : q<r) :
    extend f (r+q) ↔ extend f (q-r) := by
  simp [extend,show ¬ (r:ℤ)+q<0 by omega,show ¬ (r:ℤ)+q<r by omega,
    show 2*(r:ℤ)-1-(r+q) = -1-(q-r) by omega,show q-(r:ℤ)<0 by omega]

end Grid
