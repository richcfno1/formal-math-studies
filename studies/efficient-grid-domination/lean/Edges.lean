import Words

namespace Grid

variable {r : ℕ}

theorem top (f : Fin r → Bool) {t : ℤ} :
    Mark (extend f) (-1) t ↔ Mark (extend f) 0 t := by
  unfold Mark
  grind

theorem bottom (f : Fin r → Bool) {t : ℤ} (a : 0≤t) (b : t<4*r) :
    Mark (extend f) (4*r) t ↔ Mark (extend f) (4*r-1) t := by
  have h := periodic f (q:=t/4) (by omega) (by omega)
  unfold Mark
  grind

theorem left (f : Fin r → Bool) {t : ℤ} (a : 0≤t) (b : t<4*r) :
    Mark (extend f) t (-1) ↔ Mark (extend f) t 0 := by
  have h := lower_flip f (q:=t/4) (by omega) (by omega)
  unfold Mark
  grind

theorem right (f : Fin r → Bool) {t : ℤ} (a : 0≤t) (b : t<4*r) :
    Mark (extend f) t (4*r) ↔ Mark (extend f) t (4*r-1) := by
  have h := upper_flip f (q:=t/4) (by omega) (by omega)
  unfold Mark
  grind

end Grid
