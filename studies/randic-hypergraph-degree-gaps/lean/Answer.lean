import Spread
import Diameter

namespace Randic

open Finset
noncomputable section

variable {k n r : ℕ}

/-- Extremizers exist, and the same one works for both choices of competitor class. -/
theorem existence (w : Window k n r) :
    ∃ V E, Wins false k (count k n r) V E ∧ Wins true k (count k n r) V E := by
  obtain ⟨F,f,_⟩ := competitor w
  obtain ⟨H,h⟩ := realized f
  have hk := w.rank
  have hm := w.many
  exact ⟨_,_,wins h (by omega) (by omega) false,wins h (by omega) (by omega) true⟩

theorem gap (w : Window k n r) {V : Finset ℕ} {E : Graph} {flag : Bool}
    (h : Wins flag k (count k n r) V E) :
    n+1 ≤ V.card ∧ SmallDiameter E ∧
      ∃ x ∈ V, ∃ y ∈ V, n + 2*deg E y ≤ 2*deg E x + 3 := by
  have hk := w.rank
  have hm := w.many
  have g := global h (by omega) (by omega)
  rw [allVertices h.1 h.2.1 (by omega) (by omega)]
  exact ⟨enough w g.1,diameter g (by omega),spread w g⟩

theorem family (hk : 3 ≤ k) (hr : 1 ≤ r) (h : 2*r*k ≤ n) :
    ∃ m, 3 ≤ m ∧ m = n.choose k + r ∧ n.choose k < m ∧ m < (n+1).choose k ∧
      ∃ V E, Wins false k m V E ∧ Wins true k m V E ∧
      ¬ Balanced V E ∧ ¬ Prediction k m n V E := by
  have w : Window k n r := ⟨hk,hr,h⟩
  obtain ⟨V,E,a,b⟩ := existence w
  obtain ⟨x,s,y,t,j⟩ := (gap w a).2.2
  have z : ¬ Balanced V E := by
    intro d
    have := d x s y t
    have := w.order
    omega
  exact ⟨_,w.many,rfl,w.between.1,w.between.2,V,E,a,b,z,
    fun l => z (l.2 w.between.1 w.between.2).2⟩

theorem refute (onlyConnected : Bool) : ¬ Conjecture onlyConnected := by
  obtain ⟨m,p,_,_,_,V,E,a,b,_,q⟩ := family (k:=3) (r:=1) (n:=6)
    (by decide) (by decide) (by decide)
  intro g
  have t : Wins onlyConnected 3 m V E := by cases onlyConnected; exact a; exact b
  exact q (g 3 m (by decide) p V E t 6 (by decide))

theorem printed : ¬ Conjecture false := refute false

theorem restricted : ¬ Conjecture true := refute true

end
end Randic
