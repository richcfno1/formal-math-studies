import FiniteA
import FiniteB
import FiniteC
import Large

namespace Balance

open Finset
open scoped Classical
noncomputable section

theorem upper (d : ℕ) (h : 11 ≤ d) : Upper d := by
  by_cases s : d ≤ 82
  · interval_cases d
    · exact size11
    · exact size12
    · exact size13
    · exact size14
    · exact size15
    · exact size16
    · exact size17
    · exact size18
    · exact size19
    · exact size20
    · exact size21
    · exact size22
    · exact size23
    · exact size24
    · exact size25
    · exact size26
    · exact size27
    · exact size28
    · exact size29
    · exact size30
    · exact size31
    · exact size32
    · exact size33
    · exact size34
    · exact size35
    · exact size36
    · exact size37
    · exact size38
    · exact size39
    · exact size40
    · exact size41
    · exact size42
    · exact size43
    · exact size44
    · exact size45
    · exact size46
    · exact size47
    · exact size48
    · exact size49
    · exact size50
    · exact size51
    · exact size52
    · exact size53
    · exact size54
    · exact size55
    · exact size56
    · exact size57
    · exact size58
    · exact size59
    · exact size60
    · exact size61
    · exact size62
    · exact size63
    · exact size64
    · exact size65
    · exact size66
    · exact size67
    · exact size68
    · exact size69
    · exact size70
    · exact size71
    · exact size72
    · exact size73
    · exact size74
    · exact size75
    · exact size76
    · exact size77
    · exact size78
    · exact size79
    · exact size80
    · exact size81
    · exact size82
  have m : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases m with e|e
  · let g : Palette := ⟨d/2-2,3,by omega,by decide⟩
    have z : g.d = d := by simp only [Palette.d,g]; omega
    rw [← z]
    exact Node.large_upper (g:=g) (q:=g.n) (Or.inr ⟨rfl,rfl⟩) (by simp only [g]; omega)
  · let g : Palette := ⟨d/2-1,2,by omega,by decide⟩
    have z : g.d = d := by simp only [Palette.d,g]; omega
    rw [← z]
    exact Node.large_upper (g:=g) (q:=g.n+2) (Or.inl ⟨rfl,rfl⟩) (by simp only [g]; omega)

end
end Balance
