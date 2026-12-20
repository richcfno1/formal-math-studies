import Expression

noncomputable section
namespace Twos
open scoped Classical


theorem three16 : Build (2*3^16) 32 := by
  have a := Build.two.add ((Build.two.add (two_pow 2)).scale 3)
  have b := Build.two.add ((Build.two.add ((Build.two.add (two_pow 10)).scale 2)).scale 2)
  exact Build.two.add ((a.mul b).scale 5)

theorem five10 : Build (2*5^10) 30 := by
  have a := Build.two.add (two_pow 1)
  have b := Build.two.add (two_pow 6)
  have c := Build.two.add (b.scale 3)
  have d := Build.two.add ((a.mul b).scale 1)
  exact Build.two.add (((a.mul c).mul d).scale 1)

theorem mixed81 : Build (2*3^8*5) 19 :=
  Build.two.add ((Build.two.add ((Build.two.add (two_pow 10)).scale 3)).scale 2)

theorem mixed26 : Build (2*3^2*5^6) 22 := by
  have a := Build.two.add (two_pow 4)
  have b := Build.two.add ((Build.two.add (two_pow 7)).scale 2)
  exact Build.two.add ((a.mul b).scale 3)

theorem six : Build 6 3 := Build.two.add (two_pow 1)
theorem ten : Build 10 4 := Build.two.add (two_pow 2)

theorem six16 : Build (6^16) 47 := three16.scale 15
theorem ten10 : Build (10^10) 39 := five10.scale 9
theorem product81 : Build (6^8*10) 27 := mixed81.scale 8
theorem product26 : Build (6^2*10^6) 29 := mixed26.scale 7

end Twos
