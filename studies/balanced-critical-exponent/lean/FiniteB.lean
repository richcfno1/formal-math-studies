import Period

namespace Balance

open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem size35 : Upper 35 := by
  exact Node.validated
    (g:=⟨16,2,by decide,by decide⟩) (q:=18) (pre:=[true,true,true])
    (loop:=[true,true,true,false,false,true,true,true,false,false]) (x:=1) (y:=441)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size36 : Upper 36 := by
  exact Node.validated
    (g:=⟨16,3,by decide,by decide⟩) (q:=16) (pre:=[true])
    (loop:=[true,true,false,false,true,true,true,false,false,true,false,false]) (x:=2) (y:=281)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size37 : Upper 37 := by
  exact Node.validated
    (g:=⟨17,2,by decide,by decide⟩) (q:=19) (pre:=[true])
    (loop:=[false,false,true,false,false,true,true,false,false]) (x:=1) (y:=25)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size38 : Upper 38 := by
  exact Node.validated
    (g:=⟨17,3,by decide,by decide⟩) (q:=17) (pre:=[true])
    (loop:=[true,true,true,false,false,false,true,true,true,true,true]) (x:=1) (y:=487)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size39 : Upper 39 := by
  exact Node.validated
    (g:=⟨18,2,by decide,by decide⟩) (q:=20) (pre:=[true])
    (loop:=[true,true,true,true,true,true,true,false,true,true,false,true]) (x:=1) (y:=199)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size40 : Upper 40 := by
  exact Node.validated
    (g:=⟨18,3,by decide,by decide⟩) (q:=18) (pre:=[true])
    (loop:=[false,true,false,true,true,false,false,true,false,false,true]) (x:=1) (y:=23)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size41 : Upper 41 := by
  exact Node.validated
    (g:=⟨19,2,by decide,by decide⟩) (q:=21) (pre:=[true])
    (loop:=[true,true,true,false,false,true,true,false,false,true,false,false]) (x:=1) (y:=117)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size42 : Upper 42 := by
  exact Node.validated
    (g:=⟨19,3,by decide,by decide⟩) (q:=19) (pre:=[true])
    (loop:=[true,true,true,true,false,true,false,true,false]) (x:=2) (y:=449)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size43 : Upper 43 := by
  exact Node.validated
    (g:=⟨20,2,by decide,by decide⟩) (q:=22) (pre:=[true,true])
    (loop:=[true,false,false,false,true,true,false,true,false,false]) (x:=1) (y:=397)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size44 : Upper 44 := by
  exact Node.validated
    (g:=⟨20,3,by decide,by decide⟩) (q:=20) (pre:=[true])
    (loop:=[true,true,true,false,true,true,false,false,false,true,true]) (x:=1) (y:=257)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size45 : Upper 45 := by
  exact Node.validated
    (g:=⟨21,2,by decide,by decide⟩) (q:=23) (pre:=[true])
    (loop:=[true,false,true,true,false,false,true,false,true,true,false,false]) (x:=1) (y:=625)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size46 : Upper 46 := by
  exact Node.validated
    (g:=⟨21,3,by decide,by decide⟩) (q:=21) (pre:=[true])
    (loop:=[true,false,true,true,true,true,true,true,false,false]) (x:=2) (y:=97)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size47 : Upper 47 := by
  exact Node.validated
    (g:=⟨22,2,by decide,by decide⟩) (q:=24) (pre:=[true])
    (loop:=[true,true,false,true,false,true,true,true,true,true]) (x:=1) (y:=27)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size48 : Upper 48 := by
  exact Node.validated
    (g:=⟨22,3,by decide,by decide⟩) (q:=22) (pre:=[true,true,true,true])
    (loop:=[true,false,true,false,false,true,true,true,false]) (x:=2) (y:=753)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size49 : Upper 49 := by
  exact Node.validated
    (g:=⟨23,2,by decide,by decide⟩) (q:=25) (pre:=[true])
    (loop:=[true,false,false,true,false,true,true,false,false,false]) (x:=1) (y:=469)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size50 : Upper 50 := by
  exact Node.validated
    (g:=⟨23,3,by decide,by decide⟩) (q:=23) (pre:=[true,true])
    (loop:=[true,true,true,false,true,false,true,false,false]) (x:=1) (y:=983)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size51 : Upper 51 := by
  exact Node.validated
    (g:=⟨24,2,by decide,by decide⟩) (q:=26) (pre:=[true])
    (loop:=[true,true,true,false,true,false,true,true,false,false,true,true]) (x:=1) (y:=263)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size52 : Upper 52 := by
  exact Node.validated
    (g:=⟨24,3,by decide,by decide⟩) (q:=24) (pre:=[true,true])
    (loop:=[false,true,true,true,true,true,true,true,true,false,false]) (x:=1) (y:=223)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size53 : Upper 53 := by
  exact Node.validated
    (g:=⟨25,2,by decide,by decide⟩) (q:=27) (pre:=[true])
    (loop:=[true,false,true,true,true,false,true,false,true,true,false]) (x:=1) (y:=497)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size54 : Upper 54 := by
  exact Node.validated
    (g:=⟨25,3,by decide,by decide⟩) (q:=25) (pre:=[true,true,true])
    (loop:=[true,true,true,false,true,false,true,false,false,false]) (x:=2) (y:=371)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size55 : Upper 55 := by
  exact Node.validated
    (g:=⟨26,2,by decide,by decide⟩) (q:=28) (pre:=[true])
    (loop:=[true,true,false,true,true,false,false,false,false,false,false,false]) (x:=1) (y:=679)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size56 : Upper 56 := by
  exact Node.validated
    (g:=⟨26,3,by decide,by decide⟩) (q:=26) (pre:=[true,true,false])
    (loop:=[false,false,true,true,false,true,true,false,false,true]) (x:=2) (y:=1285)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size57 : Upper 57 := by
  exact Node.validated
    (g:=⟨27,2,by decide,by decide⟩) (q:=29) (pre:=[true])
    (loop:=[true,true,true,false,true,true,false,true,true,true,true,true]) (x:=1) (y:=1471)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size58 : Upper 58 := by
  exact Node.validated
    (g:=⟨27,3,by decide,by decide⟩) (q:=27) (pre:=[true,false])
    (loop:=[false,true,false,true,true,false,true,false,false,true]) (x:=1) (y:=773)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

end
end Balance
