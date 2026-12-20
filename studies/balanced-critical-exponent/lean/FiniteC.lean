import Period

namespace Balance

open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem size59 : Upper 59 := by
  exact Node.validated
    (g:=⟨28,2,by decide,by decide⟩) (q:=30) (pre:=[true,true,false])
    (loop:=[true,true,false,false,false,false,false,false,true]) (x:=1) (y:=479)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size60 : Upper 60 := by
  exact Node.validated
    (g:=⟨28,3,by decide,by decide⟩) (q:=28) (pre:=[true])
    (loop:=[true,true,true,false,true,true,true,true,true,false,true,true,false,false]) (x:=1) (y:=1241)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size61 : Upper 61 := by
  exact Node.validated
    (g:=⟨29,2,by decide,by decide⟩) (q:=31) (pre:=[true,true,true])
    (loop:=[true,true,true,true,false,true,false]) (x:=1) (y:=1583)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size62 : Upper 62 := by
  exact Node.validated
    (g:=⟨29,3,by decide,by decide⟩) (q:=29) (pre:=[true,false,true,true])
    (loop:=[true,false,true,false,true,false,false,false]) (x:=1) (y:=713)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size63 : Upper 63 := by
  exact Node.validated
    (g:=⟨30,2,by decide,by decide⟩) (q:=32) (pre:=[true,true,false])
    (loop:=[true,true,true,false,false,false,false,true,true,true]) (x:=1) (y:=1453)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size64 : Upper 64 := by
  exact Node.validated
    (g:=⟨30,3,by decide,by decide⟩) (q:=30) (pre:=[true,true,true,true,false])
    (loop:=[false,true,true,true,false,true,true,true]) (x:=1) (y:=679)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size65 : Upper 65 := by
  exact Node.validated
    (g:=⟨31,2,by decide,by decide⟩) (q:=33) (pre:=[true])
    (loop:=[false,false,true,false,true,true,false,true,true,true,true]) (x:=1) (y:=1453)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size66 : Upper 66 := by
  exact Node.validated
    (g:=⟨31,3,by decide,by decide⟩) (q:=31) (pre:=[false])
    (loop:=[true,true,true,true,false,true,true,true,false,false,true]) (x:=2) (y:=81)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size67 : Upper 67 := by
  exact Node.validated
    (g:=⟨32,2,by decide,by decide⟩) (q:=34) (pre:=[true,true])
    (loop:=[true,true,true,true,false,false,true,false,true,true,false]) (x:=1) (y:=1691)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size68 : Upper 68 := by
  exact Node.validated
    (g:=⟨32,3,by decide,by decide⟩) (q:=32) (pre:=[true,true,true])
    (loop:=[true,true,false,false,true,true,true,false,false,false]) (x:=2) (y:=841)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size69 : Upper 69 := by
  exact Node.validated
    (g:=⟨33,2,by decide,by decide⟩) (q:=35) (pre:=[true,true,true,true])
    (loop:=[true,false,true,true,true,false,false,true,false]) (x:=1) (y:=805)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size70 : Upper 70 := by
  exact Node.validated
    (g:=⟨33,3,by decide,by decide⟩) (q:=33) (pre:=[true,true])
    (loop:=[true,true,true,true,true,false,false,true,false,false]) (x:=2) (y:=239)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size71 : Upper 71 := by
  exact Node.validated
    (g:=⟨34,2,by decide,by decide⟩) (q:=36) (pre:=[true])
    (loop:=[false,true,true,true,false,true,false,false,false,false,true,true]) (x:=1) (y:=1847)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size72 : Upper 72 := by
  exact Node.validated
    (g:=⟨34,3,by decide,by decide⟩) (q:=34) (pre:=[true,true,false])
    (loop:=[true,true,false,true,true,true,false,false,false,true]) (x:=1) (y:=1131)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size73 : Upper 73 := by
  exact Node.validated
    (g:=⟨35,2,by decide,by decide⟩) (q:=37) (pre:=[true,true])
    (loop:=[true,true,true,false,true,false,false,true,true,true,false,true,false,false]) (x:=1) (y:=499)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size74 : Upper 74 := by
  exact Node.validated
    (g:=⟨35,3,by decide,by decide⟩) (q:=35) (pre:=[true])
    (loop:=[true,true,true,false,false,true,false,true,true,true,false,true,true,false,false]) (x:=2) (y:=691)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size75 : Upper 75 := by
  exact Node.validated
    (g:=⟨36,2,by decide,by decide⟩) (q:=38) (pre:=[true,true,true,true,true,false])
    (loop:=[true,true,false,true,false,true,true]) (x:=1) (y:=1859)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size76 : Upper 76 := by
  exact Node.validated
    (g:=⟨36,3,by decide,by decide⟩) (q:=36) (pre:=[false])
    (loop:=[false,true,true,true,true,true,true,true,true,false,false]) (x:=1) (y:=1099)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size77 : Upper 77 := by
  exact Node.validated
    (g:=⟨37,2,by decide,by decide⟩) (q:=39) (pre:=[true,true,true,true])
    (loop:=[true,true,false,false,false,true,false,false,false,false,true,false]) (x:=1) (y:=875)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size78 : Upper 78 := by
  exact Node.validated
    (g:=⟨37,3,by decide,by decide⟩) (q:=37) (pre:=[true])
    (loop:=[true,true,false,true,false,false,false,true,true,true,true,true]) (x:=1) (y:=125)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size79 : Upper 79 := by
  exact Node.validated
    (g:=⟨38,2,by decide,by decide⟩) (q:=40) (pre:=[true])
    (loop:=[true,true,true,true,true,true,false,true,true,true,true,true,true,false]) (x:=1) (y:=2209)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size80 : Upper 80 := by
  exact Node.validated
    (g:=⟨38,3,by decide,by decide⟩) (q:=38) (pre:=[true,true])
    (loop:=[false,true,true,true,true,true,true,false,true,false]) (x:=1) (y:=2669)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size81 : Upper 81 := by
  exact Node.validated
    (g:=⟨39,2,by decide,by decide⟩) (q:=41) (pre:=[true])
    (loop:=[false,true,false,true,false,true,true,false,false,true,false]) (x:=1) (y:=2047)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size82 : Upper 82 := by
  exact Node.validated
    (g:=⟨39,3,by decide,by decide⟩) (q:=39) (pre:=[true,true])
    (loop:=[false,false,true,false,false,true,false,true,true,true,true,true,false]) (x:=2) (y:=397)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

end
end Balance
