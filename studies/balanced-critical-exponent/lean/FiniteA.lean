import Period

namespace Balance

open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem size11 : Upper 11 := by
  exact Node.validated
    (g:=⟨4,2,by decide,by decide⟩) (q:=6) (pre:=[true])
    (loop:=[true,false,true,false,true,true,true]) (x:=1) (y:=3)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size12 : Upper 12 := by
  exact Node.validated
    (g:=⟨4,3,by decide,by decide⟩) (q:=4) (pre:=[true,false,true])
    (loop:=[true,true,true,true,false]) (x:=2) (y:=33)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size13 : Upper 13 := by
  exact Node.validated
    (g:=⟨5,2,by decide,by decide⟩) (q:=7) (pre:=[true,true,false,true,true])
    (loop:=[true,true,true,true,false,true,false]) (x:=1) (y:=43)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size14 : Upper 14 := by
  exact Node.validated
    (g:=⟨5,3,by decide,by decide⟩) (q:=5) (pre:=[true])
    (loop:=[true,false,false,true,true,false,false,true,false]) (x:=1) (y:=19)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size15 : Upper 15 := by
  exact Node.validated
    (g:=⟨6,2,by decide,by decide⟩) (q:=8) (pre:=[true,false])
    (loop:=[false,false,true,true,true,true,true,true]) (x:=1) (y:=53)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size16 : Upper 16 := by
  exact Node.validated
    (g:=⟨6,3,by decide,by decide⟩) (q:=6) (pre:=[false])
    (loop:=[true,false,true,false,true,false,true,false]) (x:=2) (y:=53)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size17 : Upper 17 := by
  exact Node.validated
    (g:=⟨7,2,by decide,by decide⟩) (q:=9) (pre:=[true])
    (loop:=[true,false,false,false,true,false,true,true,true]) (x:=1) (y:=19)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size18 : Upper 18 := by
  exact Node.validated
    (g:=⟨7,3,by decide,by decide⟩) (q:=7) (pre:=[true,true])
    (loop:=[true,false,true,true,false,true,false,true,false,false]) (x:=1) (y:=59)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size19 : Upper 19 := by
  exact Node.validated
    (g:=⟨8,2,by decide,by decide⟩) (q:=10) (pre:=[true,false])
    (loop:=[true,true,true,false,true,false,true]) (x:=1) (y:=61)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size20 : Upper 20 := by
  exact Node.validated
    (g:=⟨8,3,by decide,by decide⟩) (q:=8) (pre:=[true])
    (loop:=[true,true,true,true,false,false,true,true,true,true,true]) (x:=1) (y:=71)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size21 : Upper 21 := by
  exact Node.validated
    (g:=⟨9,2,by decide,by decide⟩) (q:=11) (pre:=[true])
    (loop:=[false,true,true,false,false,false,false,true,false]) (x:=1) (y:=113)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size22 : Upper 22 := by
  exact Node.validated
    (g:=⟨9,3,by decide,by decide⟩) (q:=9) (pre:=[true,false])
    (loop:=[true,false,true,true,true,false,true,true]) (x:=1) (y:=79)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size23 : Upper 23 := by
  exact Node.validated
    (g:=⟨10,2,by decide,by decide⟩) (q:=12) (pre:=[true,false])
    (loop:=[true,false,true,false,false,true,false,true]) (x:=1) (y:=123)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size24 : Upper 24 := by
  exact Node.validated
    (g:=⟨10,3,by decide,by decide⟩) (q:=10) (pre:=[true])
    (loop:=[true,true,true,true,false,false,false,false,true,true,false]) (x:=2) (y:=63)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size25 : Upper 25 := by
  exact Node.validated
    (g:=⟨11,2,by decide,by decide⟩) (q:=13) (pre:=[true,true,true])
    (loop:=[true,false,true,false,false,true,false,true,false,false]) (x:=1) (y:=223)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size26 : Upper 26 := by
  exact Node.validated
    (g:=⟨11,3,by decide,by decide⟩) (q:=11) (pre:=[true])
    (loop:=[true,true,false,false,true,true,false,true,false,true,false]) (x:=2) (y:=257)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size27 : Upper 27 := by
  exact Node.validated
    (g:=⟨12,2,by decide,by decide⟩) (q:=14) (pre:=[true,true,true,true,false,true,true])
    (loop:=[true,true,false,true,true,false]) (x:=1) (y:=283)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size28 : Upper 28 := by
  exact Node.validated
    (g:=⟨12,3,by decide,by decide⟩) (q:=12) (pre:=[false])
    (loop:=[false,false,true,false,true,false,false,true,true]) (x:=1) (y:=139)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size29 : Upper 29 := by
  exact Node.validated
    (g:=⟨13,2,by decide,by decide⟩) (q:=15) (pre:=[true,true,false])
    (loop:=[true,false,false,true,false,false,true]) (x:=1) (y:=213)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size30 : Upper 30 := by
  exact Node.validated
    (g:=⟨13,3,by decide,by decide⟩) (q:=13) (pre:=[false])
    (loop:=[true,true,false,false,false,false,false,true,true]) (x:=2) (y:=59)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size31 : Upper 31 := by
  exact Node.validated
    (g:=⟨14,2,by decide,by decide⟩) (q:=16) (pre:=[true])
    (loop:=[true,true,true,true,true,true,false,false,false,false]) (x:=1) (y:=397)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size32 : Upper 32 := by
  exact Node.validated
    (g:=⟨14,3,by decide,by decide⟩) (q:=14) (pre:=[false])
    (loop:=[false,true,false,true,false,true,true,true,true,true,false,false]) (x:=1) (y:=17)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size33 : Upper 33 := by
  exact Node.validated
    (g:=⟨15,2,by decide,by decide⟩) (q:=17) (pre:=[true])
    (loop:=[true,true,true,true,false,false,true,true,true,true,true]) (x:=1) (y:=473)
    (by left; exact ⟨rfl,rfl⟩) (by decide +kernel)

theorem size34 : Upper 34 := by
  exact Node.validated
    (g:=⟨15,3,by decide,by decide⟩) (q:=15) (pre:=[true])
    (loop:=[true,true,true,true,true,true,false,false,false,true,true]) (x:=1) (y:=283)
    (by right; exact ⟨rfl,rfl⟩) (by decide +kernel)

end
end Balance
