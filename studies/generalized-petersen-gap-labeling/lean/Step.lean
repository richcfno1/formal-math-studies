import Words

namespace GP

theorem base15 : Block 15 :=
  seed [0,1,0,2,0,1,0,2,0,1,2,0,1,0,2] [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base16 : Block 16 :=
  seed [1,2,0,1,1,2,0,1,1,2,0,1,1,2,0,1] [0,1,0,0,0,1,0,0,0,1,0,1,0,1,0,0]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base17 : Block 17 :=
  seed [2,2,0,2,2,2,0,2,2,2,0,2,1,2,2,0,2] [1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,2,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base18 : Block 18 :=
  seed [0,2,1,2,0,2,1,2,0,2,1,2,2,0,2,1,2,2] [2,2,2,1,2,2,2,1,2,2,2,1,2,2,2,2,1,1]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blocks (n : ℤ) (hn : 15 ≤ n) : Block n := by
  by_cases h : 19 ≤ n
  · simpa using extend (by omega) (blocks (n-4) (by omega))
  have l : n ≤ 18 := by omega
  interval_cases n
  · exact base15
  · exact base16
  · exact base17
  · exact base18
termination_by n.toNat
decreasing_by omega

theorem stepTwo (n : ℤ) (hn : 5 ≤ n) (h : n ≠ 6) : Realizes n 2 3 := by
  by_cases c : 15 ≤ n
  · obtain ⟨x,y,p,t,b,d,_⟩ := blocks n c
    exact ⟨x,y,p,t,b,d⟩
  have r : n ≤ 14 := by omega
  interval_cases n
  · exact witness [0,0,0,0,1] [1,2,0,0,0] (by decide) (by decide +kernel)
  · contradiction
  · exact witness [0,1,0,2,0,1,2] [0,0,0,0,1,0,0] (by decide) (by decide +kernel)
  · exact witness [2,1,2,1,2,2,1,2] [0,2,2,2,2,0,2,1] (by decide) (by decide +kernel)
  · exact witness [0,0,0,1,0,0,2,1,0] [2,0,0,0,0,2,0,0,1] (by decide) (by decide +kernel)
  · exact witness [0,1,0,1,0,0,0,0,1,0] [2,0,0,0,1,2,0,0,0,0] (by decide) (by decide +kernel)
  · exact witness [0,0,0,1,0,1,0,0,0,1,0] [1,0,2,0,0,0,1,2,0,0,2] (by decide) (by decide +kernel)
  · exact witness [0,1,2,0,0,1,2,0,0,1,2,0] [0,0,0,2,1,0,0,2,0,0,0,1] (by decide) (by decide +kernel)
  · exact witness [0,0,1,0,0,1,0,0,0,0,1,0,0] [0,0,0,1,2,0,1,2,0,0,0,1,2] (by decide) (by decide +kernel)
  · exact witness [2,0,0,0,2,0,0,0,0,0,1,0,0,1] [0,1,1,0,0,1,1,0,2,0,0,2,0,0] (by decide) (by decide +kernel)

theorem reflected (n k : ℤ) (hn : 5 ≤ n) (h : 2*k+1=n) : Realizes n k 3 := by
  obtain ⟨x,y,p,t,b,d⟩ := stepTwo n hn (by omega)
  let u : Word := fun i => y (-2*i)
  let v : Word := fun i => x (-2*i)
  have a {f : Word} (w : Cyclic n f) (i : ℤ) : f (-2*(i+n))=f (-2*i) := by
    rw [mul_add,mul_comm (-2) n,shiftMul w]
  have A (i : ℤ) : outer u v i=inner 2 x y (-2*i) := by
    dsimp [outer,u,v,inner]
    rw [show -2*(i-1)=-2*i+2 by ring,show -2*(i+1)=-2*i-2 by ring]
    unfold gap
    omega
  have B (i : ℤ) : inner k u v i=outer x y (-2*i) := by
    dsimp [inner,u,v,outer]
    rw [show -2*(i-k)=-2*i-1+n by omega,p,show -2*(i+k)=-2*i+1+n*(-1) by omega,shiftMul p]
  refine ⟨u,v,a t,a p,fun i => (b _).symm,?_⟩
  intro i
  have C : outer x y (-2*(i+k))=outer x y (-2*i+1) := by
    unfold outer
    rw [show -2*(i+k)-1=-2*i+1-1+n*(-1) by omega,shiftMul p,
      show -2*(i+k)+1=-2*i+1+1+n*(-1) by omega,shiftMul p,
      show -2*(i+k)=-2*i+1+n*(-1) by omega,shiftMul t]
  unfold Local
  rw [A,A,B,B,C]
  have w := (d (-2*(i+1))).2.1
  rw [show -2*(i+1)+2=-2*i by ring] at w
  exact ⟨w.symm,(d _).1,(d _).2.2.symm⟩

end GP
