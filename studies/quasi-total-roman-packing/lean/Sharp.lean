import Literal

namespace Roman

open Finset
open scoped Classical
noncomputable section

theorem brushValues (m : ℕ) (h : 1 ≤ m) : let G := brush (4*m)
    NoIso G ∧ G.Connected ∧ gamma G=4*m ∧ total G=4*m ∧ quasi G=6*m ∧
    rho G=4*m ∧ printedRho G=4 := by
  have n := pathIso (n:=4*m) (by omega)
  obtain ⟨a,b,c⟩ := pendantPack n
  have t := coronaFormula n
  rw [pathTotal h] at t
  simp only [Fintype.card_fin] at a b c t
  exact ⟨safe _,connected (pathConn (by omega)),b,c,by rw [brush,t]; omega,a,
    printExact (by omega)⟩

theorem literalFailure (m : ℕ) (h : 3 ≤ m) :
    ¬ Claim (brush (4*m)) (printedRho (brush (4*m))) := by
  obtain ⟨_,_,a,b,c,_,d⟩ := brushValues m (by omega)
  unfold Claim
  omega

theorem unbounded (r : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n × Bool)), NoIso G ∧ G.Connected ∧
    quasi G+printedRho G+r < gamma G+total G := by
  obtain ⟨t,q,a,b,c,_,d⟩ := brushValues (r+3) (by omega)
  exact ⟨_,_,t,q,by omega⟩

abbrev dense (n : ℕ) := SimpleGraph.completeGraph (Fin n)

theorem fullTotal (n : ℕ) (h : 2 ≤ n) : NoIso (dense n) ∧ total (dense n)=2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have e : a ≠ b := by intro r; have s := congrArg Fin.val r; norm_num [a,b] at s
  have t : Tot (dense n) {a,b} := by
    intro x
    by_cases l : x=a
    · exact ⟨b,by simp,show x ≠ b by rwa [l]⟩
    exact ⟨a,by simp,l⟩
  have safe : NoIso (dense n) := by
    intro x
    obtain ⟨y,_,c⟩ := t x
    exact ⟨_,c⟩
  obtain ⟨D,p,q⟩ := getTot safe
  obtain ⟨x,u,_⟩ := p a
  obtain ⟨y,v,r⟩ := p x
  have l : #({x,y} : Finset (Fin n)) ≤ #D :=
    card_le_card (insert_subset u (singleton_subset_iff.mpr v))
  have w : total (dense n) ≤ #({a,b} : Finset (Fin n)) := min_le t
  rw [show #({x,y} : Finset (Fin n))=2 by simp [r.ne]] at l
  rw [show #({a,b} : Finset (Fin n))=2 by simp [e]] at w
  exact ⟨safe,by omega⟩

theorem tight (d : ℕ) (h : 0 < d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n × Bool)), NoIso G ∧ G.Connected ∧
      d*quasi G+(d-1)*rho G < d*(gamma G+total G) := by
  let n := 2*d+1
  have t : 2 ≤ n := by dsimp [n]; omega
  let N : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨p,e⟩ := fullTotal n t
  obtain ⟨a,b,c⟩ := pendantPack p
  have z := coronaFormula p
  refine ⟨n,corona (dense n),safe _,connected SimpleGraph.connected_top,?_⟩
  rw [a,b,c,z,e,Fintype.card_fin]
  have q : d-1+1=d := by omega
  dsimp [n]
  nlinarith [congrArg (fun i => i*(2*d+1)) q]

end
end Roman
