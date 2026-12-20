import Excursion
namespace Score
noncomputable section

theorem Exc.adjoin {x e u : W} (p : Exc e) (bx : Bal x) (gx : Good x)
    (bu : Bal u) (lu : Low u) (h : 0 ≤ area (e++(u++x))) : Good (x++(e++u)) := by
  rw [p.bal.area,bu.area] at h
  intro a b q ba
  rcases List.append_eq_append_iff.mp q with ⟨c,rfl,s⟩ | ⟨c,rfl,rfl⟩
  · rw [bx.area]
    have bc := ba.right bx
    rcases List.append_eq_append_iff.mp s with ⟨d,rfl,rfl⟩ | ⟨d,rfl,rfl⟩
    · have bd := bc.right p.bal
      rw [p.bal.area]
      by_cases hb : b = []
      · simp only [hb,List.append_nil] at h
        omega
      have hu := lu d b rfl (bu.right bd) hb
      rw [bd.area] at h
      omega
    · by_cases hc : c = []
      · simpa [hc,area] using gx x [] (by simp) bx
      have z := p.irreducible c d rfl bc hc
      simp only [z,List.append_nil] at h
      have v : area u ≤ 0 := by
        by_cases hu : u = []
        · simp [hu,area]
        exact (lu [] u rfl bu hu).le
      omega
  · exact gx a c rfl ba

/- Two versions of one bijection. In unrestricted mode the middle word is empty. -/
def Accept (r : Bool) (x : W) := r = true → Good x
def Pit (r : Bool) (u : W) := if r then Low u else u = []
def Pass (r : Bool) (w : W) := r = true → 0 ≤ area w

theorem pivot (r : Bool) {w : W} (b : Bal w) :
    ∃ u v, Bal u ∧ Pit r u ∧ Bal v ∧ Accept r v ∧ w = u++v := by
  cases r
  · exact ⟨[],w,bal_nil,rfl,b,by simp [Accept],rfl⟩
  · obtain ⟨u,v,p,q,g,t,h⟩ := split_low b
    exact ⟨u,v,p,q,g,fun _ => t,h⟩

theorem pivot_unique {r : Bool} {u v a b : W}
    (bu : Bal u) (pu : Pit r u) (gv : Accept r v)
    (ba : Bal a) (pa : Pit r a) (gb : Accept r b) (h : u++v = a++b) :
    u = a ∧ v = b := by
  cases r
  · simp [Pit] at pu pa
    simp [pu,pa] at h ⊢
    exact h
  · exact split_unique bu pu (gv rfl) ba pa (gb rfl) h

theorem pivot_valid {r : Bool} {x e u v : W} (bx : Bal x) (p : Exc e)
    (bu : Bal u) (pu : Pit r u) (gv : Accept r v) :
    Accept r (x++(e++(u++v))) ↔ Accept r x ∧ Pass r (e++(u++x)) := by
  cases r
  · simp [Accept,Pass]
  · constructor
    · intro z
      have h := z rfl
      refine ⟨fun _ => h.prefix, fun _ => ?_⟩
      have q := h (x++(e++u)) v (by simp) (bx.add (p.bal.add bu))
      rw [bx.area,p.bal.area] at q
      rw [p.bal.area,bu.area]
      omega
    · rintro ⟨gx,h⟩ _
      simpa only [List.append_assoc] using (p.adjoin bx (gx rfl) bu pu (h rfl)).append
        (bx.add (p.bal.add bu)) (gv rfl)

end
end Score
