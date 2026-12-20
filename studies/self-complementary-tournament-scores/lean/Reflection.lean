import Minimum
namespace Score
noncomputable section

theorem Low.good_rev {x : W} (l : Low x) : Good x.reverse := by
  intro a b e ha
  by_cases h : a = []
  · simp [h,area]
  have er := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append] at er
  have v := l _ _ er (by simpa [Bal] using ha) (by simpa using h)
  have p := rev_area a
  unfold Bal at ha
  rw [ha,zero_add,mul_one] at p
  omega

def wrap (w : W) : W := true::true::(w++[false,false])
theorem wrap_inj : Function.Injective wrap := by
  intro u v h
  simp [wrap] at h
  exact h

@[simp] theorem wrap_bal {w : W} (h : Bal w) : Bal (wrap w) := by
  unfold Bal at *
  simp [wrap,ht,h]

theorem wrap_high {w : W} (bw : Bal w) (gw : Good w)
    (a b : W) (e : wrap w = a++b) (ha : Bal a) (hne : a ≠ []) : dn a < area a := by
  obtain ⟨u,r,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [wrap,List.cons_append,List.cons.injEq] at e
  obtain ⟨rfl,e⟩ := e
  cases r with
  | nil => simp [Bal,ht] at ha
  | cons v r =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    unfold Bal at ha
    simp only [ht] at ha
    simp only [area,dn]
    rcases List.append_eq_append_iff.mp e with ⟨c,rfl,_⟩|⟨c,rfl,_⟩
    · have q := measure (w++c)
      have g : -1 ≤ area c := by
        have hc : c <+: [false,false] := by exact ⟨b,by symm; assumption⟩
        rw [List.prefix_iff_eq_take] at hc
        rcases (show c.length = 0 ∨ c.length = 1 ∨ 2 ≤ c.length by omega) with d|d|d
        · rw [d] at hc; simp [hc,area]
        · rw [d] at hc; simp [hc,area,dn]
        · rw [List.take_of_length_le (by simpa using d)] at hc
          simp [hc,area,dn]
      have hh : 2 ≤ dn (w++c) := by
        rw [ht_add] at ha
        unfold Bal at bw
        have v := measure c
        rw [dn_add]
        have u : 0 < c.length := by
          by_contra! h
          have z : c = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [z] at ha; simp [ht,bw] at ha
        omega
      have p := all_good bw gw w [] (by simp)
      rw [bw.area]
      omega
    · have q := measure r
      have p := all_good bw gw r c rfl
      omega

theorem wrap_low {w : W} (bw : Bal w) (gw : Good w) : Low (wrap w).reverse := by
  intro a b e hb hne
  have er := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append] at er
  have p := wrap_high bw gw _ _ er (by simpa [Bal] using hb) (by simpa using hne)
  have v := rev_area b.reverse
  simp only [List.reverse_reverse,rev_ht] at v
  unfold Bal at hb
  rw [hb,zero_add,mul_one] at v
  omega
end
end Score
