import Rigidity

namespace Cycles

theorem center_for {n : ℕ} {L : List Mark} (h : Extended (4*n) L)
    (j : ℤ) (hj : 0 ≤ j) (le : j ≤ 2*n) : ∃ c : Fin (4*n), ((c.val : ℤ),j) ∈ L := by
  obtain ⟨⟨c,u⟩,hp,hu⟩ := List.mem_map.mp ((all_radii h).2 j hj le)
  have hv : Vertex (4*n) c := (h.2.2.1 _ hp).1
  unfold Vertex at hv
  change u = j at hu
  subst u
  refine ⟨⟨c.toNat,by omega⟩,?_⟩
  change ((c.toNat : ℤ),j) ∈ L
  rwa [show (c.toNat : ℤ) = c by omega]

theorem no_overlap {n : ℕ} {L : List Mark} {a b c : Fin (4*n)} {i j k : ℤ}
    (hn : 0 < n) (h : Extended (4*n) L)
    (ha : ((a.val : ℤ),i) ∈ L) (hb : ((b.val : ℤ),j) ∈ L) (hc : ((c.val : ℤ),k) ∈ L)
    (hij : i < j) (hjk : j < k) :
    a ≠ c ∧ ¬ ∃ x : Fin (4*n),
      (arc (4*n) a.val x.val = i ∧ arc (4*n) b.val x.val = j) ∨
      (arc (4*n) a.val x.val = i ∧ arc (4*n) c.val x.val = k) ∨
      (arc (4*n) b.val x.val = j ∧ arc (4*n) c.val x.val = k) := by
  constructor
  · intro e
    subst c
    have eq := List.inj_on_of_nodup_map h.1 ha hc rfl
    simp only [Prod.mk.injEq] at eq
    omega
  · rintro ⟨x,hx⟩
    have e := unique_cover hn h x.val (by unfold Vertex; omega)
    rcases hx with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
    · have eq := e.unique ⟨ha,p⟩ ⟨hb,q⟩
      simp only [Prod.mk.injEq] at eq
      omega
    · have eq := e.unique ⟨ha,p⟩ ⟨hc,q⟩
      simp only [Prod.mk.injEq] at eq
      omega
    · have eq := e.unique ⟨hb,p⟩ ⟨hc,q⟩
      simp only [Prod.mk.injEq] at eq
      omega

set_option maxHeartbeats 3000000

theorem exceptions {n : ℕ} {L : List Mark} (hn : 0 < n) (h : Extended (4*n) L) :
    3 ≤ n := by
  by_contra no
  have cases : n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl
  · obtain ⟨a,ha⟩ := center_for h 0 (by decide) (by decide)
    obtain ⟨b,hb⟩ := center_for h 1 (by decide) (by decide)
    obtain ⟨c,hc⟩ := center_for h 2 (by decide) (by decide)
    have w := no_overlap hn h ha hb hc (by decide) (by decide)
    have checked : ∀ a b c : Fin 4, a ≠ c → ∃ x : Fin 4,
        (arc 4 a.val x.val = 0 ∧ arc 4 b.val x.val = 1) ∨
        (arc 4 a.val x.val = 0 ∧ arc 4 c.val x.val = 2) ∨
        (arc 4 b.val x.val = 1 ∧ arc 4 c.val x.val = 2) := by decide +kernel
    exact w.2 (checked a b c w.1)
  · obtain ⟨a,ha⟩ := center_for h 1 (by decide) (by decide)
    obtain ⟨b,hb⟩ := center_for h 2 (by decide) (by decide)
    obtain ⟨c,hc⟩ := center_for h 3 (by decide) (by decide)
    have w := no_overlap hn h ha hb hc (by decide) (by decide)
    have checked : ∀ a b c : Fin 8, a ≠ c → ∃ x : Fin 8,
        (arc 8 a.val x.val = 1 ∧ arc 8 b.val x.val = 2) ∨
        (arc 8 a.val x.val = 1 ∧ arc 8 c.val x.val = 3) ∨
        (arc 8 b.val x.val = 2 ∧ arc 8 c.val x.val = 3) := by decide +kernel
    exact w.2 (checked a b c w.1)

end Cycles
