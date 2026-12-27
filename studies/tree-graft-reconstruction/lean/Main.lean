import Chain
import Prescribe

/-!
One separation constraint together with an arbitrary upper network.
An endpoint formula suffices if a collection of tips spans every path.
Only backbone locations are used in this section.
-/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

def inside (p : Bud X) (x : X) := T.d p.z x ≤ p.h

def outward (p : Bud X) (a : X) := max 0 (T.d a p.z - p.h)

theorem outward_le (p : Bud X) (a x : X) (hx : inside T p x) :
    outward T p a ≤ T.d a x := by
  unfold inside at hx
  exact max_le (T.nonneg _ _) (by linarith [T.triangle a x p.z, T.symm x p.z])

theorem reaches_outward (p : Bud X) (a : X) (hp : 0 ≤ p.h) :
    ∃ x, inside T p x ∧ T.d a x = outward T p a := by
  rcases le_total (T.d a p.z) p.h with h | h
  · refine ⟨a, by unfold inside; rw [T.symm]; exact h, ?_⟩
    rw [T.self, outward, max_eq_left (by linarith)]
  · obtain ⟨x,hx,hz⟩ := T.segment a p.z (T.d a p.z - p.h) (by linarith) (by linarith)
    refine ⟨x, ?_, ?_⟩
    · unfold inside
      rw [T.symm]
      linarith
    · rw [T.symm a x,hx,outward,max_eq_right (by linarith)]

def spans {J : Type} (tip : J → X) := ∀ x y, ∃ i j,
  T.d (tip i) (tip j) = T.d (tip i) x + T.d x y + T.d (tip j) y

theorem tip_iff {J : Type} (tip : J → X) (ht : spans T tip)
    (p q : Bud X) (hp : 0 ≤ p.h) (hq : 0 ≤ q.h) (b : ℝ) :
    (∃ x y, inside T p x ∧ inside T q y ∧ b ≤ T.d x y) ↔
      ∃ i j, b + outward T p (tip i) + outward T q (tip j) ≤ T.d (tip i) (tip j) := by
  constructor
  · rintro ⟨x,y,hx,hy,hb⟩
    obtain ⟨i,j,h⟩ := ht x y
    exact ⟨i,j,by linarith [outward_le T p (tip i) x hx, outward_le T q (tip j) y hy]⟩
  · rintro ⟨i,j,h⟩
    obtain ⟨x,hx,ha⟩ := reaches_outward T p (tip i) hp
    obtain ⟨y,hy,hb⟩ := reaches_outward T q (tip j) hq
    refine ⟨x,y,hx,hy,?_⟩
    linarith [T.triangle (tip i) x (tip j), T.triangle x y (tip j), T.symm y (tip j)]

theorem trim (p : Bud X) (x y : X) (hx : inside T p x) (m : ℝ)
    (hm : T.d p.z y ≤ m) (hd : m ≤ T.d x y) :
    ∃ z, inside T p z ∧ T.d z y = m := by
  have hp := (T.nonneg _ _).trans hx
  obtain ⟨z, hz, he⟩ := T.segment y x m ((T.nonneg _ _).trans hm)
    (by rw [T.symm]; exact hd)
  have hh := on_path T (show T.d z y + T.d z x = T.d y x by linarith) p.z
  unfold inside at *
  refine ⟨z, ?_, hz⟩
  rw [T.symm p.z z, hh]
  exact max_le (by linarith) (by linarith [T.nonneg z x])

theorem clip (p q : Bud X) (b m : ℝ) (hb : b ≤ m) (hm : T.d p.z q.z ≤ m)
    (h : ∃ x y, inside T p x ∧ inside T q y ∧ b ≤ T.d x y) :
    ∃ x y, inside T p x ∧ inside T q y ∧ b ≤ T.d x y ∧ T.d x y ≤ m := by
  obtain ⟨x,y,hx,hy,hd⟩ := h
  rcases le_total (T.d x y) m with h₀ | h₀
  · exact ⟨x,y,hx,hy,hd,h₀⟩
  rcases le_total (T.d p.z y) m with h₁ | h₁
  · obtain ⟨z,hz,he⟩ := trim T p x y hx m h₁ h₀
    exact ⟨z,y,hz,hy,he.symm ▸ hb, he.le⟩
  · obtain ⟨z,hz,he⟩ := trim T q y p.z hy m (by rw [T.symm]; exact hm)
      (by rw [T.symm]; exact h₁)
    rw [T.symm] at he
    refine ⟨p.z,z,?_,hz,he.symm ▸ hb,he.le⟩
    unfold inside
    rw [T.self]
    exact (T.nonneg _ _).trans hx

variable [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
  (U : V → Profile X I) (B : Budget V) (r : ℝ)

def ball (v : V) := apex T (tighten U B r v)

theorem pair_extension {u v : V} (hne : u ≠ v)
    (hr : 0 ≤ r) (hf : metricTest T U B r) {x y : X}
    (hx : inside T (ball T U B r u) x) (hy : inside T (ball T U B r v) y)
    (hd : T.d x y ≤ shortest B r u v) :
    ∃ f, positioned T U B r f ∧ f u = x ∧ f v = y := by
  classical
  let a := fun w => if w = u then x else y
  let s := fun w => w = u ∨ w = v
  have hu : a u = x := by simp [a]
  have hv : a v = y := by simp [a, Ne.symm hne]
  have hc : consistent T U B r s a := by
    refine ⟨hf, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · rw [hu]
        exact (cone_iff _ _ _).mpr (by simpa [atSite,inside,ball] using hx)
      · rw [hv]
        exact (cone_iff _ _ _).mpr (by simpa [atSite,inside,ball] using hy)
    · intro i j hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rw [T.self]; exact shortest_nonneg B hr _ _
      · rw [hu,hv]; exact hd
      · rw [hv,hu,T.symm,shortest_symm B r]; exact hd
      · rw [T.self]; exact shortest_nonneg B hr _ _
  obtain ⟨f,hp,ha⟩ := (extend_positions T U B r s a hr).mpr hc
  exact ⟨f,hp,(ha _ (Or.inl rfl)).trans hu,(ha _ (Or.inr rfl)).trans hv⟩

end Graft

end

/-!
Simultaneous grafts. Opposite pair constraints lead to five-cell and
path tests, respectively. Here one lower bound is added to the entire
upper network for placements on the backbone.
-/

noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

variable [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
  (U : V → Profile X I) (B : Budget V) (r : ℝ)

theorem mixed_iff {u v : V} (hne : u ≠ v) (hr : 0 ≤ r) (b : ℝ) :
    (∃ f, positioned T U B r f ∧ b ≤ T.d (f u) (f v)) ↔
      metricTest T U B r ∧ b ≤ shortest B r u v ∧
        ∃ x y, inside T (ball T U B r u) x ∧ inside T (ball T U B r v) y ∧ b ≤ T.d x y := by
  constructor
  · rintro ⟨f,hf,hd⟩
    have ht := (upper_closure T U B hr).mp ⟨_,hf⟩
    exact ⟨ht, hd.trans (positioned_shortest T U B r hf u v),
      f u, f v, (marginal T U B r hr ht u _).mp ⟨f,hf,rfl⟩,
      (marginal T U B r hr ht v _).mp ⟨f,hf,rfl⟩, hd⟩
  · rintro ⟨ht,hb,hd⟩
    have hg : T.d (ball T U B r u).z (ball T U B r v).z ≤ shortest B r u v :=
      positioned_shortest T U B r (f := fun i => (ball T U B r i).z)
        (placement T U B hr ht) u v
    obtain ⟨x,y,hx,hy,hl,hu⟩ := clip T _ _ _ _ hb hg hd
    obtain ⟨f,hf,h₁,h₂⟩ := pair_extension T U B r hne hr ht hx hy hu
    exact ⟨f,hf,by rw [h₁,h₂]; exact hl⟩

theorem mixed_tips {J : Type} (tip : J → X) (htip : spans T tip)
    {u v : V} (hne : u ≠ v) (hr : 0 ≤ r) (b : ℝ) :
    (∃ f, positioned T U B r f ∧ b ≤ T.d (f u) (f v)) ↔
      metricTest T U B r ∧ b ≤ shortest B r u v ∧
        ∃ i j, b + outward T (ball T U B r u) (tip i) + outward T (ball T U B r v) (tip j) ≤
          T.d (tip i) (tip j) := by
  rw [mixed_iff T U B r hne hr]
  apply and_congr_right
  intro ht
  have h (w : V) : 0 ≤ (ball T U B r w).h :=
    (apex_nonneg _ _).mpr (tightened_ok T U B hr ht w)
  rw [tip_iff T tip htip _ _ (h u) (h v) b]

end Graft
