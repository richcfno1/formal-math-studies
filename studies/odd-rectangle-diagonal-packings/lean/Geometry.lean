import Journal
open Finset
namespace OddGrids
noncomputable section

def interpolate (x y : ℤ) (t : ℝ) := (x:ℝ)+t*((y:ℝ)-x)
def castPt (a : Point) : ℝ × ℝ := (a.1,a.2)
def tracePt (e : Segment) (t : ℝ) : ℝ × ℝ :=
  (interpolate e.1.1 e.2.1 t,interpolate e.1.2 e.2.2 t)

def touch (e d : Segment) :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ Set.Icc (0:ℝ) 1, tracePt e t=tracePt d z

def Packing (W H : ℤ) (S : Finset Segment) : Prop :=
  (∀ e ∈ S, e.1 ∈ grid (W+1) (H+1) ∧ e.2 ∈ grid (W+1) (H+1) ∧
    UnitStep e.1.1 e.2.1 ∧ UnitStep e.1.2 e.2.2 ∧ e.1.2%2=1) ∧
    (∀ e ∈ S, ∀ d ∈ S, touch e d → e=d)

variable {w h : ℤ} {e d : Segment} {x y : ℤ}

theorem halfway (a : UnitStep x y) : interpolate x y (1/2) = (min x y : ℤ) + (1/2:ℝ) := by
  unfold interpolate
  rcases a with rfl|rfl
  · rw [min_eq_left (by omega)]; push_cast; ring
  · rw [min_eq_right (by omega)]; push_cast; ring

theorem middle (a : Diagonal w h e) :
    tracePt e (1/2)=(((cell e).1:ℝ)+1/2,((cell e).2:ℝ)+1/2) := by
  rw [tracePt,halfway a.2.2.1,halfway a.2.2.2.1]
  rfl

theorem interior (a : UnitStep x y) {t : ℝ} (lt : 0<t) (gt : t<1) :
    (min x y : ℤ) < interpolate x y t ∧ interpolate x y t < (min x y : ℤ)+(1:ℝ) := by
  unfold interpolate
  rcases a with rfl|rfl
  · rw [min_eq_left (by omega)]
    push_cast
    constructor <;> nlinarith
  · rw [min_eq_right (by omega)]
    push_cast
    constructor <;> nlinarith

def Inside (e : Segment) (z : ℝ × ℝ) : Prop :=
  ((cell e).1 : ℝ) < z.1 ∧ z.1 < ((cell e).1 : ℝ)+1 ∧
  ((cell e).2 : ℝ) < z.2 ∧ z.2 < ((cell e).2 : ℝ)+1

theorem position (a : Diagonal w h e) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    castPt e.1 = tracePt e t ∨ castPt e.2 = tracePt e t ∨ Inside e (tracePt e t) := by
  rcases eq_or_lt_of_le ht.1 with k|k
  · left; simp [← k,castPt,tracePt,interpolate]
  rcases eq_or_lt_of_le ht.2 with u|u
  · right; left; simp [u,castPt,tracePt,interpolate]
  have a1 := interior a.2.2.1 k u
  exact .inr (.inr ⟨a1.1,a1.2,interior a.2.2.2.1 k u⟩)

theorem noInteger (e : Segment) (p : Point) : ¬Inside e (castPt p) := by
  rintro ⟨a,b,_⟩
  change ((cell e).1:ℝ)<p.1 at a
  change (p.1:ℝ)<((cell e).1:ℝ)+1 at b
  have c : (cell e).1 < p.1 := by exact_mod_cast a
  have d : p.1 < (cell e).1+1 := by exact_mod_cast b
  omega

theorem sameFloor {i j : ℤ} {z : ℝ} (u : (i:ℝ)<z) (v : z<(i:ℝ)+1)
    (a : (j:ℝ)<z) (b : z<(j:ℝ)+1) : i=j := by
  have c : i < j+1 := by exact_mod_cast u.trans b
  have d : j < i+1 := by exact_mod_cast a.trans v
  omega

theorem insideCell {z : ℝ × ℝ} (a : Inside e z) (b : Inside d z) : cell e=cell d :=
  Prod.ext (sameFloor a.1 a.2.1 b.1 b.2.1)
    (sameFloor a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2)

theorem touches (a : Diagonal w h e) (b : Diagonal w h d) :
    touch e d ↔ (e.1=d.1 ∨ e.1=d.2 ∨ e.2=d.1 ∨ e.2=d.2) ∨ cell e=cell d := by
  constructor
  · rintro ⟨t,ht,z,hz,eq⟩
    have h := position a ht
    rw [eq] at h
    have cc : ∀ x y, castPt x=castPt y → x=y := by
      intro x y
      simp [castPt,Prod.ext_iff]
    rcases h with h|h|h <;> rcases position b hz with v|v|v
    · exact .inl (.inl (cc _ _ (h.trans v.symm)))
    · exact .inl (.inr (.inl (cc _ _ (h.trans v.symm))))
    · exact (noInteger d _ (h.symm ▸ v)).elim
    · exact .inl (.inr (.inr (.inl (cc _ _ (h.trans v.symm)))))
    · exact .inl (.inr (.inr (.inr (cc _ _ (h.trans v.symm)))))
    · exact (noInteger d _ (h.symm ▸ v)).elim
    · exact (noInteger e _ (v.symm ▸ h)).elim
    · exact (noInteger e _ (v.symm ▸ h)).elim
    · exact .inr (insideCell h v)
  · have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
    have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
    have h2 : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
    rintro (h|h)
    · rcases h with h|h|h|h
      · exact ⟨0,h0,0,h0,by simp [tracePt,interpolate,h]⟩
      · exact ⟨0,h0,1,h1,by simp [tracePt,interpolate,h]⟩
      · exact ⟨1,h1,0,h0,by simp [tracePt,interpolate,h]⟩
      · exact ⟨1,h1,1,h1,by simp [tracePt,interpolate,h]⟩
    exact ⟨1/2,h2,1/2,h2,by rw [middle a,middle b,h]⟩


theorem identical (w h : ℤ) (S : Finset Segment) :
    Packing (2*w-1) (2*h-1) S ↔ Selection w h S := by
  unfold Packing
  rw [sub_add_cancel,sub_add_cancel]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun e he d hd h => b e he d hd ((touches (a _ he) (a _ hd)).mpr (.inl h)),
      fun e he d hd h => b e he d hd ((touches (a _ he) (a _ hd)).mpr (.inr h))⟩
  · intro a
    refine ⟨a.unit,?_⟩
    intro e he d hd h
    exact ((touches (a.unit _ he) (a.unit _ hd)).mp h).elim
      (a.ends _ he _ hd) (a.cells _ he _ hd)

def D (W H n : ℤ) : Prop :=
  (∀ S, Packing W H S → (S.card : ℤ) ≤ n) ∧
  ∃ S, Packing W H S ∧ (S.card : ℤ)=n

theorem conjecture (W H : ℤ) (hw : 0 < W) (hh : W ≤ H)
    (ow : W%2=1) (oh : H%2=1) :
    let w := (W+1)/2
    let h := (H+1)/2
    D W H (T w h) ∧
      ∃ S, Packing W H S ∧ Braided w h (w-bonus w h) S ∧ (S.card : ℤ) = T w h := by
  intro w h
  obtain ⟨u,S,b,c⟩ := optimum (w:=w) (h:=h) (by unfold w; omega) (by unfold h w; omega)
  have z : ∀ E, Packing W H E ↔ Selection w h E := by
    intro E
    have q := identical w h E
    rw [show 2*w-1=W by unfold w; omega,show 2*h-1=H by unfold h; omega] at q
    exact q
  have p := (z S).mpr b.1
  exact ⟨⟨fun E e => u E ((z E).mp e),S,p,c⟩,S,p,b,c⟩

end
end OddGrids
