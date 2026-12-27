import Realize

noncomputable section
namespace Lump
open Finset

abbrev Probe := ℝ × ℝ
def valid (R : ℝ → ℝ → Prop) (x : Probe) := Can R x.1 x.2

def U (x : Probe) := (1+x.1*x.2)/2
def V (x : Probe) := (1+x.1)*(1-x.2)/4
def minor (x y : Probe) := U x * V y - V x * U y
def area (x y z : Probe) := minor x y + minor y z + minor z x
def readAt (x : Probe) (a b c : ℝ) := sample a b c x.1 x.2

def Three (R : ℝ → ℝ → Prop) :=
  ∃ (x y z : Probe) (u v w : ℝ), valid R x ∧ valid R y ∧ valid R z ∧
    ∀ a b c, a = u*readAt x a b c + v*readAt y a b c + w*readAt z a b c

theorem affine (x : Probe) (a b c : ℝ) :
    readAt x a b c = a + U x*(b-a) + V x*(c-a) := by
  unfold readAt sample U V
  ring

theorem witness_probe {R : ℝ → ℝ → Prop} (h : Separates R) (a b c : ℝ) (ha : a ≠ 0) :
    ∃ z, valid R z ∧ readAt z a b c ≠ 0 := by
  by_contra! hn
  exact ha (h a b c fun s t hs => hn (s,t) hs)

theorem triangle {R : ℝ → ℝ → Prop} (h : Separates R) {x y : Probe}
    (hx : valid R x) (hy : valid R y) (hn : minor x y ≠ 0) : Three R := by
  obtain ⟨z,hz,hv⟩ := witness_probe h _ (minor x y+V x-V y) (minor x y+U y-U x) hn
  have hd : area x y z ≠ 0 := by
    convert hv using 2
    rw [affine]
    unfold area minor
    ring
  refine ⟨x,y,z,minor y z/area x y z,minor z x/area x y z,minor x y/area x y z,
    hx,hy,hz,?_⟩
  intro a b c
  simp only [affine]
  field_simp
  unfold area minor
  ring

theorem compression {R : ℝ → ℝ → Prop} (h : Separates R) : Three R := by
  obtain ⟨x,hx,_⟩ := witness_probe h 1 1 1 one_ne_zero
  by_cases det : ∃ y, valid R y ∧ minor x y ≠ 0
  · obtain ⟨y,hy,hn⟩ := det
    exact triangle h hx hy hn
  push Not at det
  unfold minor at det
  by_cases hu : U x = 0
  · by_cases hv : V x = 0
    · refine ⟨x,x,x,1,0,0,hx,hx,hx,?_⟩
      intro a b c
      simp [affine, hu, hv]
    obtain ⟨z,hz,hn⟩ := witness_probe h _ (V x) (V x-1) hv
    have hd : V x - V z ≠ 0 := by rw [affine] at hn; convert hn using 2; ring
    refine ⟨x,z,x,-V z/(V x-V z),V x/(V x-V z),0,hx,hz,hx,?_⟩
    intro a b c
    simp only [affine]
    field_simp
    linear_combination (b-a) * det z hz
  obtain ⟨z,hz,hn⟩ := witness_probe h _ (U x-1) (U x) hu
  have hd : U x - U z ≠ 0 := by rw [affine] at hn; convert hn using 2; ring
  refine ⟨x,z,x,-U z/(U x-U z),U x/(U x-U z),0,hx,hz,hx,?_⟩
  intro a b c
  simp only [affine]
  field_simp
  linear_combination (a-c) * det z hz

theorem compressed_iff (R : ℝ → ℝ → Prop) : Separates R ↔ Three R := by
  refine ⟨compression, ?_⟩
  rintro ⟨x,y,z,u,v,w,hx,hy,hz,h⟩ a b c hn
  simpa only [readAt, hn _ _ hx, hn _ _ hy, hn _ _ hz, mul_zero, add_zero] using h a b c

theorem bounded_iff (R : ℝ → ℝ → Prop) : Separates R ↔ ∃ L, 0 ≤ L ∧ Stable R L := by
  constructor
  · intro h
    obtain ⟨x,y,z,u,v,w,hx,hy,hz,hp⟩ := compression h
    have hl : 0 ≤ |u|+|v|+|w| := by positivity
    refine ⟨_,hl,(stability R hl).mpr ?_⟩
    intro a b c e _ he
    calc
      |a| = |u*readAt x a b c+v*readAt y a b c+w*readAt z a b c| := congrArg abs (hp _ _ _)
      _ ≤ _ := by
        apply le_trans (abs_add_le _ _)
        apply le_trans (add_le_add_left (abs_add_le _ _) _)
        rw [abs_mul, abs_mul, abs_mul, add_mul, add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (he _ _ hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (he _ _ hy) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (he _ _ hz) (abs_nonneg _))
  · rintro ⟨L,hL,h⟩ a b c e
    have he := (stability R hL).mp h a b c 0 le_rfl fun s t hs => by rw [e s t hs,abs_zero]
    simpa using he

end Lump
