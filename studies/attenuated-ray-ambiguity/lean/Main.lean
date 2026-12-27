import Rectangles

namespace RayMask

variable {S : Mask} {p : Plan} {N : ℕ}

theorem pixel_ambiguity (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hl : Positive p.flatten) (n : ℕ) (y : ℤ) :
    (∃ F G, On S F ∧ On S G ∧ Agree N p F G ∧ F n y ≠ G n y) ↔
      (n,y) ∈ zone S p.flatten := by
  constructor
  · rintro ⟨F,G,hf,hg,he,hn⟩
    exact ghost_on ((same_data hp ht hs hf hg).mp he) _ _ (sub_ne_zero.mpr hn)
  · intro h
    obtain ⟨F,hF,hx⟩ := simultaneous S hl
    have hf := ((ghosts_iff hp ht hs).mp hF).1
    have hz : On S 0 := by simp [On]
    refine ⟨F,0,hf,hz,?_,(hx n y).mpr h⟩
    rwa [same_data hp ht hs hf hz,sub_zero]

/-- Deleting an arbitrary collection of sites from a valid outer mask
leaves the original ambiguity space unchanged exactly off the zone. -/
theorem harmless_holes (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hl : Positive p.flatten) (T : Mask) (hT : T ⊆ S) :
    (∀ F, (On T F ∧ Hidden N p F) ↔ F ∈ ghosts S p.flatten) ↔ zone S p.flatten ⊆ T := by
  constructor
  · intro h
    obtain ⟨F,hF,hx⟩ := simultaneous S hl
    rintro ⟨n,y⟩ hy
    exact ((h F).mpr hF).1 n y ((hx n y).mpr hy)
  · intro h F
    constructor
    · rintro ⟨hf,he⟩
      exact (ghosts_iff hp ht hs).mpr ⟨fun n y hn => hT (hf n y hn),he⟩
    · intro hf
      exact ⟨fun n y hn => h (ghost_on hf n y hn),((ghosts_iff hp ht hs).mp hf).2⟩

theorem rectangular_design (T W : ℕ) (H : List Plan) (hh : ∀ p ∈ H, Good p) (m e f : ℕ) :
    (∃ L : List Probe, L.length = m ∧
      (∀ P ∈ L, BoundedMask (box T 0 W) (H.length * 2^(m-1)) P) ∧
      ∀ p ∈ H, Corrects (T-1) (box T 0 W) p L e f) ↔
      ∀ p ∈ H, (T-p.flatten.length) * (W-excursion p.flatten) ≤ m-(e+2*f) := by
  rw [design _ _ H (time_box T 0 W) (fun q h => ⟨hh q h,solid_box T 0 W q.flatten⟩)]
  simp_rw [← dimension,rectangle]

def mixed : Plan := [[(1,1),(1,1)],[(1,2)],[(-1,1)]]

theorem mixed_capacity :
    Good mixed ∧ Module.finrank ℚ (ghosts (box 6 0 ((9:ℕ):ℤ)) mixed.flatten) = 10 := by
  constructor
  · simp [Good,Active,Separate,mixed]
  · rw [rectangle 6 9]
    decide

def splitMask : Mask := {(0,0),(2,0)}
def gapImage (n : ℕ) (y : ℤ) : ℚ :=
  if y = 0 then if n = 0 then 1 else if n = 2 then -4 else 0 else 0

theorem missing_middle :
    core splitMask [(0,2)] = ∅ ∧ On splitMask gapImage ∧
      Hidden 2 [[(0,2)]] gapImage ∧ gapImage ≠ 0 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n y h
    simp only [gapImage] at h
    split_ifs at h <;> simp_all [splitMask]
  · simp only [Hidden,List.forall_mem_singleton,Silent,scan,sub_zero,and_true]
    intro y
    by_cases h : y = 0 <;> norm_num [gapImage,h]
  · intro he
    have : gapImage 0 0 = 0 := congrFun (congrFun he 0) 0
    contradiction

end RayMask
