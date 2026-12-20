import Quadratic

noncomputable section
namespace Para

def floorTable (n : ℕ) := n*577/408
def test (i j : ℕ) := floorTable (i+j) = floorTable i + floorTable j

instance : DecidableRel test := fun i j => inferInstanceAs
  (Decidable (floorTable (i+j) = floorTable i + floorTable j))

theorem floor_exact {n : ℕ} (hn : n ≤ 60) :
    ⌊(n:ℝ)*root⌋ = floorTable n := by
  by_cases h0 : n=0
  · simp [h0,floorTable]
  have hh : 0 < n := by omega
  have hr : (239:ℝ)/169 < root := by nlinarith [root_sq,root_lower]
  have hs : root < 577/408 := by nlinarith [root_sq]
  have hl : (n:ℝ) ≤ 60 := by exact_mod_cast hn
  have he := rotation_gap hh
  have h1 : (1:ℝ)/240 ≤ 1-z root n := by
    have a : 0 ≤ 1-z root n := sub_nonneg.mpr (z_bounds root n).2.le
    nlinarith only [he,mul_le_mul_of_nonneg_right hl a]
  have e : ⌊(n:ℝ)*root⌋ = ⌊(n:ℝ)*577/408⌋ := by
    symm
    apply Int.floor_eq_iff.mpr
    have g := Int.floor_add_fract ((n:ℝ)*root)
    change _ + z root n = _ at g
    have h2 : 0 < (n:ℝ) := by positivity
    constructor
    · linarith only [Int.floor_le ((n:ℝ)*root),mul_lt_mul_of_pos_left hs h2]
    · linarith only [g,h1,hl,mul_lt_mul_of_pos_left hr h2]
  rw [e,Int.floor_eq_iff]
  have ha : floorTable n*408 ≤ n*577 := by unfold floorTable;omega
  have hb : n*577 < (floorTable n+1)*408 := by unfold floorTable;omega
  have hc : (floorTable n:ℝ)*408 ≤ n*577 := by exact_mod_cast ha
  have hd : (n:ℝ)*577 < ((floorTable n:ℝ)+1)*408 := by exact_mod_cast hb
  push_cast
  constructor <;> linarith

theorem test_correct {i j : ℕ} (hi : i ≤ 30) (hj : j ≤ 30) :
    link root i j ↔ test i j := by
  have e : (↑(i+j:ℕ):ℝ)*root = z root i + z root j +
      ↑(⌊(i:ℝ)*root⌋ + ⌊(j:ℝ)*root⌋) := by
    unfold z Int.fract
    push_cast
    ring
  have d : ⌊(↑(i+j:ℕ):ℝ)*root⌋ = selector root i j +
      (⌊(i:ℝ)*root⌋ + ⌊(j:ℝ)*root⌋) := by rw [e,Int.floor_add_intCast];rfl
  rw [floor_exact (by omega : i+j ≤ 60),floor_exact (by omega : i ≤ 60),
    floor_exact (by omega : j ≤ 60)] at d
  unfold test link
  omega

def sample (i : ℕ) := ([1,3,5,4,2,8,10,6,9,13,15,11,16,17,20,7,18,29,22,12,14] : List ℕ).getD i 0

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
theorem checked_table : ∀ i : Fin 21, 0 < sample i ∧ sample i ≤ 30 ∧
    (0 < i.val →
      test (sample (i.val-2)) (sample i) ∧
      (∀ j : Fin 21, j.val < i.val → sample j ≠ sample i) ∧
      (∀ v : Fin 31, 0 < v.val → v.val < sample i → test (sample (i.val-2)) v.val →
        ∃ j : Fin 21, j.val < i.val ∧ sample j = v.val)) := by
  decide +kernel

theorem printed {r : ℕ → ℕ} (hr : Run (link root) r) {i : ℕ} (hi : i ≤ 20) :
    r i = sample i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i=0
    · subst i
      exact hr.start
    have hp : 0 < i := by omega
    obtain ⟨hu,hb,hf⟩ := checked_table ⟨i,by omega⟩
    obtain ⟨a,b,c⟩ := hf hp
    have he : r (i-2) = sample (i-2) := ih _ (by omega) (by omega)
    have hk : sample (i-2) ≤ 30 := (checked_table ⟨i-2,by omega⟩).2.1
    apply le_antisymm
    · apply hr.least hp hu
      · rw [he]
        exact (test_correct hk hb).mpr a
      · intro j hj
        rw [ih j hj (by omega)]
        exact b ⟨j,by omega⟩ hj
    · by_contra! hl
      change sample i ≤ 30 at hb
      have ha := hr.edge hp
      rw [he] at ha
      obtain ⟨j,hj,e⟩ := c ⟨r i,by omega⟩ (hr.pos _) hl ((test_correct hk (by omega)).mp ha)
      have hd : j.val < i := hj
      have he' := ih j.val hd (by omega)
      exact (Nat.ne_of_lt hd) (hr.injective (he'.trans e))

end Para
