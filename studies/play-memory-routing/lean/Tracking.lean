import Earliest
import NearOptimal

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Clock
variable {x y z a : ℝ} {u v w : List ℝ} {c : Slot} {cs ds : List Slot}

/-- The command actually sent in a slot, including idle holds at the end. -/
def drive (x : ℝ) (w : List ℝ) : List Slot → List ℝ
  | [] => []
  | b::bs => match w with
    | [] => x :: drive x [] bs
    | a::u => if advance b x a = a then a :: drive a u bs
              else advance b x a :: drive (advance b x a) (a::u) bs

theorem legal : Legal x cs (drive x w cs) := by
  induction cs generalizing x w with
  | nil => exact .stop
  | cons c cs ih =>
    cases w with
    | nil => exact .move (holds c x) ih
    | cons z w =>
      rw [drive]
      split
      · rename_i h
        exact .move (complete_iff.mp h) ih
      exact .move (legal_step c x z) ih

theorem causal (x : ℝ) (w : List ℝ) (cs ds : List Slot) :
    (drive x w (cs ++ ds)).take cs.length = drive x w cs := by
  induction cs generalizing x w with
  | nil => simp [drive]
  | cons c cs ih =>
    cases w with
    | nil => simp [drive,ih]
    | cons z w =>
      rw [List.cons_append,List.length_cons,drive,drive]
      split <;> simp [ih]

theorem tracks {R : Bank ι} {p : ι → ℝ} (h : Pack x w cs) (hp : R.seated x p) :
    R.run p (drive x w cs) = R.run p w ∧ travel x (drive x w cs) = travel x w := by
  induction cs generalizing x w p with
  | nil => rw [unused h]; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases w with
    | nil =>
      have he := ih (w := []) .done hp
      rw [drive,R.cons,R.resting hp,travel_cons]
      simpa using he
    | cons z w =>
      rw [earliest] at h
      rw [drive]
      split
      · rename_i he
        rw [ite_eq_left he] at h
        obtain ⟨h₁,h₂⟩ := ih h (R.seat p z)
        rw [R.cons,h₁,R.cons,travel_cons,h₂,travel_cons]
        exact ⟨rfl,rfl⟩
      · rename_i he
        rw [ite_eq_right he] at h
        obtain ⟨h₁,h₂⟩ := ih h (R.seat p _)
        have ht := between c x z
        rw [R.cons,h₁,R.cons,R.interpolate hp ht,R.cons,travel_cons,h₂,
          travel_cons,travel_cons]
        refine ⟨rfl,?_⟩
        rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb),
            abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
          ring
        rw [abs_of_nonpos (sub_nonpos.mpr hb),abs_of_nonpos (sub_nonpos.mpr ha),
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
        ring

theorem script (h : Pack x w cs) (hx : x ∈ Set.Icc y a)
    (hw : ∀ z ∈ w, z ∈ Set.Icc y a) : ∀ z ∈ drive x w cs, z ∈ Set.Icc y a := by
  induction cs generalizing x w with
  | nil => simp [drive]
  | cons c cs ih =>
    cases w with
    | nil =>
      rw [drive,List.forall_mem_cons]
      exact ⟨hx,ih .done hx hw⟩
    | cons z w =>
      rw [drive]
      rw [earliest] at h
      have hz := hw z (by simp)
      split
      · rename_i he
        rw [ite_eq_left he] at h
        rw [List.forall_mem_cons]
        exact ⟨hz, ih h hz (fun b hb => hw b (by simp [hb]))⟩
      · rename_i he
        rw [ite_eq_right he] at h
        have ha : advance c x z ∈ Set.Icc y a := by
          rw [Set.mem_Icc] at hx hz ⊢
          rcases between c x z with ht|ht <;> constructor <;> linarith
        rw [List.forall_mem_cons]
        exact ⟨ha,ih h ha hw⟩

end Clock
end Memory
