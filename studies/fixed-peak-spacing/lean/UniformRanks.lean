import UniformVolume
import Mathlib.Data.Finset.Sort

namespace Peak
open scoped Classical
noncomputable section

theorem peaks_map_mono {g : ℕ → ℝ} (hg : StrictMono g) (x y : ℕ) (l : List ℕ) :
    peaks (g x) (l.map g) (g y) = peaks x l y := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [peaks,hg.lt_iff_lt]
    | cons b t =>
      simp only [List.map,peaks,hg.lt_iff_lt]
      rw [← List.map_cons,ih]

theorem noTies_nodup {x : ℝ} {l : List ℝ} (hd : l.Nodup)
    (h : x ∉ l) (hx : x ≠ 1) (hu : ∀ t ∈ l, t < 1) : noTies x l 1 := by
  induction l generalizing x with
  | nil => exact hx
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    exact ⟨fun e => h (by simp [e]),ih ht ha (hu a (by simp)).ne
      (fun y hy => hu y (by simp [hy]))⟩

theorem noTies_ends {l : List ℝ} (hd : l.Nodup) (le : 0 < l.length)
    (hu : ∀ t ∈ l, t < 1) : noTies 1 l 1 := by
  cases l with
  | nil => simp at le
  | cons a t =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have h := (hu a (by simp)).ne
    exact ⟨h.symm,noTies_nodup ht ha h (fun y hy => hu y (by simp [hy]))⟩

variable {n : ℕ}

theorem rank_embedding {x : Fin n → ℝ} (hx : Function.Injective x) (hu : ∀ i, x i < 1) :
    ∃ (π : Equiv.Perm (Fin n)) (g : ℕ → ℝ),
      StrictMono g ∧ g n = 1 ∧ ∀ i, g (π i).val = x i := by
  let S := Finset.univ.image x
  have size : S.card = n := by simp [S,Finset.card_image_of_injective _ hx]
  let e := S.orderIsoOfFin size
  let f : Fin n → S := fun i => ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ eq => hx (congrArg Subtype.val eq),by simp [size]⟩
  let π := (Equiv.ofBijective f bij).trans e.symm.toEquiv
  let g (k : ℕ) : ℝ := if h : k < n then (e ⟨k,h⟩).val else 1 + ((k-n : ℕ) : ℝ)
  have agree (i : Fin n) : g (π i).val = x i := by
    simp only [g,dite_eq_left (π i).isLt, Fin.eta]
    change (e (e.symm (f i))).val = x i
    rw [OrderIso.apply_symm_apply]
  refine ⟨π,g,?_,by simp [g],agree⟩
  intro i j h
  by_cases hj : j < n
  · rw [show g i = _ from dite_eq_left (h.trans hj), show g j = _ from dite_eq_left hj]
    exact e.strictMono (show (⟨i,h.trans hj⟩ : Fin n) < ⟨j,hj⟩ from h)
  · rw [show g j = _ from dite_eq_right hj]
    by_cases hi : i < n
    · obtain ⟨a,eq⟩ := π.surjective ⟨i,hi⟩
      have lt := agree a
      rw [eq] at lt
      change g i = x a at lt
      rw [lt]
      exact (hu a).trans_le (le_add_of_nonneg_right (by positivity))
    · rw [show g i = _ from dite_eq_right hi]
      exact add_lt_add_right (by exact_mod_cast (show i-n < j-n by omega)) _

theorem indicator_ranked (hn : 0 < n) (p : List Bool) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hu : ∀ i, x i < 1)
    (π : Equiv.Perm (Fin n)) (g : ℕ → ℝ) (hg : StrictMono g)
    (endpt : g n = 1) (agree : ∀ i, g (π i).val = x i) :
    indicator p 1 1 (List.ofFn x) = if patternOf π = p then 1 else 0 := by
  have nt := noTies_ends (List.nodup_ofFn.mpr hx) (by simpa using hn) (by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hu i)
  have pat := peaks_map_mono hg n n (List.ofFn fun i => (π i).val)
  simp only [endpt,List.map_ofFn,Function.comp_def,agree] at pat
  by_cases h : patternOf π = p
  · rw [ite_eq_left h,indicator,ite_eq_left ⟨nt,pat.trans h⟩]
  · rw [ite_eq_right h,indicator,ite_eq_right (fun e => h (pat.symm.trans e.2))]

end
end Peak
