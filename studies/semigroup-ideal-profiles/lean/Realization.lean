import Families

namespace IdealWidth
open Finset
open scoped Classical

variable {d h r q : ℕ} {S I J : Set ℕ} {k : Vec (Fin d)}

def forget (z : Vec (Option (Fin d))) := expand (fun i => z (some i))

theorem forget_coords (z : Vec (Option (Fin d))) :
    coords d (forget z) = fun i => z (some i) := expand_exact _

theorem decompose_weight (z : Vec (Option (Fin d))) :
    wt z = z none + wt (coords d (forget z)) := by
  rw [forget_coords]
  simp [wt,Fintype.sum_option]

theorem forget_inj {z w : Vec (Option (Fin d))}
    (he : wt z = wt w) (ht : forget z = forget w) : z = w := by
  have hc := congrArg (coords d) ht
  rw [decompose_weight,decompose_weight w,ht] at he
  rw [forget_coords,forget_coords] at hc
  funext i
  cases i with
  | none => omega
  | some i => exact congrFun hc i

theorem realize (hs : Numerical d S) (K : Finset (Vec (Option (Fin d))))
    (hr : ∀ z ∈ K, wt z = r) (hh : ∀ z ∈ K, z none ≤ h)
    (hv : ∀ z ∈ K, Normal S (forget z)) :
    Attains S h K.card := by
  refine ⟨K.image forget,⟨?_,tagging.mpr ?_⟩,?_⟩
  · intro I hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact hv z hz
  · let t := fun I => r - wt (coords d I)
    have he (z : Vec (Option (Fin d))) (hz : z ∈ K) : t (forget z) = z none := by
      have := (decompose_weight z).symm.trans (hr z hz)
      unfold t
      omega
    refine ⟨t,?_,?_⟩
    · intro I hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      rw [he z hz]
      exact hh z hz
    · intro I hi J hj hsub
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      have hu := closed hs (hv z hz)
      have hv' := closed hs (hv w hw)
      have hle := (inclusion hu hv').mp hsub.1
      have hlt : wt (coords d (forget w)) < wt (coords d (forget z)) := by
        refine lt_of_le_of_ne (wt_le hle) ?_
        intro hx
        exact hsub.2 ((inclusion hv' hu).mpr (wt_equal hle hx).ge)
      have hz' := (decompose_weight z).symm.trans (hr z hz)
      unfold t
      omega
  · exact card_image_iff.mpr (fun z hz w hw => forget_inj ((hr _ hz).trans (hr _ hw).symm))

theorem realize_layer (hs : Numerical d S) (k : Vec (Fin d)) (h : ℕ)
    (hv : ∀ x ≤ k, Normal S (expand x)) : Attains S h (profile h k) := by
  unfold profile centre
  refine realize hs _ (fun _ hz => (layer_iff.mp hz).2)
    (fun _ hz => (layer_iff.mp hz).1 none) ?_
  exact fun _ hz => hv _ (fun i => (layer_iff.mp hz).1 (some i))

theorem ordinary_attains (hq : 0 < q) (hr : r ≤ d) (h : ℕ) :
    Attains (ordinary d q r) h (profile h (stair d q r)) :=
  realize_layer (ordinary_numerical hq d r) _ h (fun _ hx => full_box hq hr hx)

theorem monotone {T : Set ℕ} (hst : S ⊆ T) (ht : Numerical d T)
    (hc : ∀ x ≤ coords d T, Normal T (expand x)) (h : ℕ) :
    Attains S h (profile h (coords d T)) := by
  obtain ⟨A,⟨ha,hr⟩,he⟩ := realize_layer ht _ h hc
  exact ⟨A,⟨fun I hi => ⟨(ha I hi).1,fun a h₁ b h₂ => (ha I hi).2 a h₁ b (hst h₂)⟩,hr⟩,he⟩

end IdealWidth
