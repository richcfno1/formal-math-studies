import Resolution

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable (ε : ι → ℝ) (R : ℝ)

def controls := ∀ u : Signal, u.natDegree < d →
  (∀ i ∈ S, small (J i) u (ε i)) → bounded u R

def certificate := ∀ T ⊆ S, controls J d T ε R ∨ controls J d (S \ T) ε R

def resolution := ∀ (p q : Signal) (y : ι → Reading), p.natDegree < d → q.natDegree < d →
  (∀ i ∈ S, close (J i) p (y i) (ε i)) → (∀ i ∈ S, close (J i) q (y i) (ε i)) →
    bounded (p-q) (2*R) ∨ bounded (p+q) (2*R)

theorem resolve (h : certificate J d S ε R) : resolution J d S ε R := by
  intro p q y hp hq ha hb
  let T := S.filter fun i => small (J i) (half (p-q)) (ε i)
  rcases h T (Finset.filter_subset ..) with ht|ht
  · exact .inl ((half_bound ..).mp (ht _ ((half_degree _).trans_lt
      ((natDegree_sub_le ..).trans_lt (max_lt hp hq))) fun _ hi => (Finset.mem_filter.mp hi).2))
  right
  apply (half_bound ..).mp
  apply ht _ ((half_degree _).trans_lt ((natDegree_add_le ..).trans_lt (max_lt hp hq)))
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact (shared_ball (ha i hi) (hb i hi)).resolve_left fun e => hn (Finset.mem_filter.mpr ⟨hi,e⟩)

theorem force (h : resolution J d S ε R) : certificate J d S ε R := by
  intro T _
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := hh
  unfold controls at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨u,hu,ha,hn⟩ := h₁
  obtain ⟨v,hv,hb,hm⟩ := h₂
  let y : ι → Reading := fun i => if i ∈ T then display v else display u
  have hh (i) (hi : i ∈ S) : close (J i) (u+v) (y i) (ε i) ∧
      close (J i) (v-u) (y i) (ε i) := by
    by_cases e : i ∈ T
    · simpa only [y,e,↓reduceIte] using first_ball (ha i e) v
    simpa only [y,e,↓reduceIte] using second_ball (hb i (Finset.mem_sdiff.mpr ⟨hi,e⟩)) u
  have he := h (u+v) (v-u) y
    ((natDegree_add_le ..).trans_lt (max_lt hu hv))
    ((natDegree_sub_le ..).trans_lt (max_lt hv hu))
    (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  rw [← half_bound,← half_bound,show u+v-(v-u)=u+u by abel,show u+v+(v-u)=v+v by abel,
    undo,undo] at he
  exact he.elim hn hm

theorem diameter : resolution J d S ε R ↔ certificate J d S ε R :=
  ⟨force J d S ε R,resolve J d S ε R⟩

end Herald
