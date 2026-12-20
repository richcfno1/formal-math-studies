import Error
namespace Curved
noncomputable section
open Filter Asymptotics

/-- The image uses positive indices.  No constraint is imposed on the spacings
of the indices used to witness membership. -/
def Hit (a : ℕ → ℕ) (x : ℕ) := ∃ n : ℕ, 1≤n ∧ a n=x

def Contains (a : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ x d : ℕ, 0<d ∧ ∀ i : ℕ, i<k → Hit a (x+i*d)

def Long (a : ℕ → ℕ) := ∀ k : ℕ, 3≤k → Contains a k

def Inputs (g : ℝ → ℝ) (a : ℕ → ℕ) : Prop :=
  Twice g ∧ Slow g ∧ StrictMonoOn a (Set.Ici 1) ∧ (∀ n, 1≤n → 0<a n) ∧
    (∀ᶠ n in atTop, 0<speed g n) ∧ error g a =O[atTop] speed g

def question11 : Prop := ∀ (g : ℝ → ℝ) (a : ℕ → ℕ), Inputs g a → Long a

theorem against {a : ℕ → ℕ} (ha : ∀ n, Net (a n)) {k : ℕ} (hk : 3≤k) :
    ¬Contains a k := by
  rintro ⟨x,d,hd,h⟩
  obtain ⟨i,_,hi⟩ := h 0 (by omega)
  obtain ⟨j,_,hj⟩ := h 1 (by omega)
  obtain ⟨l,_,hl⟩ := h 2 (by omega)
  have t := thin (ha i) (ha j) (ha l) (by rw [hi,hj,hl];ring)
  simp only [zero_mul,add_zero,one_mul] at hi hj
  omega

theorem family {p : ℝ} (hp : 1<p) (hl : p<2) {k N : ℕ}
    (hk : 0<k) (he : p ≤ (p-1)*k) (hN : start k ≤ N) :
    Inputs (curve p N) (path p N) ∧
    (∀ n : ℕ, curve p N n < path p N n) ∧
    (∀ ε : ℝ, 0<ε → error (curve p N) (path p N) =o[atTop] (fun n : ℕ => (n:ℝ)^ε)) ∧
    error (curve p N) (path p N) =o[atTop] speed (curve p N) ∧
    (∀ j : ℕ, 3≤j → ¬Contains (path p N) j) := by
  exact ⟨⟨smooth p N,decay hp hl N,(rising hp hk he hN).strictMonoOn _,
    fun n _ => positive p N n,speedPos hp N,(tiny hp N).isBigO⟩,fits p N,
    fun _ h => littlePowers hp N h,tiny hp N,fun _ h => against (inNet p N) h⟩

theorem allPowers {p : ℝ} (hp : 1<p) (hl : p<2) :
    ∀ᶠ N in atTop, Inputs (curve p N) (path p N) ∧ ¬Contains (path p N) 3 := by
  obtain ⟨k,hk,he⟩ := chooseExponent (show 0<p by linarith) (show 0<p-1 by linarith)
  filter_upwards [eventually_ge_atTop (start k)] with N hn
  have h := family hp hl hk he hn
  exact ⟨h.1,h.2.2.2.2 3 le_rfl⟩

theorem counterexample :
    Inputs (curve (3/2) (start 3)) (path (3/2) (start 3)) ∧
      ¬ Contains (path (3/2) (start 3)) 3 := by
  have h := family (p:=3/2) (k:=3) (N:=start 3) (by norm_num) (by norm_num)
    (by decide) (by norm_num) le_rfl
  exact ⟨h.1,h.2.2.2.2 3 le_rfl⟩

theorem refutation : ¬question11 := by
  intro h
  exact counterexample.2 (h _ _ counterexample.1 3 le_rfl)

end
end Curved
