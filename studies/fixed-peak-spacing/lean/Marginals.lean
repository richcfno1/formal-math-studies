import Weights
namespace Peak
noncomputable section

def marginal (L : List ℕ) (d : ℕ) (y x : ℝ) := tailWeight L x * K d x y
theorem margCont (L : List ℕ) (d : ℕ) (y : ℝ) : Continuous (marginal L d y) :=
  (weightCont L).mul (K_comp d continuous_id continuous_const)
theorem margNN (L : List ℕ) (d : ℕ) {y : ℝ} (hy : y ∈ U) (x : ℝ) (hx : x ∈ U) :
    0 ≤ marginal L d y x := mul_nonneg (tailNN L hx) (K_nonneg d hx.1 hy.1)

variable {a c : ℕ} {y : ℝ}

theorem incX (ha : 3 ≤ a) (hy : y ∈ U) : Up (fun x => K a x y) id :=
  upOf ((K_inc_x ha hy.1).mono (fun _ h => h.1)) (fun _ h => h.1)

theorem lowerCompare (ha : 3 ≤ a) (hc : a ≤ c) (L : List ℕ) (hy : y ∈ U) :
    Up (marginal (c::L) a y) (lowerWeight a) := by
  have hf : ∀ x ∈ V, 0 ≤ tailWeight (c::L) x := fun _ h => tailNN _ (V.U h)
  have hx : ∀ x ∈ V, 0 ≤ K a x y := fun _ h => K_nonneg a h.1.le hy.1
  by_cases eq : a=3
  · have l := tailUp (c:=c) L (fun _ h => incX (ha.trans hc) h)
    have i : ∀ x ∈ V, 0 ≤ id x := fun _ h => h.1.le
    have v := Up.mul l (incX ha hy) hf i hx i
    unfold marginal
    rw [show lowerWeight a=(fun x => id x*id x) by funext x; simp [lowerWeight,eq,sq]]
    exact v
  have l := tailUp (c:=c) L (fun _ h => incPower ha hc h)
  have i : ∀ x ∈ V, 0 ≤ (1+x)^(a-1) := fun _ h => pow_nonneg (add_nonneg zero_le_one h.1.le) _
  have v := Up.mul l (incPower ha le_rfl hy) hf i hx i
  rw [show lowerWeight a=(fun x => (1+x)^(a-1)*(1+x)^(a-1)) by
    funext x; simp [lowerWeight,eq,two_mul,pow_add]]
  exact v

theorem upperCompare (ha : 3 ≤ a) (hc : 3 ≤ c) (hc' : c ≤ a+2)
    (L : List ℕ) (hy : y ∈ U) :
    Up (fun x => x^(2*a-1)) (marginal (c::L) (a+1) y) := by
  have l := tailDown (c:=c) L (fun _ h => decPower hc (show c-2 ≤ a by omega) h)
  rw [show (fun x : ℝ => x^(2*a-1))=(fun x => x^a*x^(a-1)) by
    funext x;rw [← pow_add,show a+(a-1)=2*a-1 by omega]]
  exact Up.mul l (decPower (c:=a+1) (by omega) (by omega) hy)
    (fun _ h => pow_nonneg h.1.le _) (fun _ h => tailNN _ (V.U h))
    (fun _ h => pow_nonneg h.1.le _) (fun _ h => K_nonneg _ h.1.le hy.1)

theorem lowerEdge (ha : 3 ≤ a) {L : List ℕ} (hl : ∀ c ∈ L, a ≤ c) (hy : y ∈ U) :
    mu a * outer L (fun x => K a x y) ≤ outer L (fun x => x * K a x y) := by
  cases L with
  | nil =>
    rw [outer_empty,outer_empty]
    exact mul_le_mul_of_nonneg_right (mu_mem ha).2.le (K_nonneg a zero_le_one hy.1)
  | cons c L =>
    have m := lowerMoment ha (margCont (c::L) a y) (margNN _ _ hy)
      (lowerCompare ha (hl c (by simp)) L hy)
    unfold marginal tailWeight at m
    rw [outer_full (by simp),outer_full (by simp)]
    convert m using 1
    apply congrArg I
    funext x
    ring

theorem upperEdge (ha : 3 ≤ a) {L : List ℕ} (hL : L ≠ [])
    (hl : ∀ c ∈ L, 3 ≤ c ∧ c ≤ a+2) (hy : y ∈ U) :
    outer L (fun x => envelope x * K (a+1) x y) ≤
      upperM a * outer L (fun x => K (a+1) x y) := by
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil hL
  have hc := hl c (by simp)
  have m := upperMoment ha (margCont (c::t) (a+1) y) (margNN _ _ hy)
    (upperCompare ha hc.1 hc.2 _ hy)
  unfold marginal tailWeight at m
  rw [outer_full (by simp),outer_full (by simp)]
  convert m using 1
  apply congrArg I
  funext x
  ring

end
end Peak
