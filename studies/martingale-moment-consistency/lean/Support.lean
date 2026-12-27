import Trace

noncomputable section
open Finset
namespace MomentPath

variable {p : Law} {S : Finset ℝ} {b B : ℝ} {xs : History}

theorem spread_cover (c : Covers p S) (z : (0 : ℝ) ∈ S) (t a : ℝ) :
    Covers (run p (spread t a)) (insert t (insert (-t) S)) := by
  intro f g e
  rw [run_eval, run_eval]
  refine c _ _ fun x hx => ?_
  unfold spread
  split
  · rw [branch_eval, branch_eval, e t (by simp), e (-t) (by simp), e 0 (by simp [z])]
  exact e x (by simp [hx])

theorem next_cover (c : Covers p S) (z : (0 : ℝ) ∈ S) (b B : ℝ) :
    ∃ T : Finset ℝ, Covers (nextLaw p b B) T ∧ (0 : ℝ) ∈ T ∧ T.card ≤ S.card + 2 := by
  unfold nextLaw
  split
  · exact ⟨S,c,z,by omega⟩
  let t := cutoff p b B
  refine ⟨_,spread_cover c z t (share p b B),by simp [z],?_⟩
  have h := card_insert_le t (insert (-t) S)
  have g := card_insert_le (-t) S
  omega

theorem linear_support (c : Covers p S) (z : (0 : ℝ) ∈ S) (xs : History) :
    ∃ T, Covers (output p xs) T ∧ (0 : ℝ) ∈ T ∧ T.card ≤ S.card + 2*xs.length := by
  induction xs generalizing p S with
  | nil => exact ⟨S,c,z,by simp⟩
  | cons w tail ih =>
    obtain ⟨a,A⟩ := w
    obtain ⟨U,u,v,g⟩ := next_cover c z a A
    obtain ⟨T,m,n,d⟩ := ih u v
    exact ⟨T,m,n,by rw [List.length_cons]; omega⟩

theorem witness (hp : Dist p) (c : Covers p S) (z : (0 : ℝ) ∈ S)
    (a : Accept p xs) :
    ∃ q T, Reach p xs q ∧ Covers q T ∧ T.card ≤ S.card + 2*xs.length ∧
      ∀ r, Reach p xs r → Dominates q r := by
  obtain ⟨T,d,_,l⟩ := linear_support c z xs
  exact ⟨_,T,sound hp a,d,l,fun _ h => (greedy hp hp (fun _ _ => le_rfl) rfl h).2.1⟩

theorem certify (hp : Dist p) {t : ℝ} (ht : 0 < t)
    (l : p abs ≤ b) (u : B ≤ b) (h : p sq < B)
    (e : cost p (b - p abs) t = B) (d : b - p abs ≤ p (room t)) :
    Pass p b B ∧ cutoff p b B = t := by
  have cs := cutoff_spec hp u h
  have eq := unique_root hp h cs.1 ht cs.2.2 e
  refine ⟨⟨l,u,Or.inr ⟨h,?_⟩⟩,eq⟩
  rwa [eq]

end MomentPath
