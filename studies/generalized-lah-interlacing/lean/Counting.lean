import Deletion
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l r k t : ℕ} {P Q : Tuple l} {f : Fin l → ℕ}

abbrev Choices (l r n k : ℕ) :=
  Family l r n k ⊕ (Family l r n (k+1) × (Fin l → Fin (n+(k+1))))

def put (hr : r ≤ n) : Choices l r n k → Family l r (n+1) (k+1)
| .inl P => ⟨appendLeader n P.1,P.2.append⟩
| .inr (P,f) => ⟨insertMember n P.1 (fun i => (f i).val),
    P.2.insert hr (fun i => by rw [P.2.len];exact (f i).isLt)⟩

theorem incompatible (h : Legal r n k P) (g : Legal r n (k+1) Q) (hl : 0 < l)
    (he : appendLeader n P = insertMember n Q f) : False := by
  have hh := congrArg (cut n) he
  rw [cut_append h.full,cut_insert g.full] at hh
  have he' := h.len ⟨0,hl⟩
  rw [hh,g.len] at he'
  omega

theorem put_inj (hl : 0 < l) (hr : r ≤ n) : Function.Injective (put (l:=l) (k:=k) hr) := by
  rintro (P|⟨P,f⟩) (Q|⟨Q,g⟩) he
  · have hh := congrArg (fun z => cut n z.val) he
    simp only [put,cut_append P.2.full,cut_append Q.2.full] at hh
    exact congrArg Sum.inl (Subtype.ext hh)
  · exact (incompatible P.2 Q.2 hl (congrArg Subtype.val he)).elim
  · exact (incompatible Q.2 P.2 hl (congrArg Subtype.val he.symm)).elim
  have hh := congrArg (fun z => cut n z.val) he
  simp only [put,cut_insert P.2.full,cut_insert Q.2.full] at hh
  have : P=Q := Subtype.ext hh
  subst Q
  have hf : f=g := by
    funext i
    apply Fin.ext
    have ht : (fun i => (f i).val) = fun i => (g i).val :=
      insert_unique P.2.full (fun j => by rw [P.2.len];exact (f j).isLt)
        (fun j => by rw [P.2.len];exact (g j).isLt) (congrArg Subtype.val he)
    exact congrFun ht i
  rw [hf]

theorem put_surj (hr : r ≤ n) : Function.Surjective (put (l:=l) (k:=k) hr) := by
  rintro ⟨P,hP⟩
  rcases hP.steps n (by omega) with he | ⟨_,f,hf,he⟩
  · rw [hP.full] at he
    have hh : Legal r n k (cut n P) := by
      refine hP.restrict (by omega) fun i => ?_
      have hu := hP.len i
      rw [he,appendLeader,List.length_append] at hu
      simp only [List.length_cons,List.length_nil] at hu
      omega
    exact ⟨.inl ⟨_,hh⟩,Subtype.ext he.symm⟩
  rw [hP.full] at he
  have hh : Legal r n (k+1) (cut n P) := by
    refine hP.restrict (by omega) fun i => ?_
    have hu := hP.len i
    rw [he,insertMember,List.length_insertIdx,ite_eq_left (hf i).le] at hu
    omega
  let g (i : Fin l) : Fin (n+(k+1)) := ⟨f i,by rw [← hh.len i];exact hf i⟩
  exact ⟨.inr (⟨_,hh⟩,g),Subtype.ext he.symm⟩

theorem finite_family (hl : 0 < l) (hr : 0 < r) (hn : r ≤ n) (k : ℕ) :
    Finite (Family l r n k) := by
  induction n,hn using Nat.le_induction generalizing k with
  | base =>
    have : Subsingleton (Family l r r k) :=
      ⟨fun P Q => Subtype.ext ((P.2.start le_rfl).trans (Q.2.start le_rfl).symm)⟩
    infer_instance
  | succ n hn ih =>
    cases k with
    | zero =>
      have : IsEmpty (Family l r (n+1) 0) := ⟨fun P => P.2.zero_impossible hl hr⟩
      infer_instance
    | succ k =>
      have := ih k
      have := ih (k+1)
      exact Finite.of_surjective _ (put_surj hn)

theorem recurrence (hl : 0 < l) (hr : 0 < r) (hn : r ≤ n) (k : ℕ) :
    number l r (n+1) (k+1) =
      (n+(k+1))^l * number l r n (k+1) + number l r n k := by
  have := finite_family hl hr hn k
  have := finite_family hl hr hn (k+1)
  let e : Choices l r n k ≃ Family l r (n+1) (k+1) :=
    Equiv.ofBijective (put hn) ⟨put_inj hl hn,put_surj hn⟩
  unfold number
  rw [← Nat.card_congr e,Nat.card_sum,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  ring

end Lah
