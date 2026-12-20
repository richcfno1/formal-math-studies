import Ranking

namespace Overlap

def rule (w : Word) (p : ℕ) (a : Bool) : Bool :=
  let v := ins w p a
  !starts (p+1) v || decide (rank (v.take 24) < rank w) ||
    (p == 0 && a && forced w)

def row (w : Word) : Bool :=
  decide (rank w ≤ 32) && (List.range 5).all fun p => [false,true].all (rule w p)

def scan (test : Word → Bool) : ℕ → Word → Bool
  | 0, w => test w
  | k+1, w =>
    (!headOK (false::w) || scan test k (false::w)) &&
    (!headOK (true::w) || scan test k (true::w))

theorem scan_spec {test : Word → Bool} {u v : Word} (hw : Free (u ++ v))
    (h : scan test u.length v = true) : test (u ++ v) = true := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact h
  | append_singleton u a ih =>
    rw [List.append_assoc,List.singleton_append] at hw ⊢
    have head : headOK (a::v) = true :=
      (cons_free.mp (subfree hw (show List.IsSuffix (a::v) (u ++ a::v) from ⟨u,rfl⟩).isInfix)).1
    simp only [List.length_append,List.length_cons,List.length_nil,scan,Bool.and_eq_true] at h
    apply ih hw
    cases a with
    | false => simpa [head] using h.1
    | true => simpa [head] using h.2

end Overlap
