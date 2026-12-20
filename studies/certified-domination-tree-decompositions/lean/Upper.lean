import Lower

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

def atHub (full : Bool) : Node t r → Prop
  | o | p _ | s _ => True
  | q _ => full = true
  | _ => False

def hubset (t r : ℕ) (full : Bool) : Finset (Node t r) := {x | atHub full x}

@[simp] theorem hubset_mem (x : Node t r) (full : Bool) :
    x ∈ hubset t r full ↔ atHub full x := by simp [hubset]

theorem hub_dom (t r : ℕ) (full : Bool) : dominates (family t r) (hubset t r full) := by
  intro x hx
  cases x <;> simp [atHub] at hx
  · exact ⟨_,by simp [atHub],(atQ _).1⟩
  · exact ⟨_,by simp [atHub],(atA _).2.1⟩
  · exact ⟨_,by simp [atHub],(atB _).2.2.1⟩
  · exact ⟨_,by simp [atHub],(atU _).1⟩
  · exact ⟨_,by simp [atHub],(atV _).1⟩

theorem hub_cert (t : ℕ) (hr : 2 ≤ r) : certified (family t r) (hubset t r true) := by
  refine ⟨hub_dom _ _ _,?_⟩
  intro x hx
  cases x with
  | o =>
    let i : Fin r := ⟨0,by omega⟩
    let j : Fin r := ⟨1,by omega⟩
    exact Or.inr ⟨a i,a j,by simp [i,j],(atA i).2.1.symm,(atA j).2.1.symm,
      by simp [atHub],by simp [atHub]⟩
  | p i =>
    left
    intro y e
    rcases (atP i).2.2.2 _ e with rfl|rfl <;> simp [atHub]
  | q i =>
    left
    intro y e
    rw [(atQ i).2 y e]
    simp [atHub]
  | s j =>
    exact Or.inr ⟨u j,v j,by simp,(atU j).1.symm,(atV j).1.symm,by simp [atHub],by simp [atHub]⟩
  | _ => simp [atHub] at hx

theorem dom_exact (t : ℕ) (hr : 1 ≤ r) : gamma (family t r) = t + r + 1 := by
  obtain ⟨D,h,eq⟩ := dom_opt (family t r)
  have up := dom_le (hub_dom t r false)
  rw [size_split] at up
  simp [bit,atHub] at up
  have lo := dom_lower hr h
  omega

theorem mark_cert (ht : 1 ≤ t) (r : ℕ) : certified (family t r) (marks t r) := by
  apply pairing_cert
  have p := red_pair ht r
  have sub := subforest t r
  constructor
  · intro x hx
    obtain ⟨y,hy,a⟩ := p.1 x hx
    exact ⟨y,hy,sub a⟩
  intro x hx
  obtain ⟨a,b,n,f,g,na,nb⟩ := p.2 _ hx
  exact ⟨a,b,n,sub f,sub g,na,nb⟩

theorem cert_exact (ht : 1 ≤ t) (hr : 2 ≤ r) :
    gammaCer (family t r) = min (t+2*r) (1+2*t+r) := by
  obtain ⟨D,h,eq⟩ := cert_opt (family t r)
  have up := cert_le (hub_cert t hr)
  rw [size_split] at up
  simp [bit,atHub] at up
  have easy := cert_le (mark_cert ht r)
  rw [← template_opt (components ht r),forest_value ht] at easy
  have lo := cert_lower h
  omega
end Certified
