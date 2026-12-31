import SignTypes

/-! A point group together with its action on the two colours of lattice vertices. The last flag records a colour-preserving reflection. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s : Bool}

def Detail (A : Finset Pt) (r : ℕ) (b s : Bool) :=
  Has A r b ∧ (AxisSign false A ↔ s=true)

def HasDetail (k r : ℕ) (b s : Bool) := Realized k (fun A => Detail A r b s)

def Detailed (k r : ℕ) (b s : Bool) :=
  Allowed k r b ∧
  (if b then
     if r=1 then (s=true → 5≤k ∧ k%8≠7 ∧ k%8≠0) else (s=true ↔ r≠3)
   else s=false)

theorem detail_single : Detail A 1 true s ↔ SingleAxis (!s) A := by
  constructor
  · rintro ⟨p,y⟩
    obtain ⟨v,h,t⟩ := one_has_sign p
    cases s
    · have z : v=true := by
        cases v
        · exact (Bool.false_ne_true (y.mp t)).elim
        rfl
      rw [z] at t
      exact ⟨h,t⟩
    exact ⟨h,y.mpr rfl⟩
  intro h
  have m := mirror_iff.mpr h.forget
  refine ⟨m,?_⟩
  cases s
  · exact iff_of_false (fun n => Bool.false_ne_true (one_sign m n h.2)) (by simp)
  exact iff_of_true h.2 rfl

theorem detail_exchange (hk : 1≤k) (a : Optimal A k) (p : Detail A r b s) :
    AxisSign true A ↔ b=true ∧ (r≠1 ∨ s=false) := by
  rcases p with ⟨p,q⟩
  cases b
  · exact iff_of_false (fun w => Bool.false_ne_true (p.2.mp w.mirror)) (by simp)
  by_cases m : r=1
  · subst r
    constructor
    · intro w
      refine ⟨rfl,.inr ?_⟩
      by_contra! t
      exact Bool.false_ne_true (one_sign p (q.mpr (by simpa using t)) w)
    rintro ⟨_,t⟩
    have e : s=false := t.resolve_left (by simp)
    subst s
    exact (detail_single.mp ⟨p,q⟩).2
  exact iff_of_true ((multi_sign hk a p m true).mpr (.inl rfl)) ⟨rfl,.inl m⟩

theorem detailed_spectrum (hk : 1≤k) : HasDetail k r b s ↔ Detailed k r b s := by
  cases b
  · constructor
    · rintro ⟨A,a,p,q⟩
      have w := (spectrum hk).mp (show Occurs k r false from ⟨_,a,p⟩)
      have n : ¬AxisSign false A := fun t => Bool.false_ne_true (p.2.mp t.mirror)
      simp [Detailed,w]
      simpa [n] using q
    intro y
    obtain ⟨A,a,p⟩ := (spectrum hk).mpr y.1
    have n : ¬AxisSign false A := fun t => Bool.false_ne_true (p.2.mp t.mirror)
    exact ⟨A,a,p,iff_of_false n (by simpa [Detailed] using y.2)⟩
  by_cases m : r=1
  · subst r
    have t : HasDetail k 1 true s ↔ Realized k (SingleAxis (!s)) := by
      unfold HasDetail Realized
      simp only [detail_single]
    rw [t,single_axes hk]
    cases s <;> simp [Detailed,Allowed]
    omega
  constructor
  · rintro ⟨A,a,p,q⟩
    have w := (spectrum hk).mp (show Occurs k r true from ⟨_,a,p⟩)
    refine ⟨w,?_⟩
    simpa [m] using q.symm.trans (multi_sign hk a p m false)
  intro y
  obtain ⟨A,a,p⟩ := (spectrum hk).mpr y.1
  refine ⟨A,a,p,?_⟩
  rw [multi_sign hk a p m false]
  have t : s=true ↔ r≠3 := by simpa [m] using y.2
  simpa using t.symm

end PointGroup

end Hex.Honey
