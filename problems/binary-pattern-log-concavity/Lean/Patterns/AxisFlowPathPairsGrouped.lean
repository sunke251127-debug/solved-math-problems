import Patterns.AxisFlowPathPairsFactor

/-!
# Pairs and a possible extra parameter

Each pair sums to at most five. A separate bound on the extra parameter will depend on the parity of the path.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

inductive Paired : List ℝ → Prop
  | nil : Paired []
  | cons {x y : ℝ} {w : List ℝ} :
    0 ≤ x → 0 ≤ y → x+y ≤ 5 → Paired w → Paired (x::y::w)

theorem Paired.even {w : List ℝ} (h : Paired w) : w.length%2=0 := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.length_cons]; omega

def Grouped (u : ℝ) (m : ℕ) (P : ℝ[X]) : Prop :=
  (∃ w, Paired w ∧ w.length=m ∧ P=series w) ∨
  ∃ x w, 0 ≤ x ∧ x ≤ u ∧ Paired w ∧ w.length+1=m ∧ P=series (x::w)

theorem Grouped.attach (h : Grouped u m P) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 5) :
    Grouped u (m+2) (PathSpectrum.factor x*(PathSpectrum.factor y*P)) := by
  rcases h with ⟨w,hw,hl,rfl⟩|⟨t,w,ht,hu,hw,hl,rfl⟩
  · exact .inl ⟨x::y::w,.cons hx hy hs hw,by simp [hl],rfl⟩
  refine .inr ⟨t,x::y::w,ht,hu,.cons hx hy hs hw,by simp only [List.length_cons]; omega,?_⟩
  simp only [series]
  ring

theorem Grouped.even (h : Grouped u m P) (hm : m%2=0) :
    ∃ w, Paired w ∧ w.length=m ∧ P=series w := by
  rcases h with h|⟨t,w,_,_,hw,hl,_⟩
  · exact h
  have := hw.even
  omega

end PathPairs

end Patterns.Weighted.AxisFlow
