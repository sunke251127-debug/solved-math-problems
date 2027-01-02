import RepeatTest
import PollenTarget
import TrellisErrors

/-! Read the tests on the actual shapes. The bound on adversarial wrong answers and known erasures is exact for the classifier, even when two shapes in the same output class have different true strings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

open Grow.Saddle.Gauge.Trellis
variable {L : List ℕ} {s : ℕ}

def replies (X : List ℕ) (f : Signal) (k : ℕ) := f ((X[k]?).getD 0)

def Resilient (L : List ℕ) (g : ℕ → ℕ) (r s : ℕ) (X : List ℕ) :=
  ∀ i ∈ cases32, ∀ j ∈ cases32, ∀ A B E w, Exhibits A (sheet (i+1)) →
    Exhibits B (sheet (j+1)) → (E : Finset ℕ).card≤r →
    PossibleWord (range X.length) (replies X (Policy.readout L A)) E w s →
    PossibleWord (range X.length) (replies X (Policy.readout L B)) E w s → g i=g j

theorem indexed (X : List ℕ) (f : ℕ → ℕ) :
    (X.map f).sum=∑ k ∈ range X.length, f ((X[k]?).getD 0) := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,sum_range_succ']
    simp [ih,add_comm]

theorem measure (X : List ℕ) (a : Survey) (i j : ℕ) :
    width a X (i,j)=(differing (range X.length) (replies X (a i)) (replies X (a j))).card := by
  rw [width,indexed,differing,card_eq_sum_ones,sum_filter]
  refine sum_congr rfl ?_
  intro k _
  simp only [differs,replies]
  split_ifs <;> omega

theorem physical :
    Resilient L g r s X ↔ Safe (series L) g (r+2*s+1) X := by
  constructor
  · intro h i u j v e
    rw [measure]
    by_contra! m
    obtain ⟨A,_,p⟩ := realized u
    obtain ⟨B,_,q⟩ := realized v
    obtain ⟨E,w,f,h₁,h₂⟩ := (ambiguity (S:=range X.length) (r:=r) (s:=s)
      (replies X (series L i)) (replies X (series L j))).mpr (by omega)
    apply e
    apply h i u j v A B E w p q f
    · rw [on_shape p u]
      exact h₁
    rw [on_shape q v]
    exact h₂
  intro h i u j v A B E w p q f h₁ h₂
  by_contra e
  rw [on_shape p u] at h₁
  rw [on_shape q v] at h₂
  have z := h i u j v e
  rw [measure] at z
  have := (ambiguity (r:=r) (replies X (series L i))
    (replies X (series L j))).mp ⟨E,w,f,h₁,h₂⟩
  omega

theorem exact_threshold (b : Best (series L) g (r+2*s+1) n) :
    (∃ X : List ℕ, X.length=n ∧ Resilient L g r s X) ∧
      ∀ X, Resilient L g r s X → n≤X.length := by
  obtain ⟨⟨X,l,w⟩,u⟩ := b
  exact ⟨⟨X,l,physical.mpr w⟩,fun Y q => u Y (physical.mp q)⟩

end Books.Sections.Policy.Repetition
end Hex.Honey
