import RepeatPhysical
import MeadowWorld

/-! The label certificate classifies the actual multiset of ternary sizes, for every compatible choice of perfect matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

open Grow Grow.Saddle.Gauge Grow.Saddle.Gauge.Trellis

def KeepsProfiles (L : List ℕ) (r s : ℕ) (X : List ℕ) :=
  ∀ D E : World, Optimal D.A 10 → Optimal E.A 10 → ∀ Z w, (Z : Finset ℕ).card≤r →
    PossibleWord (range X.length) (replies X (Policy.readout L D.A)) Z w s →
    PossibleWord (range X.length) (replies X (Policy.readout L E.A)) Z w s →
    D.forkSizes=E.forkSizes

theorem profile_iff {L : List ℕ} {s : ℕ} :
    KeepsProfiles L r s X ↔ Resilient L category r s X := by
  constructor
  · intro h i u j v A B Z w a b t p q
    obtain ⟨M,c⟩ := a.1.2.1
    obtain ⟨N,d⟩ := b.1.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,c⟩
    let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,d⟩
    exact (Meadow.codes_equal (D:=D) (E:=E) u v a b).mp (h D E a.1 b.1 Z w t p q)
  intro h D E x y Z w t p q
  obtain ⟨i,u,a⟩ := labels_exist x
  obtain ⟨j,v,b⟩ := labels_exist y
  exact (Meadow.codes_equal u v a b).mpr (h _ u _ v _ _ Z w a b t p q)

def Minimum (P : List ℕ → Prop) (n : ℕ) :=
  (∃ X : List ℕ, X.length=n ∧ P X) ∧ ∀ X, P X → n≤X.length

theorem profile_threshold {L : List ℕ} {s : ℕ} (b : Best (series L) category (r+2*s+1) n) :
    Minimum (KeepsProfiles L r s) n := by
  unfold Minimum
  simp only [profile_iff]
  exact exact_threshold b

end Books.Sections.Policy.Repetition
end Hex.Honey
