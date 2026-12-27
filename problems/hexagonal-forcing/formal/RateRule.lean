import Rates2
import Rates3
import MinimumPath

/-! The shared positions on a simultaneous minimizer all have the
same marked one- and two-port distributions for each region type. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

open Charge Grow
variable {n : ℕ}

def endData (hub : Bool) := if hub then hubEnd else sixEnd
def middleData (hub : Bool) := if hub then hubMiddle else sixMiddle

noncomputable def isHub (i : D.Area) := decide (i ∈ D.hubs)

def HasRates := ∀ i, ∀ t ∈ D.joint i, ∀ u ∈ D.joint i,
    D.Bills i t u (if t=u then endData (D.isHub i) else middleData (D.isHub i))

theorem rates (_p : 0<n) (a : Optimal D.A (4*n+3)) (v : D.MinimumPath n) :
    D.HasRates := by
  have hk : 3 ≤ 4*n+3 := by omega
  intro i t x u z
  obtain ⟨d,b⟩ := v.2.2.1 i
  have y := D.optimal_compact hk a i
  unfold endData middleData isHub
  by_cases g : i ∈ D.hubs
  · rw [if_pos g] at b
    obtain ⟨c,F,h⟩ := b
    have w := Menu2A.checked
    obtain ⟨C⟩ := w.key
    obtain ⟨K⟩ := D.region_key y C F h.symm
    have e (t) (m : t ∈ D.joint i) : K.flag t ∈ Menu2A.posts := by
      apply w.keep
      exact ⟨K.flag_end v.1.sep (D.at_joint.mp m).1,fun _ _ _ => Nat.zero_le _⟩
    simp only [g,decide_true,↓reduceIte]
    exact w.use_bills K hub_rates x z (e t x) (e u z) d
  rw [if_neg g] at b
  obtain ⟨c,F,h⟩ := b
  have w := Menu3A.checked
  obtain ⟨C⟩ := w.key
  obtain ⟨K⟩ := D.region_key y C F h.symm
  have e {t} (m : t ∈ D.joint i) := w.flag K hk a (D.target_three (v.1.six g)).ge m
  simp only [g,decide_false,Bool.false_eq_true,↓reduceIte]
  exact w.use_bills K six_rates x z (e x) (e z) d

end Hex.Honey.World
