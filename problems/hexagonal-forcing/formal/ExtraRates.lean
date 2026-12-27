import RateRule
import Rates4C
import ExtraPath

/-! Record the exceptional region independently of the choice of
one of its two allowed shapes. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

open Charge Grow

def lastBills (wide hub : Bool) := if wide then eightEnd else endData hub
def innerBills (wide hub : Bool) := if wide then eightMiddle else middleData hub

def MarkedRates (r : D.Area) := ∀ i, ∀ t ∈ D.joint i, ∀ u ∈ D.joint i,
    D.Bills i t u (if t=u then lastBills (decide (i=r)) (D.isHub i)
      else innerBills (decide (i=r)) (D.isHub i))

set_option maxHeartbeats 1800000 in
theorem extra_rates (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (v : D.ExtraCells r) : D.MarkedRates r := by
  obtain ⟨s,_,_,_,d₀,_⟩ := D.one_root p a g
  have hk : 3 ≤ 4*n+4 := by omega
  intro i t x u z
  have y := D.optimal_compact hk a i
  by_cases ni : i=r
  · subst i
    have q := (D.optimal_eight hk a g v.1 d₀).1
    simp only [lastBills,innerBills,decide_true,↓reduceIte]
    rcases v.2.1 with ⟨c,F,h⟩|⟨c,F,h⟩
    · have w := Menu4A.checked
      obtain ⟨C⟩ := w.key
      obtain ⟨K⟩ := D.region_key y C F h.symm
      have e {t} (m : t ∈ D.joint r) := w.flag K hk a (by omega) m
      exact w.use_bills K eight_rates_A x z (e x) (e z) v.2.2.1
    have w := Menu4C.checked
    obtain ⟨C⟩ := w.key
    obtain ⟨K⟩ := D.region_key y C F h.symm
    have e {t} (m : t ∈ D.joint r) := w.flag K hk a (by omega) m
    exact w.use_bills K eight_rates_C x z (e x) (e z) v.2.2.1
  obtain ⟨d,b⟩ := v.2.2.2 i ni
  simp only [lastBills,innerBills,ni,decide_false,Bool.false_eq_true,↓reduceIte]
  unfold endData middleData isHub
  by_cases g : i ∈ D.hubs
  · rw [if_pos g] at b
    obtain ⟨c,F,h⟩ := b
    have w := Menu2A.checked
    obtain ⟨C⟩ := w.key
    obtain ⟨K⟩ := D.region_key y C F h.symm
    have e (t) (m : t ∈ D.joint i) : K.flag t ∈ Menu2A.posts := by
      apply w.keep
      exact ⟨K.flag_end s.sep (D.at_joint.mp m).1,fun _ _ _ => Nat.zero_le _⟩
    simp only [g,decide_true,↓reduceIte]
    exact w.use_bills K hub_rates x z (e t x) (e u z) d
  rw [if_neg g] at b
  obtain ⟨c,F,h⟩ := b
  have w := Menu3A.checked
  obtain ⟨C⟩ := w.key
  obtain ⟨K⟩ := D.region_key y C F h.symm
  have e {t} (m : t ∈ D.joint i) := w.flag K hk a (D.target_three (s.six ni g)).ge m
  simp only [g,decide_false,Bool.false_eq_true,↓reduceIte]
  exact w.use_bills K six_rates x z (e x) (e z) d

end Hex.Honey.World
