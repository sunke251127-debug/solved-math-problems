import Patterns.BulkWitness
import Patterns.BulkAxis

/-!
Check the direction of each strict inequality at the contact and
exercise the integer region, the single-error tail and the finite test.
-/

open Set Patterns Patterns.Density Patterns.Density.Barrier
open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.LocalAxis
open Patterns.Weighted.IntegerSearch

variable {p P K J : ℕ} {x z d U : ℝ}

example (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) (hd : 0 ≤ d)
    (hl : (1+d)*Density.profile p x z ≤ 1) :
    Barrier.bound p * Real.exp (5.89*d) < z :=
  depth_bound hp hx.1 hx.2 hz hd hl

example (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) (hu : z ≤ 1000000) :
    1 < Density.profile p x z :=
  profile_strict hp le_rfl hx.1 hx.2 hz (hu.trans (million p).le)

example (hp : 14 ≤ p) (hz : 0 < z) :
    IsLeast ((fun x => Density.profile p x z) '' Ioo 0 1) 1 ↔ z = Barrier.critical p :=
  (Barrier.fixed hp hz).2.1

example (hp : 300000 ≤ p) :
    72*((p:ℝ)+35)^2 + 145800 < Barrier.critical p ∧ Barrier.critical p < 73*(p:ℝ)^2 :=
  ⟨(quadratic (p := (p:ℝ)) (by exact_mod_cast (show 0 < p by omega))).trans_lt
    (Barrier.bracket hp).1,(Barrier.bracket hp).2⟩

example (P : ℕ) : ∃ p, P ≤ p ∧ 14 ≤ p ∧ Barrier.critical p = firstWeight P :=
  (firstWeight_min P).1

example (hp : P ≤ 55) : 1000000 < firstWeight P ∧ firstWeight P < 1187190.20276 :=
  ⟨(million P).trans (small_bracket hp).1,(small_bracket hp).2⟩

example (hp : 1 ≤ P) (hz : 0 < z) : bulk P z = 1 ↔ z ≤ firstWeight P :=
  Barrier.bulk_eq hp hz

example (hp : 1 ≤ P) (hz : 0 < z) (hl : firstWeight P < z) (hu : z < U) :
    bulk P U < bulk P z :=
  bulk_decreases hp hz hu ((Barrier.bulk_lt hp hz).mpr hl)

example (P : ℕ) : Region P 89 := Region.low P le_rfl

example : Region 55 191 :=
  Region.of_integer (j := 191) (by decide) le_rfl (by decide) (by decide)

example : Region 1 10605 :=
  Region.of_integer (j := 10605) (by decide) le_rfl (by decide) (by decide)

example (hp : 1 ≤ P) (hk : 1 ≤ K) (h : K ≤ 89) (hz : 0 < z) :
    reference P K z < (1-room (Barrier.level K))*bulk P z :=
  Barrier.margin hp hk hz (.inl (Region.low P h))

example (hp : 1 ≤ P) (hk : 1 ≤ K) (h : K ≤ 89) (hs : Tail P K J U)
    (hz : z ∈ Icc 0 U) :
    z ∈ valid P K ↔ ∀ c ∈ search P K J U z, 0 < c.row z c.k →
      reference P K z ≤ c.gap z :=
  Barrier.finite_test hp hk hs (.inl (Region.low P h)) hz

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : U ≤ 1187190.2024) (hs : ScoreTail P K U) :
    ∃ J, ∀ z ∈ Icc 0 U, Solves P K J U z :=
  uniform_search hp hk hs (.inr (hu.trans (Peak.universal P)))
