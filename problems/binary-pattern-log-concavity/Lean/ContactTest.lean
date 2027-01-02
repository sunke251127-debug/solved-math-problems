import Patterns.ContactMinimal
import Patterns.ContactNearby
import Patterns.ContactField
import Patterns.ContactSwitch

/-! Contacts, exceptional weights and local switching. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Filter Set Topology

-- At score five with no shift, the bound is 15, also for cutoff 4.
example (c : Center) (hk : c.k = 5) (hs : rowShift c = 0) :
    {t : ℝ | 0 ≤ t ∧ contact 2 4 c t}.ncard ≤ 15 := by
  simpa only [hk,hs] using contact_count (P:=2) (K:=4) (by decide) (by decide) c

-- The opposite orientation can have one more ascent than descent.
example : TwoRun.occurrences [false,true] [false,true] = 1 ∧
    TwoRun.occurrences [true,false] [false,true] = 0 := by decide

variable {P K : ℕ} {t : ℝ} {c : Center}

example (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t) (hc : contact P K c t)
    (hl : 2 ≤ c.p) :
    1 < t ∧ IsAlgebraic ℚ t ∧ (minpoly ℚ t).natDegree < c.n :=
  ⟨hc.above_one hp hk ht,hc.algebraic hp hk ht,hc.length_degree hp hk ht hl⟩

-- No rectangular bound on scores or extras is required here.
example (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) :
    {t : ℝ | 0 ≤ t ∧ ∃ c, c.n ≤ N ∧ contact P K c t}.Finite :=
  bounded_finite hp hk N

example (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : Transcendental ℚ t)
    (hv : t ∈ valid P K) : ¬∃ c, optimizer P K c t :=
  transcendental_unattained hp hk ht hv

example (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (B : ℕ)
    (hf : ∃ᶠ z in 𝓝 t, ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z) :
    IsAlgebraic ℚ t :=
  (recurrent_boundary hp hk ht hv B hf).1

-- A rational input in the unit interval needs no local cover.
example (hp : 1 ≤ P) (hk : 1 ≤ K) {q : ℚ} (hq : (q:ℝ) ∈ Icc 0 1) :
    ∃ r : ℚ, IsGLB (values P K (q:ℝ)) (r:ℝ) :=
  Decided.rational (.inl (unit_valid hp hk hq))

example (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K) {d : Contacts P K}
    (hr : Restoration d) (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : t ∈ valid P K) (hc : contact P K c t) (hs : c.p < 55) :
    c.p ≤ 24 ∧ downward P K c t ∧ IsGreatest d.segment t ∧ IsGreatest (valid P K) t :=
  hc.location hp hu hk hr hv hs (no_corner (by omega) ht.le he)

-- Long contacts may be treated separately on individual neighborhoods.
example (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K) {d : Contacts P K}
    (hr : Restoration d) (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hl : LongPass P K t) (hf : RightCover P K t) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧ ¬shortTie P K t :=
  short_switch hp hu hk hr ht he hl hf
