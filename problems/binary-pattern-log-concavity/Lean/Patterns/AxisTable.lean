import Patterns.AxisBracket

/-!
# Critical-weight brackets from verification/critical.txt

Each row contains P, the unique minimizing odd score j, and the
two endpoints multiplied by 10^14. The signs are recomputed in
the kernel. No upper bound on the competitors is used.
-/

namespace Patterns.Weighted.Axis.IntegerTest

structure Row where
  P : ℕ
  j : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def table : List Row :=
  [⟨1, 3, 441343602383811, 441343602383812⟩,
   ⟨2, 5, 3440365248857920, 3440365248857921⟩,
   ⟨3, 7, 13046067250831554, 13046067250831555⟩,
   ⟨4, 9, 35334374614705499, 35334374614705500⟩,
   ⟨5, 9, 77393725367951310, 77393725367951311⟩,
   ⟨6, 11, 149245981869177560, 149245981869177561⟩,
   ⟨7, 13, 263104617146788260, 263104617146788261⟩,
   ⟨8, 15, 432950490960909558, 432950490960909559⟩,
   ⟨9, 17, 674790568850888985, 674790568850888986⟩,
   ⟨10, 19, 1006657318420144414, 1006657318420144415⟩,
   ⟨11, 19, 1448299081184213115, 1448299081184213116⟩,
   ⟨12, 21, 2015355922788418245, 2015355922788418246⟩,
   ⟨13, 23, 2736829757126871755, 2736829757126871756⟩,
   ⟨14, 25, 3638652122470595166, 3638652122470595167⟩,
   ⟨15, 27, 4748782766000270398, 4748782766000270399⟩,
   ⟨16, 29, 6097208413935587989, 6097208413935587990⟩,
   ⟨17, 31, 7715942068526214934, 7715942068526214935⟩,
   ⟨18, 33, 9639022586130702462, 9639022586130702463⟩,
   ⟨19, 33, 11888513662475148487, 11888513662475148488⟩,
   ⟨20, 35, 14510444544027582627, 14510444544027582628⟩,
   ⟨25, 45, 34722674630165723311, 34722674630165723312⟩,
   ⟨50, 87, 533215676132696206235, 533215676132696206236⟩,
   ⟨100, 175, 8361321453828302983590, 8361321453828302983591⟩,
   ⟨200, 347, 132439693879093870242485, 132439693879093870242486⟩,
   ⟨500, 867, 5142410143649292545105455, 5142410143649292545105456⟩]

def passes (r : Row) : Bool :=
  decide (Check r.P r.j r.a r.b (10^14) ∧ r.b = r.a + 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem table_passes : table.all passes = true := by decide +kernel

theorem table_correct (r : Row) (hr : r ∈ table) :
    r.b = r.a + 1 ∧ ∃ w ∈ Set.Ioc ((r.a:ℝ)/10^14) ((r.b:ℝ)/10^14), SoleRoot r.P r.j w := by
  have h := List.all_eq_true.mp table_passes r hr
  unfold passes at h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have h₃ := certify h₁
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h₃
  exact ⟨h₂,h₃⟩

end Patterns.Weighted.Axis.IntegerTest
