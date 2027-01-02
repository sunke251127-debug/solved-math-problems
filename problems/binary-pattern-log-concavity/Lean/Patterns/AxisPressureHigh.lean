import Patterns.AxisPressureLocalTest

/-!
# A uniform obstruction for high cutoffs with any starting parameter

Only the smaller actual patterns can use the unrestricted
return alternative. The two other alternatives require
specific comparisons of the ordinary word counts. No
detection or stabilization hypothesis is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis Joint Filter

variable {P K : ℕ} {z d : ℝ} {c : Center}

def Return (P K : ℕ) (d : ℝ) : Prop :=
  ∃ z ≤ d, ∃ c : Center, c.p < 55 ∧ Point P K .left z c

def Test (P K : ℕ) (d : ℝ) : Prop :=
  ∃ z ≤ d, ∃ c : Center, 55 ≤ c.p ∧ 278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧
    0 < Space.coeff c c.k 1 ∧
    ((Point P K .left z c ∧ Front c z) ∨ (Point P K .right z c ∧ Back c z))

theorem test_of_point (hp : 1 ≤ P) (hk : 278 ≤ K) (hz : z ≤ d) (hl : 55 ≤ c.p)
    (h : (Point P K .left z c ∧ Front c z) ∨ (Point P K .right z c ∧ Back c z)) :
    Test P K d := by
  have he : 0 ≤ z ∧ c.fits P K ∧ c.gap z ≤ reference P K z := by
    rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact ⟨h.1.1,h.2.2.1.1,h.2.2.1.2.2.le⟩
  obtain ⟨hs,hn,ht⟩ := long_center hp hk he.2.1 he.1 hl he.2.2
  exact ⟨z,hz,c,hl,hs,hn,ht,h⟩

theorem high_obstruction (hp : 1 ≤ P) (hh : High P K) (h : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, Return P K d ∨ Test P K d := by
  have hk := hh.1
  have hk' : 1 ≤ K := by omega
  obtain ⟨b,hb,d,hd,he⟩ := (pairs hp hk').mp h
  obtain ⟨J,hpair,hj⟩ := (he.and (eventually_ge_atTop (firstOddAtLeast K))).exists
  obtain ⟨_,u,v,w,i,l,hu,hv,hw,hi,hl,_,hw'⟩ := hpair
  have hb' := (zero_lt_one.trans (hi.arithmetic hp hk').2).trans_le hu
  have hvw := hw'.1
  refine ⟨d,hd,?_⟩
  rcases high_separation hp hh hb' hb with ⟨hu',hs⟩|⟨hu',hs⟩
  · have hud := hu.trans (hv.trans (hvw.le.trans hw))
    rcases lt_or_ge i.p 55 with he|he
    · exact .inl ⟨u,hud,i,he,hi.point hp hk' hj⟩
    exact .inr (test_of_point hp hk hud he (.inl
      ⟨hi.point hp hk' hj,front_test hp hk hj he hi hu hu' hs⟩))
  rcases lt_or_ge l.p 55 with he|he
  · exact .inl ⟨w,hw,l,he,hl.point hp hk' hj⟩
  obtain ⟨n,hn,hm⟩ := hw'.2.2.2
  exact .inr (test_of_point (c:=resize l n hn) hp hk (hvw.le.trans hw) he
    (.inr ⟨hm,back_test hp hk hm hb hb' hv hu' hs⟩))

theorem high_long (hp : 55 ≤ P) (hk : 278 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, Test P K d := by
  obtain ⟨d,hd,hr|ht⟩ := high_obstruction (by omega : 1 ≤ P) ⟨hk,Or.inl hp⟩ h
  · obtain ⟨_,_,c,hl,hc⟩ := hr
    exact (hl.not_ge (hp.trans hc.2.2.1.1.1)).elim
  exact ⟨d,hd,ht⟩

end Patterns.Weighted.AxisPressure
