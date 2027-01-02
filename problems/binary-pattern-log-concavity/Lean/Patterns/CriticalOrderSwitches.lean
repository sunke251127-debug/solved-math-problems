import Patterns.CriticalOrderCompare

/-!
# Failure and switching thresholds at a passing root

Both sequences are measured in the variable s where z=t+s^e.
The same interval and the same length bound work for both tests.
The only pass condition is for the target column at t.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

def rateLength (e : ℕ) (a b : ℝ) := radical e b / radical e a

/-- All cuts and comparisons in the scaled variable. -/
structure Switches (P K : ℕ) (c : Center) (t : ℝ) where
  e : ℕ
  a : ℝ
  b : ℝ
  d : ℝ
  N : ℕ
  v : ℕ → ℝ
  w : ℕ → ℝ
  target : Target P K c
  root_pos : 0 < t
  root : firstCoeff P (firstOddAtLeast K) t = 0
  rate : Rate (quotient c) t a
  leading : Leading t b e (quotient c)
  order_pos : 0 < e
  order_le : e+1 ≤ 2*(c.k+1)
  pos : 0 < b
  width : 0 < d
  start : 0 < N
  firstCuts : Cuts 0 d N v (rateLength e a b)
  nextCuts : Cuts 0 d N w (rateLength e a (((e:ℝ)+1)*b))
  support : ∀ s ∈ Icc 0 d, ∀ n ≥ N, 0 < counts c (weight t e s) n c.k
  first : ∀ s ∈ Icc 0 d, ∀ n ≥ N,
    OrderAt (trial c (weight t e s) n) (reference P K (weight t e s)) s (v n)
  next : ∀ s ∈ Icc 0 d, ∀ n ≥ N,
    OrderAt (trial c (weight t e s) n) (trial c (weight t e s) (n+1)) s (w n)

variable {P K : ℕ} {c : Center} {t : ℝ}

theorem switches (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : Target P K c)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : LocalAxis.ColumnPass P K c t) : Nonempty (Switches P K c t) := by
  obtain ⟨a,hr⟩ := hc.rate ht he
  obtain ⟨e,b,hb,ho,hu,hp',_⟩ := positive_order hp hk hc ht he hv
  obtain ⟨A,B,D,E,h⟩ := hb.expansion hr.den
  obtain ⟨ha,hd⟩ := h.slope hr ho
  have h₁ := crossing ho h.regA h.regB ha h.left hr.pos hp'
  have h₂ := crossing ho h.regD h.regE hd h.right hr.pos (by positivity)
  obtain ⟨a₁,v,hv⟩ := h₁.track
  obtain ⟨a₂,w,hw⟩ := h₂.track
  obtain ⟨M,hM⟩ := Joint.rectangle (p:=Comparison c t e A B D E)
    (h.comparisons ht ho hr hp')
  obtain ⟨d,hd,hd₁,hd₂,hi⟩ := closed_right hM hv.patch.pos hw.patch.pos
  rw [zero_add] at hi
  have hl := lt_add_of_pos_right (0:ℝ) hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop M).and (hv.roots.and (hw.roots.and
      ((hv.tendsto.eventually_lt_const hl).and (hw.tendsto.eventually_lt_const hl))))))
  have hsv := hv.cuts h₁ (N:=N) (fun n hn => (hN n hn).2.2.1)
    (d:=d) (fun n hn => (hN n hn).2.2.2.2.1)
  have hsw := hw.cuts h₂ (N:=N) (fun n hn => (hN n hn).2.2.2.1)
    (d:=d) (fun n hn => (hN n hn).2.2.2.2.2)
  have hs (s) (hz : s ∈ Icc 0 d) (n) (hn : N ≤ n) :=
    hi s hz n (hN n hn).2.1
  refine ⟨e,a,b,d,N,v,w,hc,ht,he,hr,hb,ho,hu,hp',hd,(hN N le_rfl).1,hsv,hsw,
    fun s hz n hn => (hs s hz n hn).support,?_,?_⟩
  · intro s hz n hn
    have hh := hs s hz n hn
    have hlim := hh.limit
    have hge : t ≤ weight t e s := le_add_of_nonneg_right (pow_nonneg hz.1 _)
    rw [hc.right ht he hge] at hlim
    have hn' := invN_pos (hN n hn).1
    exact (match_sign ho hz.1 hn'.le hh.posA hh.posB).order hn' hlim
      ((hN n hn).2.2.1.sign hv.patch ⟨hz.1,by rw [zero_add]; exact hz.2.trans hd₁⟩)
  intro s hz n hn
  have hh := hs s hz n hn
  have han := sub_pos.mpr (invN_anti (hN n hn).1 (Nat.lt_succ_self n))
  exact (match_sign ho hz.1 (invN_pos (hN n hn).1).le hh.posD hh.posE).order han hh.adjacent
    ((hN n hn).2.2.2.1.sign hw.patch ⟨hz.1,by rw [zero_add]; exact hz.2.trans hd₂⟩)

theorem switches_of_valid (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : Target P K c)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : t ∈ valid P K) : Nonempty (Switches P K c t) :=
  switches hp hk hc ht he (LocalAxis.column_pass hp hk hv hc.fits)

end Patterns.Weighted.CriticalOrder
