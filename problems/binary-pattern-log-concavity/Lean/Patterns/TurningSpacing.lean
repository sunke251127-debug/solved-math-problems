import Patterns.TurningCuts

/-!
# Root displacement and spacing have the same leading constant

Taking one comparison point at the origin gives the displacement.
Taking two consecutive roots computes their much smaller difference
directly, without subtracting imprecise asymptotic estimates.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Filter Topology

variable {t a b d : ℝ} {F : Point → ℝ} {w : ℕ → ℝ}

theorem Crossing.scaled (h : Crossing t a b F) {p : ℕ → Pair} {M : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 (diagonal t)))
    (hz : ∀ᶠ n in atTop, F (p n).1 = F (p n).2)
    (hm : ∀ᶠ n in atTop, M n * ((p n).1.2 - (p n).2.2) = 1) :
    Tendsto (fun n => M n * ((p n).1.1 - (p n).2.1)) atTop (𝓝 (b/a)) := by
  obtain ⟨r,s,hr,hs,he⟩ := h.slopes
  have hc : Tendsto (fun q => s q / (-r q)) (𝓝 (diagonal t)) (𝓝 (b/a)) := by
    simpa only [neg_neg] using hs.div hr.neg (neg_ne_zero.mpr (neg_ne_zero.mpr h.a_pos.ne'))
  apply (hc.comp hp).congr'
  filter_upwards [hz,hm,hp.eventually he,
    hp.eventually (hr.eventually_ne (neg_ne_zero.mpr h.a_pos.ne'))] with n hx hi hn hr'
  unfold slopeLaw at hn
  rw [hx,sub_self] at hn
  apply (div_eq_iff (neg_ne_zero.mpr hr')).mpr
  linear_combination -(M n) * hn - s (p n) * hi

namespace Track

theorem pair (h : Track t d F w) :
    Tendsto (fun n => (w n, invN n)) atTop (𝓝 (origin t)) :=
  h.tendsto.prodMk_nhds invN_tendsto

theorem displacement (h : Track t d F w) (hc : Crossing t a b F) :
    Tendsto (fun n : ℕ => (n:ℝ) * (w n - t)) atTop (𝓝 (b/a)) := by
  apply hc.scaled (p:=fun n => ((w n,invN n),origin t)) (M:=fun n => n)
    (h.pair.prodMk_nhds tendsto_const_nhds)
  · exact h.roots.mono fun _ hn => hn.zero.trans hc.root.symm
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ) * (1/n - 0) = 1
  rw [sub_zero]
  field_simp

theorem consecutive (h : Track t d F w) (hc : Crossing t a b F) :
    Tendsto (fun n : ℕ => (n:ℝ)*(n+1) * (w n - w (n+1))) atTop (𝓝 (b/a)) := by
  have ht := tendsto_add_atTop_nat 1
  apply hc.scaled (p:=fun n => ((w n,invN n),(w (n+1),invN (n+1))))
    (M:=fun n => (n:ℝ)*(n+1)) (h.pair.prodMk_nhds (h.pair.comp ht))
  · filter_upwards [h.roots,ht.eventually h.roots] with n hn hm
    exact hn.zero.trans hm.zero.symm
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ)*(n+1) * (1/n - 1/((n+1:ℕ):ℝ)) = 1
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem spacing (h : Track t d F w) (hc : Crossing t a b F) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (w n - w (n+1))) atTop (𝓝 (b/a)) := by
  have hl : Tendsto (fun n => 1+invN n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add invN_tendsto
  have hq := (h.consecutive hc).div hl one_ne_zero
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,invN]
  field_simp

end Track
end Patterns.Weighted.Turning
