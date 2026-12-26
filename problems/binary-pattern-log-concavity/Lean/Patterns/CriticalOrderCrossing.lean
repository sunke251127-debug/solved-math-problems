import Patterns.CriticalOrderSign
import Patterns.CriticalOrderRadical

/-!
# Converting a higher order zero to a simple crossing

In the coordinates z = t + s^e and u = 1/n, compare u times the
positive e-th root of B to s times the positive e-th root of A.
Both slopes are strict at the origin, including when e is large.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Turning Filter Topology

def point (t : ℝ) (e : ℕ) (x : Point) : Point := (t+x.1^e,x.2)

def scaled (t : ℝ) (e : ℕ) (A B : Point → ℝ) (x : Point) : ℝ :=
  x.2 * radical e (B (point t e x)) - x.1 * radical e (A (point t e x))

variable {t a b s u : ℝ} {e : ℕ} {A B : Point → ℝ}

theorem point_zero (t : ℝ) (he : 0 < e) : point t e (origin 0) = origin t := by
  simp [point,origin,zero_pow he.ne']

theorem point_continuous (t : ℝ) (e : ℕ) : Continuous (point t e) :=
  (continuous_const.add (continuous_fst.pow e)).prodMk continuous_snd

theorem point_limit (t : ℝ) (he : 0 < e) : Tendsto (point t e) (𝓝 (origin 0)) (𝓝 (origin t)) :=
  point_zero t he ▸ (point_continuous t e).tendsto (origin 0)

theorem regular_comp (he : 0 < e) (h : Regular t A) :
    Regular 0 (fun x => A (point t e x)) := by
  have hc := point_limit t he
  let q (p : Pair) : Pair := (point t e p.1,point t e p.2)
  have hq : Tendsto q (𝓝 (diagonal 0)) (𝓝 (diagonal t)) :=
    (hc.comp (continuousAt_fst (p:=diagonal 0))).prodMk_nhds
      (hc.comp (continuousAt_snd (p:=diagonal 0)))
  obtain ⟨r,s,hr,hs,hi⟩ := h.variation
  have hr' : ContinuousAt (fun p => r (q p)) (diagonal 0) := by
    have hh := hr.tendsto.comp hq
    simpa only [ContinuousAt,Function.comp_def,q,diagonal,point_zero t he] using hh
  have hs' : ContinuousAt (fun p => s (q p)) (diagonal 0) := by
    have hh := hs.tendsto.comp hq
    simpa only [ContinuousAt,Function.comp_def,q,diagonal,point_zero t he] using hh
  have hg := secant_cont e (p:=diagonal 0)
    (continuousAt_fst.comp continuousAt_fst) (continuousAt_fst.comp continuousAt_snd)
  refine ⟨(hc.eventually h.near).mono fun _ hx =>
    hx.comp (point_continuous t e).continuousAt,_,_,hg.mul hr',hs',?_⟩
  filter_upwards [hq.eventually hi] with p hp
  unfold slopeLaw at hp ⊢
  simp only [point,q,Pi.mul_apply,Function.comp_apply] at hp ⊢
  rw [← mul_assoc,secant_eq]
  simpa only [add_sub_add_left_eq_sub] using hp

theorem crossing (he : 0 < e) (ha : Regular t A) (hb : Regular t B)
    (ha' : A (origin t) = a) (hb' : B (origin t) = b) (h₁ : 0 < a) (h₂ : 0 < b) :
    Crossing 0 (radical e a) (radical e b) (scaled t e A B) := by
  have ra := regular_comp he (regular_radical he ha (ha'.symm ▸ h₁))
  have rb := regular_comp he (regular_radical he hb (hb'.symm ▸ h₂))
  have h : Regular 0 (scaled t e A B) := (Regular.snd.mul rb).sub (Regular.fst.mul ra)
  have h₀ : scaled t e A B (origin 0) = 0 := by simp [scaled,origin]
  obtain ⟨r,s,hr,hs,hi⟩ := h.variation
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun x => (x,(0:ℝ))) (𝓝[>] 0) (𝓝 (origin 0)) :=
    ht.prodMk_nhds tendsto_const_nhds
  have hu : Tendsto (fun x => ((0:ℝ),x)) (𝓝[>] 0) (𝓝 (origin 0)) :=
    tendsto_const_nhds.prodMk_nhds ht
  have h₃ : Tendsto (fun x => scaled t e A B (x,0)/(x-0)) (𝓝[>] 0) (𝓝 (-radical e a)) := by
    have hh := (ra.continuous.tendsto.comp hl).neg
    rw [point_zero t he,ha'] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [scaled,neg_div,mul_div_cancel_left₀ _ (show 0 < x from hx).ne']
  have h₄ : Tendsto (fun x => scaled t e A B (0,x)/x) (𝓝[>] 0) (𝓝 (radical e b)) := by
    have hh := rb.continuous.tendsto.comp hu
    rw [point_zero t he,hb'] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [scaled,mul_div_cancel_left₀ _ (show 0 < x from hx).ne']
  have ea := tendsto_nhds_unique (weight_slope h₀ hr hi) h₃
  have eb := tendsto_nhds_unique (length_slope h₀ hs hi) h₄
  refine ⟨radical_pos e h₁,radical_pos e h₂,h₀,h.near,r,s,?_,?_,hi⟩
  · rw [← ea]
    exact hr
  rw [← eb]
  exact hs

end Patterns.Weighted.CriticalOrder
