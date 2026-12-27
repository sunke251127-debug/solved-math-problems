import Patterns.ExcessChoose

/-!
# Coefficientwise limits at fixed excess

A bounded change in any row or degree index leaves the limit
unchanged. The guard on the parity of the single-step count
recovers the coefficient of exp(x t + t²) exactly.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite Finset

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {a : ℝ}

def Near (k r : ℕ → ℕ) := ∃ C, ∀ i, r i ≤ k i+C ∧ k i ≤ r i+C

theorem Near.add (h : Near k r) (d : ℕ) : Near k (fun i => r i+d) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+d,fun i => ?_⟩
  have := hC i
  dsimp only
  omega

theorem Near.sub (h : Near k r) (d : ℕ) : Near k (fun i => r i-d) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+d,fun i => ?_⟩
  have := hC i
  dsimp only
  omega

theorem Near.doubled (h : Near k r) (d : ℕ) :
    Near k (fun i => 2*((r i+d)/2)) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+d+1,fun i => ?_⟩
  have := hC i
  dsimp only
  omega

theorem Near.limit (h : Near k r) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => (r i:ℝ)*(k i:ℝ)⁻¹) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := h
  exact shifted_limit hk C hC

theorem double_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (j : ℕ) :
    Tendsto (fun i => scaled (2*(k i:ℝ)⁻¹) ((r i+j)/2) j) atTop (𝓝 (unitMass j)) := by
  have hq := (tendsto_const_nhds (x:=(2:ℝ))).mul (inverse_limit hk)
  rw [mul_zero] at hq
  refine scaled_limit (b:=fun i => (r i+j)/2) hq ?_ j
  apply ((hr.doubled j).limit hk).congr'
  filter_upwards with i
  dsimp only
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem atom_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s) (m j : ℕ) :
    Tendsto (fun i => atom (k i:ℝ)⁻¹ (r i) (s i) m j) atTop
      (𝓝 (unitMass j * unitMass ((m-j)/2))) :=
  (double_limit hk hr j).mul
    (scaled_limit (inverse_limit hk) ((hs.add ((m-j)/2)).limit hk) ((m-j)/2))

theorem value_eq (x : ℝ) (m : ℕ) :
    value false x m = ∑ j ∈ singles m, unitMass j * unitMass ((m-j)/2) * x^j := by
  rw [value_sum,singles,sum_filter]
  refine sum_congr rfl ?_
  intro j _
  unfold half unitMass
  split
  · ring
  rw [zero_div,zero_mul]

theorem normal_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 a)) (m : ℕ) :
    Tendsto (fun i => normal (k i:ℝ)⁻¹ (x i) (r i) (s i) m)
      atTop (𝓝 (value false a m)) := by
  rw [value_eq]
  unfold normal
  exact tendsto_finset_sum (singles m) fun j _ => (atom_limit hk hr hs m j).mul (hx.pow j)

end Patterns.Weighted.Excess
