import Patterns.ParityDirection

/-! Compactness argument for simultaneous growth and either order of
the lengths. On each ultrafilter the shorter length is fixed in order. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

variable {l : Filter ℕ} {n m : ℕ → ℕ}

theorem pairs_swap (u v : Bool) {N M : ℕ} (hn : 1 ≤ N) (hm : 1 ≤ M) :
    pairs u v N M=pairs v u M N := by
  rw [pairs_eq _ _ hn hm,pairs_eq _ _ hm hn]
  funext k
  unfold twoWords convolve
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp only [Nat.add_sub_cancel,show k-(k-i)=i by omega,mul_comm]

theorem gap_swap (u v : Bool) {N M : ℕ} (hn : 1 ≤ N) (hm : 1 ≤ M) (k : ℕ) :
    gap u v N M k=gap v u M N k := by rw [gap,gap,pairs_swap u v hn hm]

theorem direction_swap (u v : Bool) (N M : ℕ) :
    direction u v N M=direction v u M N := by
  rw [direction,direction,show ((M:ℝ)-N)/(M+N) = -(((N:ℝ)-M)/(N+M)) by
    rw [← neg_div,neg_sub,add_comm (M:ℝ)]]
  cases u <;> cases v <;> simp [orient,sgn]

theorem target_swap (u v : Bool) (K : ℕ) : target u v K=target v u K := by
  simp only [target,size,Bool.and_comm u v,add_right_comm _ u.toNat v.toNat]

theorem bound_swap (u v : Bool) (K : ℕ) : bound u v K=bound v u K := by
  simp only [bound,sharp,worst,size,Bool.and_comm u v,add_right_comm _ u.toNat v.toNat]

private theorem direction_limit (u v : Bool) {x : ℝ} (hm : Tendsto m l atTop)
    (hx : 0 ≤ x) (hr : Tendsto (fun i => (n i:ℝ)/m i) l (𝓝 x)) :
    Tendsto (fun i => direction u v (n i) (m i)) l (𝓝 (orient u v (contrast x))) := by
  have ho : Continuous (orient u v) := by
    unfold orient
    by_cases h : u=v
    · simp only [h,ite_true]; exact continuous_abs
    simp only [if_neg h]; exact continuous_const.mul continuous_id
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).div
    ((tendsto_const_nhds (x := (1:ℝ))).add hr) (by positivity)
  apply (ho.continuousAt.tendsto.comp hd).congr'
  filter_upwards [hm.eventually_ge_atTop 1] with i hi
  have hp : 0 < (m i:ℝ) := by exact_mod_cast hi
  unfold direction
  simp only [Function.comp_apply,Pi.div_apply]
  congr 1
  field_simp

private theorem ordered_iff (u v : Bool) (k : ℕ) {f : Ultrafilter ℕ}
    (hn : ∀ᶠ i in (f : Filter ℕ), 1 ≤ n i)
    (hs : Tendsto (fun i => n i + m i) (f : Filter ℕ) atTop)
    (ho : ∀ᶠ i in (f : Filter ℕ), n i ≤ m i) :
    Tendsto (fun i => gap u v (n i) (m i) (k+1)) (f : Filter ℕ) (𝓝 (bound u v (k+1))) ↔
    Tendsto (fun i => direction u v (n i) (m i)) (f : Filter ℕ) (𝓝 (target u v (k+1))) := by
  have hm : Tendsto m (f : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ho,hs.eventually_ge_atTop (2*b)] with i hi hj
    omega
  let r := fun i => (n i:ℝ)/m i
  have hr : (↑(f.map r) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    show ∀ᶠ i in (f : Filter ℕ), r i ∈ Set.Icc 0 1
    filter_upwards [ho] with i hi
    exact ⟨by unfold r; positivity,div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩
  obtain ⟨x,hx,ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ hr
  have ht' : Tendsto (fun i => (n i:ℝ)/m i) (f : Filter ℕ) (𝓝 x) := ht
  have eg := profile_limit u v k hn hm hx.1 ht'
  have ed := direction_limit u v hm hx.1 ht'
  have hh : ((k:ℝ)+2)*(1-profile u v x k)=bound u v (k+1) ↔
      orient u v (contrast x)=target u v (k+1) := by
    rw [bound,Nat.add_sub_cancel,sharp,mul_right_inj' (by positivity),sub_right_inj]
    exact profile_eq_iff _ _ _ hx.1 hx.2
  constructor
  · intro h
    rwa [← hh.mp (tendsto_nhds_unique eg h)]
  · intro h
    rwa [← hh.mpr (tendsto_nhds_unique ed h)]

theorem lengths_iff (u v : Bool) {K : ℕ} (hK : 1 ≤ K)
    (hn : ∀ᶠ i in l, 1 ≤ n i) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hs : Tendsto (fun i => n i + m i) l atTop) :
    Tendsto (fun i => gap u v (n i) (m i) K) l (𝓝 (bound u v K)) ↔
    Tendsto (fun i => direction u v (n i) (m i)) l (𝓝 (target u v K)) := by
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  rw [tendsto_iff_ultrafilter,tendsto_iff_ultrafilter (fun i => direction u v (n i) (m i)) l]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  have ha := hn.filter_mono hf
  have hb := hm.filter_mono hf
  have hc := hs.mono_left hf
  have ho : ∀ᶠ i in (f : Filter ℕ), n i ≤ m i ∨ m i ≤ n i :=
    Eventually.of_forall fun _ => le_total _ _
  rcases Ultrafilter.eventually_or.mp ho with h|h
  · exact ordered_iff u v k ha hc h
  · have he : (fun i => gap u v (n i) (m i) (k+1)) =ᶠ[(f : Filter ℕ)]
        (fun i => gap v u (m i) (n i) (k+1)) := by
      filter_upwards [ha,hb] with i hi hj using gap_swap u v hi hj _
    rw [tendsto_congr' he,bound_swap u v,target_swap u v]
    simp_rw [direction_swap u v]
    exact ordered_iff v u k hb (by simpa only [add_comm] using hc) h

end Patterns.Parity
