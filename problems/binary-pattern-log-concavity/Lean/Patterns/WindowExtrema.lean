import Patterns.WindowBox

/-! Extremes of the determinant correction on a parameter box. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box) (w : Family)

theorem plain_min (hw : q.contains w) (j : ℕ) :
    plainSize q.far.model j ≤ plainSize w.model j := by
  let v := q.high w.z hw.2.2.2.2.1 hw.2.2.2.2.2
  have hp : v.model.p=q.hi := q.high_p _ _ _
  have he : v.model.boundary=w.model.boundary := (q.boundary w hw).symm
  apply le_trans (b := plainSize v.model j)
  · exact plain_weight q.far.model v.model ((q.high_p q.l le_rfl q.hlu).trans hp.symm) rfl hw.2.2.2.2.1 j
  · exact plain_length _ _ ((q.p_bounds w hw).2.trans_eq hp.symm) he.symm rfl j

theorem plain_max (hw : q.contains w) (heq : q.base=q.start) (K j : ℕ) :
    plainSize w.model j ≤ plainSize (q.near K).model j := by
  let v := q.low w.z hw.2.2.2.2.1 hw.2.2.2.2.2
  have hp : v.model.p=q.lo := q.low_p _ _ _
  have he : v.model.boundary=w.model.boundary := (q.boundary w hw).symm
  have hz : v.model.z ≤ (q.near K).model.z := by
    change w.z ≤ q.weight K
    simpa [weight,heq] using hw.2.2.2.2.2
  apply le_trans (b := plainSize v.model j)
  · exact plain_length _ _ (hp.trans_le (q.p_bounds w hw).1) he rfl j
  · exact plain_weight v.model (q.near K).model (hp.trans (q.low_p (q.weight K) (q.weight_mem K).1 (q.weight_mem K).2).symm) rfl hz j

/-- j is the first *even* tiling index in the retained pair. -/
theorem edge_max (hw : q.contains w) (heq : q.base≠q.start) (K j : ℕ) (hK : 1 ≤ K)
    (hj : K+q.shift ≤ j) (hj' : j ≤ K+q.shift+1) (hev : j%2=0) :
    edgeSize w.model j ≤ edgeSize (q.near K).model j := by
  let v := q.low w.z hw.2.2.2.2.1 hw.2.2.2.2.2
  let u := q.near K
  have hp : v.model.p=q.lo := q.low_p _ _ _
  have hq : u.model.p=q.lo := q.low_p _ _ _
  have he : v.model.boundary=w.model.boundary := (q.boundary w hw).symm
  have hv : v.model.boundary=1 := by rw [he,q.boundary w hw,if_neg heq]
  have hu : u.model.boundary=1 := hv
  apply le_trans (b := edgeSize v.model j)
  · exact edge_length _ _ (hp.trans_le (q.p_bounds w hw).1) he rfl j (by omega)
  rcases q.pos.eq_or_lt with h1|h2
  · have hp1 : v.model.p=1 := by rw [hp,← h1]; norm_num
    have hq1 : u.model.p=1 := by rw [hq,← h1]; norm_num
    by_cases h : K+q.shift ≤ 2
    · have hw' : u.model.z=q.clip := if_pos ⟨heq,h1.symm,h⟩
      rw [show j=2 by omega]
      apply edge_weight_pair _ _ hp1 hq1 hv hu
      rw [hw']
      exact q.clip_toward w.z hw.2.2.2.2.1 hw.2.2.2.2.2
    · have hw' : u.model.z=q.u := if_neg fun h' => h h'.2.2
      have hz : v.model.z ≤ u.model.z := hw.2.2.2.2.2.trans_eq hw'.symm
      obtain ⟨i,rfl⟩ : ∃ i, j=2*i+4 := ⟨(j-4)/2,by omega⟩
      exact edge_weight_large _ _ hp1 hq1 hv hu hz i
  · have hw' : u.model.z=q.u := if_neg fun h' => h2.ne h'.2.1.symm
    have hz : v.model.z ≤ u.model.z := hw.2.2.2.2.2.trans_eq hw'.symm
    have hp2 : 2 ≤ u.model.p := by rw [hq]; exact_mod_cast h2
    obtain ⟨i,rfl⟩ : ∃ i, j=2*i+2 := ⟨(j-2)/2,by omega⟩
    exact edge_weight _ _ (hp.trans hq.symm) hv hu hz hp2 i

end Patterns.Weighted.Window.Box
