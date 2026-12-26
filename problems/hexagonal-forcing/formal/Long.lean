import AreaLimit

/-! A strengthening of the exterior estimate. Every contact cell leaves a
convex corner after expansion, even if it is on a long interface. -/
namespace Hex.Honey
open Finset
variable {A B T : Finset Pt}

theorem twice_mono (s : A ⊆ B) : twice A T ≤ twice B T :=
  card_le_card (filter_subset_filter _ (inter_subset_inter (verts_mono s) (Subset.refl _)))

theorem convex_capacity (d : Disjoint B T) (m : Meets B) (k : Meets (B ∪ T))
    {q : ℕ} (n : chi T=q) :
    2*q+twice B T ≤ per B+3 := by
  have b : along B T ≤ (apex B).card := card_le_card inter_subset_left
  rw [along_formula d] at b
  have u := join_chi d
  have z := apex_per B
  have ma := m.upper
  have mk := k.upper
  omega

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y)

theorem convex_contacts (a : Q.y=0) : Q.x ≤ twice Q.A Q.band := by
  have v : (∑ i ∈ Q.near, Q.len i)=Q.x := by
    have r := Q.counts.2
    rw [a,mul_zero,add_zero] at r
    rw [← r]
    exact sum_subset (subset_univ _) (fun i _ n => Nat.eq_zero_of_not_pos (mt Q.tagged.mpr n))
  rw [← v,band,Q.T.repeats Q.band_dis]
  apply sum_le_sum
  intro i _
  have h := (Q.regular i).count
  unfold len
  omega

theorem long_penalty (a : Q.y=0) :
    Q.extent+segs Q.core Q.band ≤ Q.data.D+4*Q.lines ∧
    2*Q.lines ≤ Q.extent ∧ Q.extent ≤ Q.data.D := by
  have h := Q.extent_ge a
  have s := Q.sides
  by_cases n : Q.core.Nonempty
  · have l := (Q.core_flat n).linked
    have b := convex_capacity Q.hull_dis (l.coated Q.band) (Q.hull_connected n) Q.band_flat
    have c := (Q.convex_contacts a).trans (twice_mono (Q.hull_includes n))
    have m := (Q.core_flat n).charge_bound Q.core_dis
    have t := (Q.core_flat n).coat_span Q.core_dis
    rw [Q.core_join a] at m t
    have j := join_per (coat_left Q.core Q.band)
    have e := coat_segs Q.core_dis
    have p := per_all (coat Q.core Q.band)
    have k := (Q.core_flat n).shell
    have u := Q.extent_eq a
    have f := Q.core_size a
    have z : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
    unfold hull at b c
    omega
  · have e : Q.core=∅ := not_nonempty_iff_eq_empty.mp n
    have g : segs Q.core Q.band=0 := by simp [e,segs,edges]
    omega

theorem unit_if_low (a : Q.y=0) (d : Q.data.D ≤ 1) (i : Y) : Q.len i ≤ 1 := by
  have u := Q.long_penalty a
  by_contra! t
  have h : 0 < Q.lines := card_pos.mpr ⟨i,Q.is_long.mpr t⟩
  omega

end Sector
end Hex.Honey
