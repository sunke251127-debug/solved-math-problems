import PairRanks
import PairOptions

/-! The sum of all nine type residues is one. Two exceptional residues would require a two-end or a standard four-end center. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem ledger (hk : 3≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) :
    PairOrder k ∨ (k%16=1 ∧ D.tag i=2) ∨ (k%16=12 ∧ D.tag i=0) := by
  have e := p.tag_residue hk a b c
  have t : D.tag i ∈ ([0,6,2,4,5,7,8,10,12] : List ℕ) := by
    have h := D.region_list hk a.2.2.1 a.2.2.2 i
    unfold Region.listed at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,tag]
    split_ifs <;> omega
  have r : D.qty 0%4+D.qty 6%4+D.qty 2%4+D.qty 4%4+D.qty 5%4+D.qty 7%4+
      D.qty 8%4+D.qty 10%4+D.qty 12%4=1 := by
    simp only [e]
    generalize D.tag i=x at t ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have u := D.optimal_options hk a.2.2.1 a.2.2.2
  rcases order_ledger hk r u with h|⟨y,z⟩|⟨y,z⟩
  · exact .inl h
  · rw [e] at z
    exact .inr (.inl ⟨y,by simpa using z⟩)
  rw [e] at z
  exact .inr (.inr ⟨y,by simpa using z⟩)

theorem outside (hk : 3≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) (j) (n : j≠i) : (D.figures j).basic := by
  by_contra m
  have r := D.rare hk a.2.2.1 a.2.2.2
  have hold (q : D.Wheel) (e : q.areaMap i=i) :
      ∀ v ∈ D.exceptions.erase i, q.areaMap v ∈ D.exceptions.erase i := by
    intro v u
    obtain ⟨ne,h⟩ := mem_erase.mp u
    have t := (mem_filter.mp h).2
    have l := D.region_list hk a.2.2.1 a.2.2.2 v
    have g := D.region_list hk a.2.2.1 a.2.2.2 (q.areaMap v)
    have z := q.preserves_tag hk a v
    refine mem_erase.mpr ⟨fun f => ne (q.area_action.injective (f.trans e.symm)),
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold Region.basic at t ⊢
    unfold Region.listed at l g
    unfold tag at z
    split_ifs at z <;> omega
  have w := p.count_four hk a b c (D.exceptions.erase i) (notMem_erase _ _) (hold _ b) (hold _ c)
  have h : j ∈ D.exceptions.erase i := mem_erase.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have z := card_pos.mpr ⟨_,h⟩
  have y := card_le_card (erase_subset i D.exceptions)
  omega

end PairAxes

end Hex.Honey.World
