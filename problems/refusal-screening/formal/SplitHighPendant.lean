import SplitHighRegular
import SplitHighFactors
import SplitHighHeavyLeaves
import SplitHighTangents

/-! The leaf comparison for all t, c and all witness sizes. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem upper_R (f : Frame t c B h w) (q : Pendant t c h w D L Z) :
    2*B ≤ 3*D+2 := by
  have z := f.top
  have v := q.charge
  have r := q.top
  exact two_thirds f (by omega)

theorem has_room (f : Frame t c B h w) (q : Pendant t c h w D L Z)
    (big : 32 ≤ B) : Room B h D L Z := by
  have u := f.size_rel.2.1
  have g := upper_R f q
  have k := q.rest
  have r : B=D ∨ D+1 ≤ B := by omega
  refine ⟨by exact_mod_cast big,by exact_mod_cast (show 20 ≤ D by omega),
    by exact_mod_cast (show D ≤ B by omega),by exact_mod_cast q.low,
    by exact_mod_cast q.top,by positivity,by exact_mod_cast k,?_⟩
  rcases r with rfl|r
  · exact Or.inl (sub_self _)
  · right
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast r

theorem leaf_large (f : Frame t c B h w) (q : Pendant t c h w D L Z)
    (big : 32 ≤ B) :
    0 < leafPay (peak t c) h B D L Z := by
  have p := has_room f q big
  have r : 3*((B:ℚ)-D) ≤ B+2 := by
    have u : 2*(B:ℚ) ≤ 3*D+2 := by exact_mod_cast upper_R f q
    linarith only [u]
  have hc := f.cap
  have v := f.top
  have a := f.max
  have ch := q.charge
  rcases (show c=2 ∨ c=3 ∨ 4 ≤ c by omega) with rfl|rfl|k
  · rcases p.right with y|y
    · have b := q.low
      exact last_neighbour p (unit_scale f) y
        (by exact_mod_cast (show L=1 ∨ 2 ≤ L by omega))
    · have n : 2*(B:ℚ) ≤ 2*D+1+L := by
        exact_mod_cast (show 2*B ≤ 2*D+1+L by omega)
      exact light_leaf p (unit_scale f) y r (by linarith only [n])
  · have n : 3*(B:ℚ) ≤ 4*D+5 := by
      have := q.top
      exact_mod_cast (show 3*B ≤ 4*D+5 by omega)
    exact third_leaf p (factor_three f big) (by linarith only [n])
  · exact big_leaf p (factor_big f big k) r

theorem leaf : LeafTest := by
  intro t c B h w D L Z f p
  rcases lt_or_ge B 32 with b|b
  · exact finite_one f (by omega) p
  have hh := f.size_rel.2.2.2.1
  have dl := p.centre
  have h2 : (2:ℚ) < h := by exact_mod_cast (show 2 < h by omega)
  have hp : (0:ℚ) < h-1 := by linarith only [h2]
  have a := leaf_identity (D:=(D:ℚ)) (L:=(L:ℚ)) (Z:=(Z:ℚ))
    h2 (by exact_mod_cast (show 0 < D by omega)) (by exact_mod_cast p.top)
    (by positivity) (by exact_mod_cast p.rest) (peak t c) B w
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ hp.le
  rw [a]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr f.primary.1) (leaf_large f p b)

end Screening.Split.High
