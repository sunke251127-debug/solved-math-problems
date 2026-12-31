import TreeIntrinsic
import TrivialType
import TypeSpectrum

/-! Every nontrivial stabilizer at an order divisible by four acts freely on all non-root areas. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

theorem no_thirds (a : Optimal D.A (4*n+4)) : ¬Threefold D.A := by
  intro x
  have h : 3≤4*n+4 := by omega
  have t : PointGroup.Has D.A 3 (decide (ParityMotion true D.A D.A)) :=
    ⟨(PointGroup.third_size h a).mpr x,decide_eq_true_iff.symm⟩
  have d := (PointGroup.at_least_three h).mp ⟨_,a,t⟩
  unfold PointGroup.Allowed at d
  omega

theorem wheel_of_motion (a : Optimal D.A (4*n+4)) (x : ¬Asymmetric D.A) :
    ∃ p : D.Wheel, p.g.mirror=true ∨ (!tint p.g.turn)=true := by
  have z := card_pos.mpr D.flat.non
  by_cases y : Twofold D.A
  · obtain ⟨g,m,v⟩ := y
    exact ⟨⟨g,m.twice,by rw [funext g.action];exact v⟩,.inr m.switch⟩
  have r : ParityMotion true D.A D.A := by
    by_contra s
    exact x ((PointGroup.asymmetric_iff z).mp (PointGroup.bare_iff.mpr
      ⟨⟨y,D.no_thirds a⟩,s⟩))
  obtain ⟨g,h,w⟩ := r
  exact ⟨⟨g,g.mirror_square h z w,by rw [funext g.action];exact w⟩,.inl h⟩

namespace Wheel
variable {D} (p : D.Wheel)

theorem fixed_root (m : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    p.areaMap r=r :=
  (D.unique_gap a).unique (place_gap_one p.keep m a a (p.area r) g) g

theorem outside_root (m : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (s : p.g.mirror=true ∨ (!tint p.g.turn)=true) (n : i≠r) : p.areaMap i≠i := by
  have f := p.fixed_root m a g
  rcases s with t|t
  · exact fun e => n (p.one_region (by omega) a t f e)
  exact fun e => n (p.unique t (by omega) a f e)

end Wheel

end Hex.Honey.World
