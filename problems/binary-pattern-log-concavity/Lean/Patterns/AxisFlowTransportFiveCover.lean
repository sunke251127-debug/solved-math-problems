import Patterns.AxisFlowTransportFiveMiddle

/-!
# Covering the interior and the adjacent integer line

For integer lengths the gap between X = Y+3 and X ≥ Y+4
contains no further case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_inside (hy : 1 ≤ Y) (hr : Y+4 ≤ X) : FiveMiddle X Y := by
  rcases le_total (4*(Y-1)) (X-5) with h|h
  · obtain ⟨u,v,hu,hv,hx',hy'⟩ :
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u+4*v ∧ Y=1+v :=
      ⟨X-5-4*(Y-1),Y-1,by linarith,by linarith,by ring,by ring⟩
    rw [hx',hy']
    exact five_dense hu hv
  obtain ⟨u,v,hu,hv,hx',hy'⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+4*u+v ∧ Y=1+u+v :=
    ⟨(X-Y-4)/3,Y-1-(X-Y-4)/3,by linarith,by linarith,by ring,by ring⟩
  rw [hx',hy']
  exact five_sparse hu hv

theorem five_cover (hx : 5 ≤ s+q) (ht : 1 ≤ t) (hr : t+3 ≤ s+q) :
    FiveMiddle ((s:ℝ)+q) t := by
  rcases lt_or_eq_of_le hr with h|h
  · exact five_inside (by exact_mod_cast ht) (by exact_mod_cast (by omega : t+4 ≤ s+q))
  have ha : 5 ≤ (s:ℝ)+q := by exact_mod_cast hx
  have hb : (t:ℝ)+3 = (s:ℝ)+q := by exact_mod_cast h
  obtain ⟨u,hu,hx',hy'⟩ : ∃ u : ℝ, 0 ≤ u ∧ (s:ℝ)+q=5+u ∧ (t:ℝ)=2+u :=
    ⟨(s:ℝ)+q-5,by linarith,by ring,by linarith⟩
  rw [hx',hy']
  exact five_last hu

end Patterns.Weighted.AxisFlow
