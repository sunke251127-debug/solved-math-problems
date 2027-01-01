import CombAtlas
import CombPress

/-! A single uniform realization theorem for all five comb profiles. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
open Radial.RookFive
variable {a b c d e : ℕ} {A B C U W : Multiset ℕ}

theorem five_combs
    (ha : Train 1 a A) (hb : Train 1 b B) (hc : Train 1 c C)
    (hd : Train 1 d U) (he : Train 1 e W)
    (m : a+1=x) (l : b+1=y) (o : c+1=x+y)
    (p : d+1=z) (q : e+1=x+z) (f : n=total x y z) :
    Produced n x y z (A+(B+(C+(U+W)))) := by
  have t : Request (fiveZones a b c d e) [a,b,c,d,e] (A+(B+(C+(U+W)))) := by
    have r := Request.cons (ha.permit g0 (le_refl a))
      (Request.cons (hb.permit g1 (le_refl b))
      (Request.cons (hc.permit g2 (le_refl c))
      (Request.cons (hd.permit g3 (le_refl d))
      (Request.cons (he.permit g4 (le_refl e)) Request.nil))))
    rw [add_zero] at r
    exact r
  obtain ⟨X,s,r⟩ := t.perform (five_grid _ _ _ _ _) marked.park
  have g := f
  unfold total at g
  have h : 189+35*([a,b,c,d,e] : List ℕ).sum=cells n := by
    simp only [List.sum_cons,List.sum_nil,cells]
    omega
  have k : 22+4*([a,b,c,d,e] : List ℕ).sum=degree n := by
    simp only [List.sum_cons,List.sum_nil,degree]
    omega
  rw [k] at s
  refine produce s (by omega) ?_
  intro z lt
  have u := r z lt
  rw [show base.toFinset.card=189 by rw [plan.size,formula];decide,
    h,show (fiveZones a b c d e).map Bay.port=places from rfl,
    show [a,b,c,d,e].length=5 from rfl,Bristle.calibration m l o p q f] at u
  omega

end Forests
end Hex.Honey
