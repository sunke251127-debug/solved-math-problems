import AsterTable

/-! Short-arm slices partition the compatible quadruples in their original order. -/
namespace Hex.Honey.Grow.Short21
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

def sectionAt (L : List Panel) := Aster.population (Desk12.mk L desk.b desk.c desk.d)
def Labels (L : List Panel) (z : List ℤ) := (sectionAt L).map shortKey=z

theorem Labels.add {L M : List Panel} {x y : List ℤ} (h : Labels L x) (k : Labels M y) :
    Labels (L ++ M) (x ++ y) := by
  unfold Labels sectionAt Aster.population Desk12.candidates pairCross sidePairs at *
  rw [List.flatMap_append,List.flatMap_append,List.map_append,List.map_append,h,k]

end Hex.Honey.Grow.Short21
