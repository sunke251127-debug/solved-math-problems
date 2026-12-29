import NinthFlatCover
import NinthBendCover
import NonaCover

/-! Coverage of every optimum. The coordinates of a frame are
permitted to vary independently in the eight input lists. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {S T U V Z : Stock} {X : Finset Pt} {n w : ℕ}

theorem extend_leads (a : OnStock (Leads S T U n w) V)
    (b : ∀ X ∈ U, X ∈ Z) : OnStock (Leads S T Z n w) V :=
  fun X x => (a X x).mono b

theorem extend_hub (a : World.HubBoards S T U)
    (b : ∀ X ∈ U, X ∈ Z) : World.HubBoards S T Z :=
  fun s h => (a s h).mono b

theorem cover_nine (marks : OnStock (AtTen S) tenList) (tested : TailList S T)
    (hd : World.HubBoards T add6 Z) (he : World.HubBoards addP8 addP8 Z)
    (se : OnStock (Leads addP8 add6 Z 2 2) matchList)
    (es : OnStock (Leads add6 add6 Z 3 2) grid8)
    (fs : OnStock (Leads add6 addW Z 2 1) grid5)
    (sf : OnStock (Leads add5 addW Z 3 0) matchList)
    (sb : OnStock (Leads addV addW Z 3 0) matchList)
    (tr : ∀ A, Optimal A 9 → HasTriple A → Within Z A)
    (a : Optimal X 9) : Within Z X := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨X,M,flat_iff_holeFree.mpr a.1,m⟩
  by_cases d : D.forks 3=∅
  · have b := D.binary_of_no_triples (by decide) a d
    rcases D.ninth_binary a d with ⟨j,i,r,t,u,h⟩|⟨j,h⟩|⟨j,h⟩
    · exact D.three_regions a h marks tested hd he se es
    · exact D.five_regions a b h sb
    exact D.four_regions a b h fs sf
  obtain ⟨t,u⟩ := nonempty_iff_ne_empty.mpr d
  exact tr X a ⟨D,rfl,t,u⟩

end Hex.Honey.Grow
