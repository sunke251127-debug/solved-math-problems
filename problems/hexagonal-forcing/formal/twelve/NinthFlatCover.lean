import NinthCore
import NinthLeaves

/-! Coverage of the four profiles with three regions. The hypothesis
about a ten-terminal wing uses the full list of optimal clips. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

def HubBoards (S T Z : Stock) :=
  ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s S T

theorem flat_area (a : Optimal D.A 9) (d : (D.figures i).D=0)
    (q : (D.figures i).q≤10) : 2*(D.clip i).card+10=9*(D.figures i).q := by
  have h := D.region_list (by decide) a.2.2.1 a.2.2.2 i
  have e := (D.clip_card (D.optimal_compact (by decide) a i)).2
  unfold Region.listed at h
  omega

theorem three_regions {S W Z : Stock} (a : Optimal D.A 9)
    (d : D.NineFlat j i r t u)
    (marks : OnStock (AtTen S) tenList) (v : TailList S W)
    (hd : HubBoards W add6 Z) (he : HubBoards addP8 addP8 Z)
    (se : OnStock (Leads addP8 add6 Z 2 2) Grow.matchList)
    (es : OnStock (Leads add6 add6 Z 3 2) grid8) : Within Z D.A := by
  obtain ⟨x,y,ne,l,m,c,b,f,g,p,q,o⟩ := d
  unfold NineWidths at o
  have e : D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u := by
    apply D.join_whole (by decide) a x y ne
    have := D.flat_area a c (by omega)
    have := D.flat_area a b (by omega)
    have := D.flat_area a f (by omega)
    rw [formula,show sizeFormula 9=75 by decide]
    omega
  rcases o with ⟨j₁,i₁,r₁⟩|⟨j₁,i₁,r₁⟩|⟨j₁,i₁,r₁⟩|⟨j₁,i₁,r₁⟩
  · have s := D.ten_leaf (by decide) a (t:=t) (by simp [x.own]) i₁ b (by omega) marks
    exact D.four_centre a x.joint y.joint ne j₁ (by omega)
      (D.twin_leaves x y ne e (D.leaf_side (D.trim_optimal (by decide) a t) x s v)
        (D.bare_six a y r₁)) hd
  · exact D.four_centre a x.joint y.joint ne j₁ (by omega)
      (D.twin_leaves x y ne e (D.bare_eight a x i₁ b p) (D.bare_eight a y r₁ f q)) he
  · unfold gap at g
    exact by_chart a (D.double_zero (n:=2) l m ne (by omega))
      (D.twin_leaves x y ne e (D.bare_eight a x i₁ b p) (D.bare_six a y r₁))
      (match_six (D.optimal_compact (by decide) a j) j₁ c) se
  unfold gap at g
  exact by_chart a (D.double_zero (n:=3) l m ne (by omega))
    (D.twin_leaves x y ne e (D.bare_six a x i₁) (D.bare_six a y r₁))
    (D.eight_centre a j₁ c) es

end Hex.Honey.World
