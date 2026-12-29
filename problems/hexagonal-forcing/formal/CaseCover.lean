import CenterCases

/-! Recognition for a given central tile, with the two marked ports.
No chosen perfect matching occurs in the catalogue data. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {L : List CenterCase}
variable {X : List Pt} {P : List Seat} {B : List (Seat × Seat)} {G : List Pose}

def Grow.Shows (L : List CenterCase) (X : List Pt) (B : List (Seat × Seat)) :=
  ∀ q ∈ B, ∃ r ∈ L, r.base=X ∧ r.west=q.1 ∧ r.east=q.2

namespace World
variable (D : World) {j : D.Area} {s f : Seat} {c : Bool} {F : Chart c}

theorem match_case (m : D.MiddleNode j) (E : D.clip j=X.toFinset.image F.f)
    (u v : D.Gate) (x : u ∈ D.joint j) (y : v ∈ D.joint j) (n : u≠v)
    (a : D.Display j u F s) (b : D.Display j v F f)
    (h : Shows L X B) {p : Seat × Seat} (q : p ∈ B) {U : Pose}
    (z : aligned X X U=true) (d : markFit p.1 s U=true) (e : markFit p.2 f U=true) :
    ∃ r ∈ L, D.Recognizes r := by
  obtain ⟨r,t,base,w,g⟩ := h _ q
  refine ⟨r,t,j,m,u,x,v,y,n,_,F.comp U.chart,?_,?_,?_⟩
  · rw [base]
    change D.clip j=X.toFinset.image (F.f ∘ U.chart.f)
    have l := same_iff.mp z
    rw [map_list] at l
    rw [E,← image_image,funext U.action,l]
  · rw [w]
    exact D.show_move a d
  rw [g]
  exact D.show_move b e

theorem show_case (m : D.MiddleNode j) (E : D.clip j=X.toFinset.image F.f)
    (o : ∀ i ∈ D.joint j, ∃ s ∈ P, D.Display j i F s)
    (l : SeatPairs X P B G) (h : Shows L X B) :
    ∃ r ∈ L, D.Recognizes r := by
  obtain ⟨t,u,ne,f⟩ := Finset.card_eq_two.mp m.2.1
  have x : t ∈ D.joint j := by rw [f];simp
  have y : u ∈ D.joint j := by rw [f];simp
  obtain ⟨_,i,g⟩ := o _ x
  obtain ⟨_,j,r⟩ := o _ y
  obtain ⟨p,q,U,_,z,e⟩ := l _ i _ j (D.displayed_ne g r ne)
  rcases e with ⟨d,e⟩|⟨d,e⟩
  · exact D.match_case m E t u x y ne g r h q z d e
  exact D.match_case m E u t y x ne.symm r g h q z d e

open Charge

theorem case_cover
    (m0 : Shows L best3_0 wideSeats0)
    (m1 : Shows L best3_1 wideSeats1)
    (m2 : Shows L best3_2 wideSeats2)
    (m3 : Shows L best3_3 wideSeats3)
    (a : Optimal D.A 11) : ∃ r ∈ L, D.Recognizes r := by
  obtain ⟨z,j,h⟩ := D.eleven_center a
  have y := z.six h.1
  have g := D.six_optimal (by decide) a y
  obtain ⟨_,w,c,F,e⟩ := coverage3 remaining3 g
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact D.show_case h e
      (D.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed (by decide) a
        (D.target_three y).ge e.symm) widePairs0 m0
  · exact D.show_case h e
      (D.read_displays Fixed3B.identified Menu3B.checked Fixed3B.placed (by decide) a
        (D.target_three y).ge e.symm) widePairs1 m1
  · exact D.show_case h e
      (D.read_displays Fixed3C.identified Menu3C.checked Fixed3C.placed (by decide) a
        (D.target_three y).ge e.symm) widePairs2 m2
  · exact D.show_case h e
      (D.read_displays Fixed3D.identified Menu3D.checked Fixed3D.placed (by decide) a
        (D.target_three y).ge e.symm) widePairs3 m3

end World
end Hex.Honey
