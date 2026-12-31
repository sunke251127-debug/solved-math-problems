import Fixed3A
import Fixed3B
import Fixed3C
import Fixed3D
import PortOrder12
import PathCriterion

/-! Place the two arms simultaneously in a chart of the central 22-cell clip. The only input required from a concrete arm catalogue is local coverage. -/
namespace Hex.Honey.World
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {e : Bool} {B V Z : Stock} {A : List Pt} {L : List Seat}
  {c : Bool} {F : Chart c} {s f : Seat}
namespace OffsetPair
variable {D} (x : D.OffsetPair j e)

theorem layout (a : Optimal D.A 12) (z : D.Binary)
    (b : x.right.Represents B) (v : TailList B V)
    (E : D.clip j=A.toFinset.image F.f)
    (o : D.Display j x.first F s) (q : D.Display j x.second F f)
    (l : JoinsAt Z A s f addW V) : Within Z D.A := by
  obtain ⟨X,ix,g⟩ := D.centre_side12 a z x.left o
  obtain ⟨Y,iy,d⟩ := x.right.in_frame z (D.trim_optimal (by decide) a _) q b v
  have dx : Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← o.2,← g]
    exact x.left.away z
  have dy : Apart (A.toFinset \ (Seat.cap f).toFinset) (turned f Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← q.2,← d]
    exact x.right.away z
  have both := x.left.opposite x.right z x.diff
  rw [g,d] at both
  obtain ⟨C,r,t⟩ := l _ ix dx _ iy dy (Apart.back F both)
  have all := x.left.cover12 x.right a x.center x.width z x.diff
  exact ⟨C,r,t.trans ⟨c,F,by rw [all,E,g,d,image_union,image_union]⟩⟩

theorem seats (a : Optimal D.A 12) (z : D.Binary)
    (b : x.right.Represents B) (v : TailList B V)
    (E : D.clip j=A.toFinset.image F.f)
    (o : ∀ i ∈ D.joint j, ∃ s ∈ L, D.Display j i F s)
    (l : PathSeats A L V Z) : Within Z D.A := by
  obtain ⟨s,h₀,h₁⟩ := o _ x.left.link
  obtain ⟨f,h₂,h₃⟩ := o _ x.right.link
  obtain ⟨_,_,U,ds,df,eq,w⟩ := l _ h₀ _ h₂ (D.displayed_ne h₁ h₃ x.diff)
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have u := same_iff.mp eq
    rw [map_list] at u
    rw [E,← image_image,funext U.action,u]
  exact x.layout a z b v im (D.show_move h₁ ds) (D.show_move h₃ df) w

theorem cover (a : Optimal D.A 12) (z : D.Binary)
    (b : x.right.Represents B) (v : TailList B V)
    (m0 : PathSeats best3_0 Fixed3A.sites V Z)
    (m1 : PathSeats best3_1 Fixed3B.sites V Z)
    (m3 : PathSeats best3_3 Fixed3D.sites V Z) : Within Z D.A := by
  obtain ⟨L,t,c,F,E⟩ := coverage3 remaining3 (D.six_optimal (by decide) a x.center)
  have hk : 3≤12 := by decide
  have g := D.target_three x.center
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl
  · exact x.seats a z b v E
      (D.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed hk a g.ge E.symm) m0
  · exact x.seats a z b v E
      (D.read_displays Fixed3B.identified Menu3B.checked Fixed3B.placed hk a g.ge E.symm) m1
  · exact x.seats a z b v E
      (D.read_displays Fixed3C.identified Menu3C.checked Fixed3C.placed hk a g.ge E.symm) (by simp [PathSeats,Fixed3C.sites])
  · exact x.seats a z b v E
      (D.read_displays Fixed3D.identified Menu3D.checked Fixed3D.placed hk a g.ge E.symm) m3

end OffsetPair

end Hex.Honey.World
