import MiddleNode
import LegMark
import LeafCoverage
import ReviewW
import SpursW
import SeatPairs

/-! Coverage by all 35-cell sides. In particular an end can be any
of the four admissible local optima, and the two central ports only
need to be distinct. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate}
set_option maxHeartbeats 1200000

theorem six_area (a : Optimal D.A 11) (q : D.StandardSix i) :
    (D.clip i).card=22 := by
  rw [(D.six_optimal (by decide) a q).2.2.2,formula]
  decide

theorem middle_arm (a : Optimal D.A 11) (z : D.Alternates)
    (m : D.MiddleNode j) (p : t ∈ D.joint j) :
    Nonempty (D.Leg j t 0 D.StandardSix) := by
  obtain ⟨h,r,x⟩ := D.pair_regions p
  have b := (z.opposite x p r).mpr m.1
  obtain ⟨u,c,e⟩ := z.pair b x
  have y : u ∈ D.joint h := by rw [e];simp
  obtain ⟨i,g,l⟩ := D.pair_regions y
  have n := (z.opposite y l g.symm).mp b
  have v : i ≠ j := by
    rintro rfl
    have eq : u=t := D.shared_gate r (D.at_joint.mp x).1 (D.at_joint.mp p).1
      (D.at_joint.mp y).1 (D.at_joint.mp l).1
    exact c (eq ▸ rfl)
  have s : D.joint i={u} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr l) (by rw [m.2.2 _ n v];simp)
  exact ⟨⟨h,i,u,p,x,b,⟨g,s,y,D.binary_joint z.binary y⟩,z.six n,n,
    D.six_area a (z.six n),v,r,c,e,D.binary_joint z.binary p⟩⟩

variable {A : List Pt} {L : List Seat} {Z : Stock}
variable {c : Bool} {F : Chart c} {s f : Seat}

theorem wide_side (a : Optimal D.A 11) (z : D.Alternates) (x : D.Leg j t 0 D.StandardSix)
    (o : D.Display j t F s) :
    ∃ X ∈ addW, x.cells=(turned s X).toFinset.image F.f := by
  have y := six_leaf D (by decide) a x.edge.own x.leaf.1
  exact x.in_frame z.binary (D.trim_optimal (by decide) a t) o
    (x.represents (by decide) a y add6_checked spurW) addW_checked

theorem wide_layout (a : Optimal D.A 11) (z : D.Alternates)
    (m : D.MiddleNode j) (x : D.Leg j t 0 D.StandardSix) (y : D.Leg j u 0 D.StandardSix)
    (ne : t ≠ u) (E : D.clip j=A.toFinset.image F.f)
    (o : D.Display j t F s) (q : D.Display j u F f)
    (l : JoinsAt Z A s f addW addW) : Within Z D.A := by
  obtain ⟨X,ix,g⟩ := D.wide_side a z x o
  obtain ⟨Y,iy,d⟩ := D.wide_side a z y q
  have dx : Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← o.2,← g]
    exact x.away z.binary
  have dy : Apart (A.toFinset \ (Seat.cap f).toFinset) (turned f Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← q.2,← d]
    exact y.away z.binary
  have both := x.separate y z.binary ne
  rw [g,d] at both
  obtain ⟨C,r,t⟩ := l _ ix dx _ iy dy (Apart.back F both)
  have all := x.all (p:=0) y (by decide) a rfl (by decide) (D.six_area a (z.six m.1)) z.binary ne
  exact ⟨C,r,t.trans ⟨c,F,by rw [all,E,g,d,image_union,image_union]⟩⟩

theorem wide_seats (a : Optimal D.A 11) (z : D.Alternates) (m : D.MiddleNode j)
    (E : D.clip j=A.toFinset.image F.f)
    (o : ∀ i ∈ D.joint j, ∃ s ∈ L, D.Display j i F s)
    (l : TwoSeats A L addW Z) : Within Z D.A := by
  obtain ⟨t,u,ne,h⟩ := Finset.card_eq_two.mp m.2.1
  have x : t ∈ D.joint j := by rw [h];simp
  have y : u ∈ D.joint j := by rw [h];simp
  obtain ⟨s,h₀,h₁⟩ := o _ x
  obtain ⟨f,h₂,h₃⟩ := o _ y
  obtain ⟨_,_,U,ds,df,eq,v⟩ := l _ h₀ _ h₂ (D.displayed_ne h₁ h₃ ne)
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have b := same_iff.mp eq
    rw [map_list] at b
    rw [E,← image_image,funext U.action,b]
  obtain ⟨x'⟩ := D.middle_arm a z m x
  obtain ⟨y'⟩ := D.middle_arm a z m y
  exact D.wide_layout a z m x' y' ne im (D.show_move h₁ ds) (D.show_move h₃ df) v

end Hex.Honey.World
