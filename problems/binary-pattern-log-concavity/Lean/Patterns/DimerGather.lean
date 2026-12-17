import Patterns.DimerOdd
import Patterns.GridTwo
import Patterns.GridThree
import Patterns.GridFourBare
import Patterns.GridFourEdge

/-! Combine the integer checks and the reduction to two choices.
All unused factors are absorbed one at a time. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {p h : ℕ} {z a b : ℝ} {s : List ℝ} {X Y : Coeffs} {us : List Grid.Corner}

theorem pair_padded (hp : 3 ≤ p) (ha : Interval a) : Padded (pair p a) := by
  have hx : Cone p 2 2 (Grid.two 0 4) (pair p a) :=
    two_plain (by decide) ha.1 (by norm_num; exact ha.2)
  rw [padded_iff]
  refine ⟨hx.kernel hp (by decide) Grid.two_plain_kernel,?_⟩
  simpa only [Int.cast_one] using hx.pad.tilt hp (by decide) (by decide) Grid.two_padded

theorem Remainder.absorb (hy : Remainder p Y) (hp : 3 ≤ p) (hx : Room X) : Room (X ⊛ Y) := by
  induction hy generalizing X with
  | empty => rwa [identity_right]
  | more ha _ ih =>
    rw [← Length.assoc]
    exact ih (hx.product (pair_padded hp ha))

theorem Related.room (hr : Related p h us X Y) (hp : 3 ≤ p) (hh : 3 ≤ h)
    (hk : Grid.Good (Grid.turn h (h-2)) us) (hs : Grid.Good (Grid.tilt h h 0) us)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Room (a • X+b • Y) := by
  obtain ⟨U,V,Z,hu,hv,hz,rfl,rfl⟩ := hr
  rw [← scale_product,← scale_product,← Length.add_left]
  exact hz.absorb hp (((hu.scale ha).add (hv.scale hb)).room hp hh hk hs)

theorem even_room (hp : 3 ≤ p) (hs : Bounded z s) (hl : 2 ≤ s.length) :
    Two (Pick p z s) Room := by
  intro X hx Y hy a b ha hb
  exact (hx.pairwise hy hs hl).room hp (by decide)
    Grid.four_edge_kernel Grid.four_edge_slope ha hb

theorem odd_room (hp : 3 ≤ p) (hs : Bounded z s) (hl : 1 ≤ s.length) :
    Two (PickOdd p z s) Room := by
  intro X hx Y hy a b ha hb
  rcases hx.pairwise hy hs hl with ht|⟨U,V,ht,rfl,rfl⟩
  · exact ht.room hp (by decide) Grid.three_edge_kernel Grid.three_edge_slope ha hb
  rw [← right_scale,← right_scale,← Length.add_right,Length.comm]
  exact (ht.room hp (by decide) Grid.four_edge_kernel Grid.four_edge_slope ha hb).product
    (padded_of_slope (slope_step p) (step_kernel p))

theorem Hull.regular {S : Coeffs → Prop} (hx : Hull S X) (ht : Two S Room) :
    Kernel X ∧ Slope X := by
  have hk : Two S Kernel := fun A hA B hB u v hu hv => (ht A hA B hB u v hu hv).reg
  exact ⟨hx.kernel hk,hx.slope hk (fun A hA B hB u v hu hv => (ht A hA B hB u v hu hv).slope)⟩

theorem plain_even (hp : 3 ≤ p) (hs : Bounded z s) (hl : 2 ≤ s.length) :
    Room (batch p z s) := by
  obtain _|⟨a,s⟩ := s
  · simp at hl
  obtain _|⟨b,s⟩ := s
  · simp at hl
  rw [batch,batch,← Length.assoc]
  exact hs.tail.tail.all.absorb hp ((lift_double p hs.head hs.tail.head).room hp
    (by decide) Grid.four_plain_kernel Grid.four_plain_slope)

theorem plain_odd (hp : 3 ≤ p) (hs : Bounded z s) (hl : 1 ≤ s.length) :
    Room (step p ⊛ batch p z s) := by
  obtain _|⟨a,s⟩ := s
  · simp at hl
  rw [batch,← Length.assoc]
  exact hs.tail.all.absorb hp ((lift_short p hs.head).room hp
    (by decide) Grid.three_plain_kernel Grid.three_plain_slope)

end Patterns.Weighted.Dimer
