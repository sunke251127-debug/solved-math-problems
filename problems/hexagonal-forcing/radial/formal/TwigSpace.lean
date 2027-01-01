import TwigPack

/-! Only six separation tests are required at a node. All remain valid on shrinking any of the three subtrees. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

structure Space (g : Pose) (X Y Z : Finset Pt) : Prop where
  slot0 : freeAt (housing g) (attach g g0) X
  slot1 : freeAt (housing g) (attach g g1) Y
  slot2 : freeAt (housing g) (attach g g2) Z
  xy : Apart X Y
  xz : Apart X Z
  yz : Apart Y Z

theorem Space.smaller (v : Space g X Y Z) (d : X' ⊆ X) (q : Y' ⊆ Y) (s : Z' ⊆ Z) :
    Space g X' Y' Z' :=
  ⟨v.slot0.restrict (Subset.refl _) d,v.slot1.restrict (Subset.refl _) q,
    v.slot2.restrict (Subset.refl _) s,
    fun _ h _ m => v.xy _ (d h) _ (q m),
    fun _ h _ m => v.xz _ (d h) _ (s m),
    fun _ h _ m => v.yz _ (q h) _ (s m)⟩

theorem pack_map (g : Pose) (X Y Z : Finset Pt) :
    (packCells tile (unpack g X) (unpack g Y) (unpack g Z)).image g.chart.f =
    packCells (head g) X Y Z := by
  simp only [packCells,unpack,image_union,g.chart.recover]
  rw [funext g.action]
  rfl

theorem Space.credit (s : Space g X Y Z) (x : Pipe (attach g g0) X a)
    (y : Pipe (attach g g1) Y b) (z : Pipe (attach g g2) Z c) :
    Pipe g (packCells (head g) X Y Z) (1+a+b+c) := by
  have h := local_pack x.unpack y.unpack z.unpack s.slot0.back s.slot1.back s.slot2.back
    (carry_gap g.chart.inverse s.xy) (carry_gap g.chart.inverse s.xz)
    (carry_gap g.chart.inverse s.yz)
  have f := g.chart.branch_map h.rack.close
  rw [pack_map,funext g.action,show recolour (!tint g.turn) true=tint g.turn by
    simp [recolour]] at f
  exact ⟨f,by rw [← pack_map,card_image_of_injective _ g.chart.inj,h.mass]⟩

theorem gap_join (h : freeAt A g (packCells (head g) X Y Z)) (s : freeAt (housing g) r U)
    (d : U ⊆ packCells (head g) X Y Z) : freeAt (A ∪ head g) r U := by
  intro x m y v
  obtain ⟨l,p⟩ := mem_sdiff.mp m
  by_cases b : x ∈ (outlet g).area
  · exact s _ (mem_sdiff.mpr ⟨mem_union_left _ b,p⟩) _ v
  rcases mem_union.mp l with a|a
  · exact h _ (mem_sdiff.mpr ⟨a,b⟩) _ (d v)
  exact s _ (mem_sdiff.mpr ⟨mem_union_right _ a,p⟩) _ v

end Radial
end Hex.Honey
