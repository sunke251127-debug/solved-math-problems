import TwigPose
import TwigLedger
import TwigMixed
import RadialPulse

/-! One 35-cell extension with three independently weighted new outlets. The two integer heights in the new internal pair depend only on the total of the three weights. -/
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

namespace Twig

def importsAt (g : Pose) (a b c : ℕ) : Loads :=
  [(tip (attach g g0),a),(tip (attach g g1),b),(tip (attach g g2),c)]

theorem imports_map (g : Pose) (a b c : ℕ) :
    importsAt g a b c=convey g.map (weights a b c) := by
  simp only [importsAt,attach_tip,convey,weights,List.map_cons,List.map_nil]

theorem imports_size (g : Pose) (a b c : ℕ) :
    loadSize (importsAt g a b c)=a+(b+c) := by
  simp [loadSize,importsAt]

theorem imports_live (g : Pose) (a b c : ℕ) :
    OnBoard (outer g 1 \ component ((outer g 1).erase (ahead g)) (tip g))
      (importsAt g a b c) := by
  rw [imports_map,← piece_map,ahead,tip,← funext g.action]
  have s : (piece.image g.chart.f).erase (g.chart.f (-2,0))=
      (piece.erase (-2,0)).image g.chart.f := by
    ext y
    obtain ⟨x,rfl⟩ := g.chart.onto y
    rw [in_image_iff,mem_erase,mem_erase,in_image_iff,g.chart.inj.ne_iff]
  rw [s,carry_component]
  intro r m
  obtain ⟨u,q,rfl⟩ := List.mem_map.mp m
  have h := off_seam a b c u q
  exact mem_sdiff.mpr ⟨(in_image_iff _).mpr (mem_sdiff.mp h).1,
    fun z => (mem_sdiff.mp h).2 ((in_image_iff _).mp z)⟩

theorem bank_at (g : Pose) (m a b c : ℕ) (t : Gauge) :
    bank (outer g 1) (tip g) ((tip g,m)::importsAt g a b c) t =
      4*t {2}+t {2+a}+t {2+b}+t {2+c}+t {24+(a+(b+c)),16+m} := by
  have h := bank_image g.chart piece 0 ((0,m)::weights a b c) t
  rw [funext g.action,piece_map,read_piece] at h
  rw [imports_map]
  exact h

end Twig
open Twig

theorem Step.read (p : Step A g) (l : OnBoard (A \ (outlet g).area) M)
    (a b c h : ℕ) (e : h=A.card+35+loadSize M+(a+(b+c))) (t : Gauge)
    (linear : LinearPair t) :
    value (A ∪ head g) (M++importsAt g a b c) t =
      value A ((tip g,35+(a+(b+c)))::M) t + 4*t {2} +
      t {2+a}+t {2+b}+t {2+c}+twin h (22+(a+(b+c))) t + t {2+A.card+loadSize M} := by
  have v := card_pos.mpr (show A.Nonempty from ⟨_,p.dock.left⟩)
  rw [← one_step,p.two_sides l (imports_live g a b c) t linear,imports_size,bank_at,
    twin,show 2+(22+(a+(b+c)))=24+(a+(b+c)) by omega,
    show 2+(h-(22+(a+(b+c))))=16+(A.card-1+loadSize M) by omega]
  omega

end Radial
end Hex.Honey
