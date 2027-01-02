import GableBlade

/-! A chart for the actual centre and the two remaining sockets. A second chart may turn a verified packet into that centre. Both moves allow reflections. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Gable
variable {A B : Finset Pt} {Z : Stock}

def origin : Seat := (0,0)

def Pointing (Z W : Stock) (R : Triple) (U : List Pt) :=
  ∃ (B : List Pt) (s t : Seat) (g : Pose), aligned B (U++R.room) g=true ∧
    markFit s R.west g=true ∧ markFit t R.east g=true ∧ JoinsAt Z B s t branchW W

def Arrangement (Z W C : Stock) (R : Triple) :=
  ∀ U ∈ C, Disjoint U.toFinset R.room.toFinset →
    Apart U.toFinset (R.room.toFinset \ basePair.toFinset) → Pointing Z W R U

def Trip (Z W C : Stock) (R : Triple) (s t b : Seat) :=
  ∃ (E : Triple) (g : Pose), aligned E.room R.room g=true ∧
    markFit origin s g=true ∧ markFit E.west t g=true ∧ markFit E.east b g=true ∧
    Arrangement Z W C E

def Here (Z W C : Stock) (R : Triple) := Trip Z W C R origin R.west R.east
def There (Z W C : Stock) (R : Triple) := Trip Z W C R R.east R.west origin

theorem reverse {s t : Seat} {W Z V : Stock} {B : List Pt} (p : JoinsAt Z B s t V W) :
    JoinsAt Z B t s W V := by
  intro Y a y X b x h
  rw [union_right_comm]
  exact p _ b x _ a y h.symm

def Approved (Z : Stock) := ∀ E ∈ Z, Optimal E.toFinset 10

theorem saturated (h : Approved Z) (a : Optimal A 10) (w : Within Z B) (s : B ⊆ A) :
    Within Z A := by
  obtain ⟨E,b,t⟩ := w
  have v := (h _ b).2.2.2
  have q : B=A := by
    obtain ⟨g,l⟩ := Congruent.pose_iff.mp t
    apply eq_of_subset_of_card_le s
    rw [l,card_image_of_injective _ g.injective,a.2.2.2,v]
  exact ⟨E,b,q ▸ t⟩

end Grow.Gable
end Hex.Honey
