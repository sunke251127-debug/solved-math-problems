import RepeatWorld
import RepeatWhole
import RepeatPrivate
import RepeatShort
import RepeatSevere
import RepeatFork
import RepeatForkPrivate
import RepeatForkShort
import RepeatForkSevere

/-! The minimum number of directed-size queries for any number of erasures and corruptions. Every menu is specified explicitly. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

theorem bestWhole (r s : ℕ) :
    Minimum (Resilient Round0.hidden id r s) (price (r+2*s+1)) :=
  exact_threshold (Whole.exact_size _)

theorem bestPrivate (r s : ℕ) :
    Minimum (Resilient Round1.hidden id r s) (8*(r+2*s+1)) :=
  exact_threshold (Private.exact_size _)

theorem bestShort (r s : ℕ) :
    Minimum (Resilient Round2.hidden id r s) (6*(r+2*s+1)+(r+2*s+1)%2) :=
  exact_threshold (Short.exact_size _)

theorem bestSevere (r s : ℕ) :
    Minimum (Resilient Round3.hidden id r s) (9*(r+2*s+1)) :=
  exact_threshold (Severe.exact_size _)

theorem bestFork (r s : ℕ) :
    Minimum (KeepsProfiles Round0.hidden r s) ((7*(r+2*s+1)+1)/2) :=
  profile_threshold (Fork.exact_size _)

theorem bestForkPrivate (r s : ℕ) :
    Minimum (KeepsProfiles Round1.hidden r s) ((7*(r+2*s+1)+1)/2) :=
  profile_threshold (ForkPrivate.exact_size _)

theorem bestForkShort (r s : ℕ) :
    Minimum (KeepsProfiles Round2.hidden r s) (4*(r+2*s+1)) :=
  profile_threshold (ForkShort.exact_size _)

theorem bestForkSevere (r s : ℕ) :
    Minimum (KeepsProfiles Round3.hidden r s) (4*(r+2*s+1)) :=
  profile_threshold (ForkSevere.exact_size _)

end Books.Sections.Policy.Repetition
end Hex.Honey
