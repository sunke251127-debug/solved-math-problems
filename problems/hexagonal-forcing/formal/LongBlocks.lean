import LongBoard
import KeyChunks

/-! Check the keys in independent groups of panels. The final
concatenation uses no evaluation of the full list of layouts. -/
namespace Hex.Honey.Grow
variable {H : List Pt} {L M R : List Panel} {w : Bool} {u v : List ℤ}

def BlockKeys (w : Bool) (H : List Pt) (L R : List Panel) (u : List ℤ) :=
  (layouts w H L R).map localKey=u

theorem BlockKeys.add (a : BlockKeys w H L R u) (b : BlockKeys w H M R v) :
    BlockKeys w H (L++M) R (u++v) := by
  unfold BlockKeys layouts at *
  rw [List.flatMap_append,List.map_append,a,b]

theorem BlockKeys.make (a : BlockKeys w H L R u) {k : ℕ}
    (v : SoundStock k (layouts w H L R)) :
    IdentifiesList (layouts w H L R) u k := v.identify a

end Hex.Honey.Grow
