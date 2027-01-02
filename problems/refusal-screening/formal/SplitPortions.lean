import SplitTest

/-! Combining independently checked subtrees. -/
namespace Screening.Split.Packet

def Passed (c : Test) : Prop := ∃ t, run c t = true

def low (c : Test) (i : Ix) : Test := fun p => c (plug 0 p i)
def high (c : Test) (i : Ix) : Test := fun p => c (inc 1 p i)
def side (c : Test) (i j : Ix) (strict : Bool) : Test :=
  fun p => c (bump (number strict.toNat) p i j)

theorem split_at {c : Test} (i : Ix) (l : Passed (low c i)) (r : Passed (high c i)) :
    Passed c := by
  obtain ⟨a,u⟩ := l
  obtain ⟨b,v⟩ := r
  exact ⟨.shift i a b,Bool.and_eq_true_iff.mpr ⟨u,v⟩⟩

theorem ordered {c : Test} (i j : Ix) (s : Bool) (h : i ≠ j)
    (l : Passed (side c j i false)) (r : Passed (side c i j s)) : Passed c := by
  obtain ⟨a,u⟩ := l
  obtain ⟨b,v⟩ := r
  exact ⟨.order i j s a b,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by simp [h],u⟩,v⟩⟩

end Screening.Split.Packet
