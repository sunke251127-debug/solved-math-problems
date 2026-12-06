import Ascent.Count

namespace Ascent

/-- The data needed to count a nonbinary word by its increasing runs. -/
structure RunPartition (w : List Nat) where
  p : List Nat
  qs : List (List Nat)
  whole : w = p ++ qs.flatten
  binary : ∀ x ∈ p, x ≤ 1
  headLabels : p.toFinset = {0,1}
  tailLabels : ∀ x ∈ qs.flatten, 2 ≤ x
  avoids : AvoidsABA qs.flatten
  strict : ∀ q ∈ qs, q.Pairwise (· < ·)
  nonempty : ∀ q ∈ qs, q ≠ []
  runBound : qs.length ≤ w.length - w.toFinset.card + 2
  widthBound : ∀ u : List Nat, u.IsPrefix qs.flatten →
    (choices (p ++ u)).card ≤ w.length - w.toFinset.card + 4

end Ascent
