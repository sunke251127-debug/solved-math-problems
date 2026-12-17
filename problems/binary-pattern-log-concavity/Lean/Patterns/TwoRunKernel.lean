import Patterns.TwoRunWeights

namespace Patterns.TwoRun

/-- A chain with no initial boundary term. Each entry records one exponent. -/
def tiled (p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => monomers p [0]
  | k+2 => monomers p (tiled p (k+1)) ++ (tiled p k).map (p + ·)

/-- Coefficients of a numerator times a negative binomial series. -/
def evalRow (w : List ℕ) (n k : ℕ) : ℕ :=
  (w.map (fun i => if i ≤ n then (n-i).choose k else 0)).sum

/-- Row j with a separate binomial index k. The length n omits the final bit. -/
def row (p j n k : ℕ) : ℕ := evalRow (tiled p j) n k

end Patterns.TwoRun
