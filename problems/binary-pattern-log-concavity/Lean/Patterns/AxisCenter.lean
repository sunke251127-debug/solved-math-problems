import Patterns.WeightedFamily

/-!
# Data for a single comparison of weighted word counts

The two shifts depend only on the orientation. Exposing the center and
the shifts here lets the finite row formulas use the same definitions
as the validity theorem without importing any global envelope estimates.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Family

structure Center where
  base : Bool
  start : Bool
  a : ℕ
  b : ℕ
  n : ℕ
  k : ℕ
  hp : 1 ≤ a+b
  hn : 1 ≤ n
  hk : 1 ≤ k

namespace Center

def p (c : Center) := c.a + c.b

def fits (c : Center) (P K : ℕ) : Prop := P ≤ c.p ∧ K ≤ c.k

/-- The score restriction is on the center. The neighbors use the
original row, including at the first retained score. -/
def row (c : Center) (z : ℝ) (i : ℕ) : ℝ :=
  count c.base c.start (c.a+1) (c.b+1) z c.n i

def gap (c : Center) (z : ℝ) : ℝ :=
  ((c.k:ℝ)+1) * (1 - c.row z (c.k-1) * c.row z (c.k+1) / c.row z c.k ^ 2)

def atWeight (c : Center) (z : ℝ) (hz : 0 ≤ z) : Family z :=
  ⟨c.base,c.start,c.a,c.b,c.hp,z,hz,le_rfl⟩

def ofFamily {Z : ℝ} (w : Family Z) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : Center :=
  ⟨w.base,w.start,w.a,w.b,n,k,w.hp,hn,hk⟩

end Center

end Patterns.Weighted.Axis

namespace Patterns.Weighted.Joint
open Axis

variable (c : Center)

def degreeShift : ℕ := if c.base && c.start then 1 else 0
def rowShift : ℕ := if c.base && !c.start then 1 else 0
def offset : ℕ := if c.base = c.start then 0 else 1
def boundary : ℕ := if c.base = c.start then 0 else 1

end Patterns.Weighted.Joint
