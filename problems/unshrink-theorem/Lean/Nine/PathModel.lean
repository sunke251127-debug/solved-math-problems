import Nine.Basic

namespace Nine

/-- A ball of graph radius `radius` centered at vertex `pos` of path `path`. -/
structure Ball where
  path : Nat
  pos : Nat
  radius : Nat
deriving DecidableEq

def Ball.width (b : Ball) : Nat := 2*b.radius+1

def IsVertex (ts : List Nat) (i x : Nat) : Prop :=
  ∃ n, ts[i]? = some n ∧ x < n

/-- On the same path the coordinate distance is at most the radius exactly when
both displayed inequalities hold. -/
def Ball.Covers (b : Ball) (i x : Nat) : Prop :=
  b.path = i ∧ x ≤ b.pos+b.radius ∧ b.pos ≤ x+b.radius

/-- Widths `2m-1, 2m-3, ..., 1` encode the round order. The ball of radius
`r` is ignited in round `m-r`, and reaches all vertices within distance `r`. -/
def BurnsIn (m : Nat) (ts : List Nat) : Prop :=
  ∃ balls : List Ball, (balls.map Ball.width).Perm (odds m) ∧
    (∀ b ∈ balls, IsVertex ts b.path b.pos) ∧
    ∀ i x, IsVertex ts i x → ∃ b ∈ balls, b.Covers i x

end Nine
