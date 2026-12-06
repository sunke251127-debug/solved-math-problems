import EditCode.FivePacked

namespace EditCode.Five.Packed

def finish (r : Nat) (pool : List Vertex) : Bool :=
  if r = 5 then Search.containsClique edge pool.length r pool
  else Search.coloredClique edge pool.length r pool

def suffix (s : Fin 3) (i : Nat) : List Vertex := (anchors s).drop i

def sectionCheck (s : Fin 3) (k r : Nat) : Bool :=
  Anchored.search edge (finish r) 81 k (anchors s) (List.finRange 243)

theorem joinBranches {n k r : Nat} {v : Vertex} {tail common : List Vertex}
    (take : Anchored.search edge (finish r) n k (tail.filter (edge v)) (common.filter (edge v)) = false)
    (skip : Anchored.search edge (finish r) n (k+1) tail common = false) :
    Anchored.search edge (finish r) (n+1) (k+1) (v :: tail) common = false := by
  simp [Anchored.search, take, skip]

end EditCode.Five.Packed
