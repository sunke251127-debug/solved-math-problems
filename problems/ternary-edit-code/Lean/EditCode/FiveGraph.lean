import EditCode.Model
import EditCode.Anchored
import EditCode.Color
import EditCode.Reduction

namespace EditCode.Five

abbrev Vertex := Fin 243

def digits (v : Vertex) : List Digit :=
  [v.val / 81, v.val / 27, v.val / 9, v.val / 3, v.val].map
      (fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

def first (v : Vertex) : Fin 3 := ⟨v.val / 81, by have := v.isLt; omega⟩

def matrix : Vector (Vector Bool 243) 243 :=
  Vector.ofFn fun a => Vector.ofFn fun b => decide (3 ≤ fastEditDistance (digits a) (digits b))

def edge (a b : Vertex) : Bool := matrix[a.val][b.val]

theorem edge_spec (a b : Vertex) : edge a b = decide (3 ≤ editDistance (digits a) (digits b)) := by
  simp only [edge, matrix, Vector.getElem_ofFn, fastEditDistance_eq]

theorem edge_symm {a b : Vertex} (h : edge a b = true) : edge b a = true := by
  simpa only [edge_spec, editDistance_comm (digits b) (digits a)] using h

theorem edge_irrefl (v : Vertex) : edge v v = false := by simp [edge_spec]

def anchors (s : Fin 3) := (List.finRange 243).filter (fun v => first v == s)
def residual (r : Nat) (vs : List Vertex) := Search.coloredClique edge vs.length r vs

def trySection (s : Fin 3) (k r : Nat) : Bool :=
  Anchored.search edge (residual r) (anchors s).length k (anchors s) (List.finRange 243)

theorem section_complete {c : List Vertex} (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b)))
    {s : Fin 3} {k r : Nat} (hcount : k ≤ (c.filter (fun v => first v == s)).length)
    (hlen : k+r ≤ c.length) : trySection s k r = true := by
  have hc' : c.Pairwise (fun a b => edge a b = true) :=
    hc.imp (fun {a b} h => (edge_spec a b).trans (decide_eq_true h))
  obtain ⟨A,B,hl,hs,ha,hb,hab,hA,_⟩ :=
    Anchored.split_hits (R := fun a b => edge a b = true) edge_symm _ hc' k hcount
  apply Anchored.complete edge (residual r) edge_symm edge_irrefl (Nat.le_refl _) ha
  · intro x hx
    exact List.mem_filter.mpr ⟨by simp, (hA x hx).2⟩
  · omega
  · exact hab
  · simp
  · intro us hsub
    exact Search.coloredClique_complete edge edge_symm edge_irrefl (Nat.le_refl _)
      hb hsub (by omega)

theorem upper_of_checks (check : ∀ s : Fin 3, trySection s 6 10 = false)
    {c : List Vertex} (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b))) :
    c.length ≤ 15 := by
  apply Nat.le_of_not_gt
  intro large
  have small (s : Fin 3) : symbolCount c first s ≤ 5 := by
    apply Nat.le_of_not_gt
    intro h
    have yes := section_complete hc (s := s) (k := 6) (r := 10) h (by omega)
    simp [check] at yes
  have sum := symbolCount_sum c first
  have := small 0
  have := small 1
  have := small 2
  omega

end EditCode.Five
