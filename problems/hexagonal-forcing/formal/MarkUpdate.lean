import OneRoot
import TreeMarks

/-! Bookkeeping for a single region. Only the opposite endpoint can
see the new message, and length is conserved exactly. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}

theorem next_aligned (a : D.Rooted r) (z : D.AlignedEnds S d₀)
    (p : t ∈ D.joint i) (g : D.freeEnds (S.erase i)=insert t W)
    (f : D.freeEnds S=W ∪ (D.joint i).erase t)
    (l : 0<w.length) (e : D.valence i t=1 ↔ w.odd=true) :
    D.AlignedEnds (S.erase i) (Function.update d₀ t w) := by
  intro j y u q b
  obtain ⟨o,h⟩ := mem_erase.mp y
  rw [g,mem_insert] at b
  by_cases v : u=t
  · subst u
    rw [Function.update_self]
    have n := a.weight t
    rw [D.neighbours_of a.binary p q o.symm,sum_pair o.symm] at n
    rw [← e]
    exact ⟨l,by omega⟩
  rw [Function.update_of_ne v]
  exact z _ h _ q (f.symm ▸ mem_union_left _ (b.resolve_left v))

theorem next_length (m : i ∈ S) (n : t ∉ W)
    (b : Disjoint W (D.joint i)) (f : D.freeEnds S=W ∪ (D.joint i).erase t)
    (g : D.freeEnds (S.erase i)=insert t W)
    (l : w.length=1+∑ u ∈ (D.joint i).erase t, (d₀ u).length) :
    D.treeLength (S.erase i) (Function.update d₀ t w)=D.treeLength S d₀ := by
  have e : (∑ u ∈ W, (Function.update d₀ t w u).length)=∑ u ∈ W, (d₀ u).length := by
    refine sum_congr rfl fun u r => ?_
    rw [Function.update_of_ne (show u ≠ t from fun h => n (h ▸ r))]
  rw [treeLength,treeLength,card_erase_of_mem m,g,sum_insert n,Function.update_self,
    l,e,f,sum_union (b.mono_right (erase_subset ..))]
  have := card_pos.mpr ⟨i,m⟩
  omega

def InOrder (i : D.Area) (t : D.Gate) (d : D.Gate → Mark) :=
  ∀ u ∈ (D.joint i).erase t, 0 < (d u).length ∧ (D.valence i u=0 ↔ (d u).odd=true)

def Sends (i : D.Area) (t : D.Gate) (d : D.Gate → Mark) (w : Mark) :=
  w.length=1+∑ u ∈ (D.joint i).erase t, (d u).length

structure Sent (i : D.Area) (t : D.Gate) (d : D.Gate → Mark) (w : Mark) : Prop where
  cost : D.Sends i t d w
  parity : D.valence i t=1 ↔ w.odd=true
  tests : Comparison (D.reply i t (D.weights d ((D.joint i).erase t))) w.vec
    (i ∉ D.hubs → D.MinimalNode i)

end Hex.Honey.World
