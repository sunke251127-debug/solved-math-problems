import OutpostOpposite
import OutpostUnique

/-! If the two main branches leave any mass over, a unique remaining binary attachment carries its entirety. Consequently its opposite reading is present in the original histogram. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {m : ℕ} {r : D.Area} {s v : D.Gate}

theorem positive_joint (hk : 3≤k) (a : Optimal D.A k)
    (x : u ∈ D.split.neighbors r) (w : D.breadth u r≠0) : u ∈ D.joint r := by
  letI : Nonempty D.Area := ⟨r⟩
  have p := D.area_pos u
  have g := (D.breadth_range hk a (D.at_area.mpr x)).2
  exact D.at_joint.mpr ⟨x,by omega⟩

theorem spare_cost (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (e : D.forks 3={t,s}) (n : t≠s) (z : D.massAt r=14)
    (o : D.breadth t r+D.breadth s r+14<D.A.card) :
    0<D.observed (D.breadth t r+D.breadth s r+14+2) := by
  have u := (D.at_joint.mp (D.root_near hk a p.pos (show t ∈ D.forks 3 by rw [e];simp))).1
  have w := (D.at_joint.mp (D.root_near hk a p.pos (show s ∈ D.forks 3 by rw [e];simp))).1
  have y := D.breadth_row hk a u
  have m : s ∈ (D.split.neighbors r).erase t := mem_erase.mpr ⟨n.symm,w⟩
  rw [← add_sum_erase _ _ u,← add_sum_erase _ _ m,z] at y
  let J := ((D.split.neighbors r).erase t).erase s
  have c : (∑ j ∈ J, D.breadth j r)≠0 := by unfold J;omega
  have l : ∃ j ∈ J, D.breadth j r≠0 := by
    by_contra! h
    exact c (sum_eq_zero h)
  obtain ⟨j,b,d⟩ := l
  obtain ⟨js,ji⟩ := mem_erase.mp b
  obtain ⟨jt,jw⟩ := mem_erase.mp ji
  have jh := D.positive_joint hk a jw d
  have g : (∑ i ∈ J, D.breadth i r)=D.breadth j r := by
    refine sum_eq_single_of_mem _ b ?_
    intro i h diff
    by_contra l
    obtain ⟨q,v⟩ := mem_erase.mp h
    obtain ⟨r,t⟩ := mem_erase.mp v
    exact diff (D.spare_unique hk a p e n (D.positive_joint hk a t l) jh r q jt js)
  have E := D.pair_away hk a e jt js jh
  have v := D.other_width hk a (t:=j) (m:=D.breadth j r) (by omega) (by omega)
    (Multiset.mem_map.mpr ⟨r,D.at_area.mpr jw,rfl⟩)
  unfold J at g
  rw [g] at y
  rw [show D.A.card-D.breadth j r=D.breadth t r+D.breadth s r+14 by omega] at v
  exact D.read_positive hk a v

end World
end Hex.Honey
