import HarborSeam

/-! Every order uses the same right-hand suffix once a usable contact has been certified. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Frontier

structure Origin (A : Finset Pt) (k : ℕ) : Prop where
  low : 3≤k
  tile : Ready A (H k) k 0

theorem origin_of {h n m d : ℕ} {T : QuotientData h n m d} {C : List Pt}
    {M : Matrix m} (s : TrineSeed T C M o k) (hk : 3≤k) (e : h=H k) :
    Origin (translated C.toFinset (-o)) k := by
  refine ⟨hk,?_⟩
  rw [← e]
  refine ⟨_,s.tile.origin,?_⟩
  change shift (-o) T.inside=_
  rw [s.sites,shift_area]

theorem Origin.bound (a : Origin A k) : lineEnd (areaOf A) 0 := by
  obtain ⟨P,z,e⟩ := a.tile
  exact e ▸ z.last

theorem ready_opt {n : ℕ} (a : Ready A (H k+35*n) (k+4*n) o) (hk : 3≤k) :
    Optimal A (k+4*n) := by
  obtain ⟨P,z,e⟩ := a
  apply z.attains e (by omega)
  rw [formula,formula]
  unfold sizeFormula
  split_ifs <;> omega

theorem Origin.opt (a : Origin A k) : Optimal A k := ready_opt (n:=0) a.tile a.low

theorem Origin.good (a : Origin A k) : Good A := ⟨k,a.low,a.opt⟩

theorem shared_suffix (k n : ℕ) :
    ∃ S o, Suffix S ∧ 12≤o.1 ∧
      ∀ A, Origin A k → Ready (A ∪ S) (H k+35*(n+1)) (k+4*(n+1)) o := by
  induction n with
  | zero =>
    refine ⟨slab,rise,⟨Subset.rfl,fun x m e => (e m).elim⟩,le_rfl,?_⟩
    intro A a
    have z := a.tile.extend
    rw [show translated slab 0=slab by simp [translated],add_zero] at z
    exact z
  | succ n ih =>
    obtain ⟨S,o,w,m,h⟩ := ih
    refine ⟨_,rise+o,w.more m,by simp only [Prod.fst_add,rise];omega,?_⟩
    intro A a
    have z := (h A a).extend
    rw [union_assoc] at z
    rw [Nat.mul_succ 35 (n+1),Nat.mul_succ 4 (n+1),← Nat.add_assoc,← Nat.add_assoc]
    exact z

theorem extension (k n : ℕ) :
    ∃ S, Suffix S ∧ ∀ A, Origin A k → Optimal (A ∪ insert 0 S) (k+4*(n+1)) := by
  obtain ⟨S,o,w,_,h⟩ := shared_suffix k n
  refine ⟨S,w,fun A a => ?_⟩
  have v : (0 : Pt) ∈ A := a.bound.1
  rw [union_insert,insert_eq_of_mem (mem_union_left _ v)]
  exact ready_opt (h A a) a.low

end Harbors

end Hex.Honey
