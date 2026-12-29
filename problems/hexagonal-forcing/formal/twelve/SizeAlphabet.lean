import BagDraw
import TrineBooks

/-! The cardinality of the bare cell set determines both numerical labels at any optimum of order at least three. The order-ten alphabet will be checked independently of geometry. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

def sizes := [1,5,6,8,10,13,15,20,25]

def ports : ℕ → ℕ
  | 1 => 2
  | 5 | 6 => 4
  | 8 => 5
  | 10 => 6
  | 13 => 7
  | 15 => 8
  | 20 => 10
  | 25 => 12
  | _ => 0

def defect : ℕ → ℕ
  | 1 | 6 => 2
  | 8 | 13 => 1
  | _ => 0

def lower (x : ℕ) := (ports x + 4*defect x + 1 - 6)/2

def layout (w : List ℕ) :=
  (w.map ports).sum=19+w.length ∧
  w.length=3+(w.map defect).sum ∧ (w.map lower).sum≤3

instance instLayout (w : List ℕ) : Decidable (layout w) := by
  unfold layout
  infer_instance

def shapeRows : List (List ℕ) :=
  [[5,10,25],[5,15,20],[10,10,20],[10,15,15],
   [5,8,10,15],[5,10,10,13],[8,10,10,10],
   [1,5,5,10,15],[5,5,6,10,10],[1,5,10,10,10]]

variable (D : World) {k : ℕ}

theorem labels (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    i.val.card ∈ sizes ∧ ports i.val.card=(D.figures i).q ∧
    defect i.val.card=(D.figures i).D := by
  have h := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at h
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  rcases h with ⟨q,d,x,y,z⟩|⟨y,x,h⟩
  · rw [e,x,y,z,q,d];decide
  rcases h with h|h|h|h|h|h|h|h <;>
    obtain ⟨q,d,z⟩ := h <;> rw [e,x,y,z,q,d] <;> decide

theorem tariff (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    lower i.val.card ≤ D.fee i := by
  have t := D.demand_pos hk a i
  rw [World.demand,← D.fee_cast hk a i] at t
  obtain ⟨_,q,d⟩ := labels D hk a i
  rw [lower,q,d]
  omega

theorem how_many (a : Optimal D.A 10) :
    Fintype.card D.Area ∈ [3,4,5] := by
  have hk : 3≤10 := by decide
  by_cases h : ∀ i, (D.figures i).D=0
  · rw [D.area_count_flat hk a h];decide
  push Not at h
  obtain ⟨i,g⟩ := h
  rw [D.trine_populations hk a (Nat.pos_of_ne_zero g)]
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Hex.Honey.Books
