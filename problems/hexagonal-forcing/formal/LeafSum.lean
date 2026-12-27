import RowGluing

/-! Exact boundary marginals for compatible local tables. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b : D.Block} {S T : Finset D.Area}

noncomputable def activeAt (t : D.Gate) (s : D.Block → Bool) : Bool := decide (D.lit t s)

@[simp] theorem when_active : D.activeAt t s=true ↔ D.lit t s := decide_eq_true_iff
@[simp] theorem when_cold : D.activeAt t s=false ↔ ¬D.lit t s := by
  simp [activeAt]

theorem same_active : D.activeAt t s=D.activeAt t g ↔ s t.val=g t.val := by
  rw [Bool.eq_iff_iff,D.when_active,D.when_active,lit,lit]
  exact (show ∀ x y z : Bool, (x=z ↔ y=z) ↔ x=y by decide) _ _ _

abbrev WeightFn := (D.Block → Bool) → ℕ
def LocalAt (A : Finset D.Block) (w : D.WeightFn) :=
  ∀ s g, Agrees A s g → w s=w g

noncomputable def yieldAt (i : D.Area) (t : D.Gate) (w : D.WeightFn) (b : Bool) :=
  ∑ s ∈ D.rows i, if D.activeAt t s=b then w s else 0

theorem leaf_sum (m : i ∈ S) (l : D.ties S i={t}) (P Q : D.WeightFn)
    (p : D.LocalAt (D.scope (S.erase i)) P) (q : D.LocalAt (D.sites i) Q) :
    (∑ s ∈ D.forms S, P s*Q s)=
      ∑ s ∈ D.forms (S.erase i), P s*D.yieldAt i t Q (D.activeAt t s) := by
  obtain ⟨e,y⟩ := D.split_rows m l
  rw [e,sum_image y,rowPairs,sum_filter,sum_product]
  refine sum_congr rfl (fun s _ => ?_)
  rw [yieldAt,mul_sum]
  refine sum_congr rfl (fun g _ => ?_)
  simp only [D.same_active]
  by_cases a : g t.val=s t.val
  · rw [if_pos a,if_pos a,p _ _ (D.unite_left l a),q _ _ (D.unite_right i s g)]
  rw [if_neg a,if_neg a,mul_zero]

theorem yield_sum (i : D.Area) (t : D.Gate) (w : D.WeightFn) :
    D.yieldAt i t w false + D.yieldAt i t w true = ∑ s ∈ D.rows i, w s := by
  rw [yieldAt,yieldAt,← sum_add_distrib]
  exact sum_congr rfl fun s _ => by cases D.activeAt t s <;> simp

theorem yield_hot (i : D.Area) (t : D.Gate) (w : D.WeightFn) :
    D.yieldAt i t w true=∑ s ∈ D.hot i t, w s := by
  simp only [yieldAt,hot,sum_filter,D.when_active]

theorem yield_cold (i : D.Area) (t : D.Gate) (w : D.WeightFn) :
    D.yieldAt i t w false=∑ s ∈ D.rows i \ D.hot i t, w s := by
  have e : D.rows i \ D.hot i t=(D.rows i).filter fun s => ¬D.lit t s := by
    ext s
    rw [hot,mem_sdiff,mem_filter,mem_filter]
    tauto
  rw [e,sum_filter]
  simp only [yieldAt,D.when_cold]

end Hex.Honey.World
