import RowStats

/-! Concatenation in the second coordinate permits rectangular subdivisions of long collision tables. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle

variable {L M N : List Panel} {m n p q : ℕ} {b : Bool}

theorem Charted.extend (a : Charted b L M m n) (t : Charted b L N p q) :
    Charted b L (M++N) (m+p) (n+q) := by
  have rt : countRows b L (M++N)=countRows b L M + countRows b L N := by
    clear a t
    induction L with
    | nil => simp [countRows]
    | cons x L h =>
      simp only [countRows,List.map_cons,List.sum_cons,List.filter_append,List.length_append] at h ⊢
      omega
  have fx : countFixed b L (M++N)=countFixed b L M + countFixed b L N := by
    clear a t rt
    induction L with
    | nil => simp [countFixed]
    | cons x L h =>
      simp only [countFixed,List.map_cons,List.sum_cons,List.filter_append,List.length_append] at h ⊢
      omega
  exact ⟨fun x i y j => (List.mem_append.mp j).elim (a.exact x i y) (t.exact x i y),
    by rw [rt,a.rows,t.rows],by rw [fx,a.fixed,t.fixed]⟩

end Grow.Saddle
end Hex.Honey
