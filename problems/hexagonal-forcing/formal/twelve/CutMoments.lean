import CutDetect

/-! Sums over all incidences, evaluated from one histogram. The statistic is on the original cell counts from sectionCells. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable {u v : Capsule}

noncomputable def score (D : World) (p : ℕ → ℕ) :=
  ∑ m ∈ range (D.A.card+1), tally D m * p m

def evalSide (p : ℕ → ℕ) (b : Capsule) := (b.2.2.map p).sum

theorem support : ∀ b ∈ album, ∀ m ∈ b.2.2, m≤84 := by decide +kernel

theorem eval_sum (p : ℕ → ℕ) (l : List ℕ) (h : ∀ m ∈ l, m≤84) :
    (∑ m ∈ range (84+1), l.count m * p m)=(l.map p).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have f := ih (fun m r => h m (List.mem_cons_of_mem _ r))
    have e : n ∈ range (84+1) := mem_range.mpr (Nat.lt_succ_of_le (h n (by simp)))
    simp only [List.count_cons,add_mul,sum_add_distrib,f,List.map_cons,List.sum_cons,
      beq_iff_eq,ite_mul,one_mul,zero_mul]
    simp [sum_ite_eq,e,add_comm]

theorem score_read (v : u ∈ album) (h : Exhibits D.A u.1) (p : ℕ → ℕ) :
    score D p=evalSide p u := by
  rw [score,h.1.2.2.2,formula,evalSide,← eval_sum p _ (support u v)]
  exact sum_congr rfl fun m _ => congrArg (· * p m) (entry_tally v h m)

theorem criterion {p : ℕ → ℕ} (w : (album.map (evalSide p)).Nodup)
    (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ score D p=score E p := by
  obtain ⟨u,r,g⟩ := exhibit_entry a
  obtain ⟨v,q,h⟩ := exhibit_entry b
  rw [score_read r g,score_read q h,same_tree_iff g h]
  exact ⟨fun e => congrArg (evalSide p) (List.inj_on_of_nodup_map album_nodup r q e),
    fun e => congrArg Prod.fst (List.inj_on_of_nodup_map w r q e)⟩

end Sections
end Hex.Honey.Books
