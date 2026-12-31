import Line000
import Line010
import Line100
import KeySplit

/-! Complete separation includes pairs in different families.
Each of the eight buckets has a separate bounded kernel test. -/
namespace Hex.Honey.Grow
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem unique_long11 : chars000.Nodup := by
  apply sparse_keys 20
  decide +kernel

def labels12 := chars100++chars010

def part12 (x : ℤ) : Fin 8 :=
  ⟨(x.toNat % 2147483647 / 4194304) % 8, Nat.mod_lt _ (by decide)⟩

private theorem by_part12 (L : List ℤ)
    (b : ∀ i, (L.filter fun x => part12 x == i).Nodup) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    have t := b (part12 x)
    rw [List.filter_cons_of_pos (by simp),List.nodup_cons] at t
    refine List.nodup_cons.mpr ⟨fun m => t.1 (List.mem_filter.mpr ⟨m,by simp⟩),ih ?_⟩
    intro i
    have a := b i
    rw [List.filter_cons] at a
    split at a
    · exact (List.nodup_cons.mp a).2
    exact a

private theorem unique_bit0 :
    (labels12.filter fun x => part12 x == 0).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit1 :
    (labels12.filter fun x => part12 x == 1).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit2 :
    (labels12.filter fun x => part12 x == 2).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit3 :
    (labels12.filter fun x => part12 x == 3).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit4 :
    (labels12.filter fun x => part12 x == 4).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit5 :
    (labels12.filter fun x => part12 x == 5).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit6 :
    (labels12.filter fun x => part12 x == 6).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem unique_bit7 :
    (labels12.filter fun x => part12 x == 7).Nodup := by
  apply sparse_keys 22
  decide +kernel

theorem unique_long12 : labels12.Nodup := by
  apply by_part12
  intro i
  have p : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
    revert i
    decide
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact unique_bit0
  · exact unique_bit1
  · exact unique_bit2
  · exact unique_bit3
  · exact unique_bit4
  · exact unique_bit5
  · exact unique_bit6
  · exact unique_bit7

end Hex.Honey.Grow
