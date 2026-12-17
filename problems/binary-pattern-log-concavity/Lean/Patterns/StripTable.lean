import Patterns.StripPoly

/-! Use the inclusion-exclusion identity at integer inputs. There
are no layers beyond the number of slots, and layers with shift past
the length can be dropped regardless of that number. -/

noncomputable section
namespace Patterns.Weighted.Strip.Cert
open Finset LongRow

def coefficient (n p s r d j : ℕ) : ℤ :=
  (-1:ℤ)^(d-j) * d.choose j * (r-j).choose d * Grid.bin p (n+1) d (s+r-2*j)

def part (n p s r d : ℕ) :=
  accum (fun j => mono j (coefficient n p s r d j)) (min d (r-d)+1)

def inner (n p s r : ℕ) :=
  accum (part n p s r) (r+1)

def count (p e n r s : ℕ) :=
  plus (inner n p s r)
    (if e=0 ∨ r=0 then [] else inner n p s (r-1))

variable (z : ℝ)

theorem bin_cast (n p d k : ℕ) :
    (Grid.bin p (n+1) d k:ℝ)=shifted n k (p*d) := by
  rw [Grid.bin_eq,Grid.chooseAt,shifted,mul_comm p d,Nat.add_sub_cancel]
  split_ifs <;> first | omega | simp

theorem value_part (n p s r d : ℕ) :
    value z (part n p s r d)=layer z n (p*d) s r d := by
  rw [part,value_accum,layer]
  apply Eq.trans _ (sum_subset (s₁:=range (min d (r-d)+1)) (s₂:=range (d+1))
    (range_mono (by omega)) ?_)
  · refine sum_congr rfl (fun j _ => ?_)
    rw [value_mono,coefficient,term,Int.cast_mul,bin_cast]
    push_cast
    ring
  intro j hj hv
  rw [mem_range] at hj
  rw [mem_range] at hv
  simp [term,Nat.choose_eq_zero_of_lt (by omega : r-j < d)]

theorem value_inner (m : Model) (n p s r : ℕ) (hp : 1 ≤ p) :
    value m.z (inner n p s r)=plain m p r n s := by
  have hg : n < p*(n+r+1) := by nlinarith
  rw [inner,value_accum,plain,bare_eq_table _ _ _ _ _ _ _ hp hg,table]
  simp only [value_part,zero_add]
  apply sum_subset (range_mono (by omega : r+1 ≤ n+r+1))
  intro d _ hd
  rw [mem_range] at hd
  exact sum_eq_zero (fun j _ => by simp [term,Nat.choose_eq_zero_of_lt (by omega : r-j < d)])

theorem value_count (m : Model) (n p s r e : ℕ) (hp : 1 ≤ p) (he : e ≤ 1)
    (hb : m.boundary=e) :
    value m.z (count p e n r s)=row m p s n r 0 := by
  rw [count,value_plus,value_inner m _ _ _ _ hp,row_decomp,hb]
  rcases (show e=0 ∨ e=1 by omega) with h|h
  · simp [h,value]
  by_cases hr : r=0
  · simp [hr,value]
  simp [hr,h,value_inner m _ _ _ _ hp]

end Patterns.Weighted.Strip.Cert
