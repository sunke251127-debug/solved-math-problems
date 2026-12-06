import Ascent.CompactRecords
import Ascent.TransferSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Trunc

open Matrix PowerSeries
open scoped Matrix

namespace Ascent.CompactTransfer

open BlockInsertion CompactRecords
noncomputable section

/-- `b` currently unused smaller letters, `e` legal larger records.
    Equivalently the matrix coordinates in the text are (q,b) with q=b+e. -/
abbrev State (r : ℕ) := {s : Fin (r+1) × Fin (r+1) //
  0 < s.2.val ∧ s.1.val + s.2.val ≤ r}

def b {r} (s : State r) := s.val.1.val
def e {r} (s : State r) := s.val.2.val

def ofBE {r : ℕ} (b e : ℕ) (he : 0 < e) (hq : b+e ≤ r) : State r :=
  ⟨(⟨b,by omega⟩,⟨e,by omega⟩),he,hq⟩

@[simp] theorem b_ofBE {r x y : ℕ} (hy : 0 < y) (hq : x+y ≤ r) :
    b (ofBE x y hy hq) = x := rfl

@[simp] theorem e_ofBE {r x y : ℕ} (hy : 0 < y) (hq : x+y ≤ r) :
    e (ofBE x y hy hq) = y := rfl

private def dest {r} (s : State r) (d k j : ℕ) : State r :=
  let b' := b s - d + j
  let e' := e s + k + 1 - (j+1)
  if h : 0 < e' ∧ b' + e' ≤ r then ofBE b' e' h.1 h.2 else s

private theorem dest_spec {r} (s : State r) {d k j : ℕ}
    (hd : d ≤ b s) (hk : k ≤ d) (hj : j < e s+k) :
    b (dest s d k j) = b s-d+j ∧ e (dest s d k j) = e s+k+1-(j+1) := by
  have hs : b s + e s ≤ r := s.prop.2
  have h : 0 < e s+k+1-(j+1) ∧ (b s-d+j)+(e s+k+1-(j+1)) ≤ r := by omega
  simp only [dest,dif_pos h,b_ofBE,e_ofBE,and_self]

private def weight {r} (s : State r) (i d k : ℕ) :=
  (b s).choose d * coefficient d (i+1) k

private def stops {r} (s : State r) (i : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (b s+1), ∑ k ∈ Finset.range (b s+1), weight s i d k

private def edges {r} (s v : State r) (i : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (b s+1), ∑ k ∈ Finset.range (b s+1),
    ∑ j ∈ Finset.range (e s+k), if dest s d k j = v then weight s i d k else 0

private theorem edge_action {r} (s : State r) (i N : ℕ) :
    ∑ v : State r, edges s v i * count N (b v) (e v) =
      ∑ d ∈ Finset.range (b s+1), ∑ k ∈ Finset.range (b s+1),
        weight s i d k * ∑ j ∈ Finset.range (e s+k),
          count N (b s-d+j) (e s+k+1-(j+1)) := by
  classical
  simp only [edges,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : coefficient d (i+1) k = 0
  · simp [weight,h]
  · obtain ⟨h₁,h₂⟩ := dest_spec s (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
      (coefficient_bounds h).2 (Finset.mem_range.mp hj)
    rw [h₁,h₂]

private def shift (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => a i

private theorem shifted_product (a c : ℕ → ℕ) (L : ℕ) :
    ∑ v ∈ Finset.antidiagonal (L+1), shift a v.1 * shift c v.2 =
      ∑ i ∈ Finset.range L, a i * c (L-(i+1)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => shift a x * shift c y) (L+1)]
  rw [Finset.sum_range_succ' _ (L+1)]
  simp only [shift,zero_mul,Nat.add_zero]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self,mul_zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : L+1-(i+1) = (L-(i+1))+1 := by omega
  rw [he]

def stateCoeff {r} (s : State r) := shift (fun L => count L (b s) (e s))
def stopCoeff {r} (s : State r) := shift (stops s)
def edgeCoeff {r} (s v : State r) := shift (edges s v)

theorem matrix_recurrence {r} (s : State r) (n : ℕ) :
    stateCoeff s n = stopCoeff s n + ∑ v, ∑ a ∈ Finset.antidiagonal n,
      edgeCoeff s v a.1 * stateCoeff v a.2 := by
  cases n with
  | zero => simp [stateCoeff,stopCoeff,edgeCoeff,shift]
  | succ L =>
    change count L (b s) (e s) = stops s L +
      ∑ v, ∑ a ∈ Finset.antidiagonal (L+1),
        shift (edges s v) a.1 * shift (fun N => count N (b v) (e v)) a.2
    simp_rw [shifted_product]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range L)]
    simp_rw [edge_action]
    exact count_step L (b s) (e s)

def stateSeries {r} (s : State r) : PowerSeries ℚ := PowerSeries.mk (fun n => (stateCoeff s n : ℚ))
def stopSeries {r} (s : State r) : PowerSeries ℚ := PowerSeries.mk (fun n => (stopCoeff s n : ℚ))
def kernel (r : ℕ) : Matrix (State r) (State r) (PowerSeries ℚ) :=
  Matrix.of fun s v => PowerSeries.mk (fun n => (edgeCoeff s v n : ℚ))

@[simp] theorem state_coeff_zero {r} (s : State r) : coeff 0 (stateSeries s) = 0 := by
  simp [stateSeries,stateCoeff,shift]

@[simp] theorem state_coeff_succ {r} (s : State r) (L : ℕ) :
    coeff (L+1) (stateSeries s) = (count L (b s) (e s) : ℚ) := by
  simp [stateSeries,stateCoeff,shift]

theorem actual_solution (r : ℕ) :
    (stateSeries (r:=r)) = (1 - kernel r)⁻¹ *ᵥ stopSeries := by
  apply TransferSeries.from_coefficients (t := fun s v n => (edgeCoeff s v n : ℚ))
    (p := fun s n => (stopCoeff s n : ℚ)) (f := fun s n => (stateCoeff s n : ℚ))
  · intro i j
    simp [edgeCoeff,shift]
  · intro i n
    exact_mod_cast matrix_recurrence i n

private theorem weight_zero {r} (s : State r) {i d k : ℕ}
    (hd : d < b s+1) (hl : 2*r+1 < i+1) : weight s i d k = 0 := by
  have hbr : b s + e s ≤ r := s.prop.2
  have hz : coefficient d (i+1) k = 0 := by
    by_contra h
    have := (coefficient_bounds h).1
    omega
  simp [weight,hz]

private theorem short_support {r} (s : State r) (n : ℕ) (hl : 2*r+1 < n) :
    stopCoeff s n = 0 ∧ ∀ v, edgeCoeff s v n = 0 := by
  cases n with
  | zero => omega
  | succ i =>
    constructor
    · simp only [stopCoeff,shift,stops]
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro k _
      exact weight_zero s (Finset.mem_range.mp hd) hl
    · intro v
      simp only [edgeCoeff,shift,edges]
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro j _
      simp [weight_zero s (k := k) (Finset.mem_range.mp hd) hl]

private theorem coe_trunc_of_support (F : PowerSeries ℚ) (N : ℕ)
    (h : ∀ n, N ≤ n → coeff n F = 0) :
    ((trunc N F : Polynomial ℚ) : PowerSeries ℚ) = F := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i hn
    exact (h n (by omega)).symm

/-- All record states of this public finite matrix share a denominator with constant term 1. -/
theorem actual_rational (r : ℕ) :
    ∃ (q : Polynomial ℚ) (p : State r → Polynomial ℚ), q.coeff 0 = 1 ∧
      ∀ s, (q : PowerSeries ℚ) * stateSeries s = (p s : PowerSeries ℚ) := by
  let T : Matrix (State r) (State r) (Polynomial ℚ) :=
    Matrix.of fun s v => trunc (2*r+2) (kernel r s v)
  let P (s : State r) := trunc (2*r+2) (stopSeries s)
  have hT : Polynomial.coeToPowerSeries.ringHom.mapMatrix T = kernel r := by
    apply Matrix.ext
    intro s v
    change ((trunc (2*r+2) (kernel r s v) : Polynomial ℚ) : PowerSeries ℚ) = kernel r s v
    apply coe_trunc_of_support
    intro n hn
    simp [kernel, (short_support s n (by omega)).2 v]
  have hP : (fun s => (P s : PowerSeries ℚ)) = stopSeries := by
    funext s
    apply coe_trunc_of_support
    intro n hn
    simp [stopSeries,(short_support s n (by omega)).1]
  apply TransferSeries.rational_components T P stateSeries
  · intro s v
    simp [T,PowerSeries.coeff_trunc,kernel,edgeCoeff,shift]
  · rw [hT,hP]
    intro s n
    simp only [stateSeries,stopSeries,kernel,Matrix.of_apply,PowerSeries.coeff_mk]
    exact_mod_cast matrix_recurrence s n

end
end Ascent.CompactTransfer
