import Patterns.PathRatio
import Patterns.PathBin

/-! The binomial transform proof of Newton's inequality (Patterns.Newton),
now for all real edge weights including zero. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

private theorem strongLC_step {f : ℕ → ℝ} (hf : Ordered f) :
    Ordered (fun i => f i + f (i+1)) := by
  intro i j hij
  have hmiddle : f i * f (j+2) ≤ f (i+2) * f j := by
    rcases eq_or_lt_of_le hij with rfl | hij'
    · rw [mul_comm]
    · exact (hf i (j+1) (by omega)).trans (hf (i+1) j (by omega))
  nlinarith only [hmiddle, hf i j hij, hf (i+1) (j+1) (by omega)]

private def transform (f : ℕ → ℝ) (q t : ℕ) : ℝ :=
  ∑ i ∈ range (q+1), (q.choose i : ℝ) * f (t+i)

private theorem transform_succ (f : ℕ → ℝ) (q j : ℕ) :
    transform f (q+1) j = transform f q j + transform f q (j+1) := by
  simpa only [transform, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_comm j 1,
    Nat.add_comm 1] using Finset.sum_choose_succ_mul (fun i _ => f (j+i)) q

private theorem transform_strongLC {f : ℕ → ℝ} (hf : Ordered f) (q : ℕ) :
    Ordered (transform f q) := by
  induction q with
  | zero =>
    intro i j hij
    simpa [transform] using hf i j hij
  | succ q h =>
    simpa only [Ordered, transform_succ] using strongLC_step h

private theorem transform_column {f : ℕ → ℝ} (hf : Ordered f) (q : ℕ) :
    transform f q 0 * transform f (q+2) 0 ≤ transform f (q+1) 0 ^ 2 := by
  have h := transform_strongLC hf q 0 1 (by decide)
  simp only [transform_succ, Nat.reduceAdd] at *
  nlinarith only [h]

private theorem row_transform {h p D q : ℕ} (hp : p ≤ 1) (hD : h ≤ D) (hq : q ≤ D) :
    w.entry (h+p+D) (2*h+p) (D-q) =
      (D.choose q : ℝ) * transform (w.normalized h p D) q 0 := by
  rw [entry, w.extend (2*h+p) (h+p+D) _ (by omega)]
  unfold test
  rw [show h+p+D+1 = h+p+(D+1) by omega, sum_range_add]
  have hzero : (∑ m ∈ range (h+p), w.tile (2*h+p) m *
      ((h+p+D-m).choose (D-q):ℝ)) = 0 := by
    apply sum_eq_zero
    intro m hm
    have hm' := mem_range.mp hm
    rw [w.tile_zero _ _ (by omega), zero_mul]
  rw [hzero, zero_add]
  have shrink : range (q+1) ⊆ range (D+1) := range_mono (by omega)
  rw [← sum_subset (f := fun j => w.tile (2*h+p) (h+p+j) *
    ((h+p+D-(h+p+j)).choose (D-q):ℝ)) shrink (fun j hjD hj => by
    have hjD' := mem_range.mp hjD
    simp only [mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (show h+p+D-(h+p+j) < D-q by omega)])]
  simp only [transform, Nat.zero_add, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjq : j ≤ q := by simpa using mem_range.mp hj
  have hjD : j ≤ D := by omega
  have hcoeff := Nat.choose_mul (n := D) (k := q) hjq
  have hsym : (D-j).choose (q-j) = (D-j).choose (D-q) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at hcoeff
  have hcoeff' : (D.choose q : ℝ) * (q.choose j : ℝ) =
      (D.choose j : ℝ) * ((D-j).choose (D-q) : ℝ) := by exact_mod_cast hcoeff
  rw [← mul_assoc, hcoeff']
  rw [show h+p+D-(h+p+j) = D-j by omega]
  have hd : (D.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjD
  unfold normalized
  field_simp

theorem newton (n r s : ℕ) (hr : r ≤ n) (hrpos : 1 ≤ r) (hs : 1 ≤ s)
    (hsD : s < n-(r+1)/2) :
    w.entry n r (s-1) * w.entry n r (s+1) * ((s:ℝ)+1) * ((↑(n-(r+1)/2-s):ℝ)+1) ≤
      w.entry n r s ^ 2 * s * ↑(n-(r+1)/2-s) := by
  let h := r/2
  let p := r%2
  let D := n-(r+1)/2
  let q := D-s-1
  have hp : p ≤ 1 := by dsimp [p]; omega
  have hr' : 2*h+p = r := by dsimp [h,p]; omega
  have hn' : h+p+D = n := by dsimp [h,p,D]; omega
  have hD : h ≤ D := by dsimp [h,D]; omega
  have hqs : q+1 = D-s := by dsimp [q,D] at *; omega
  have hq : q+2 ≤ D := by dsimp [q,D] at *; omega
  have hq0 := w.row_transform (h := h) hp hD (show q ≤ D by omega)
  have hq1 := w.row_transform (h := h) hp hD (show q+1 ≤ D by omega)
  have hq2 := w.row_transform (h := h) hp hD hq
  have hqS : D-q = s+1 := by dsimp [q,D] at *; omega
  have hqS' : D-(q+1) = s := by omega
  have hqS'' : D-(q+2) = s-1 := by omega
  rw [hr', hn', hqS] at hq0
  rw [hr', hn', hqS'] at hq1
  rw [hr', hn', hqS''] at hq2
  have hy := transform_column (w.normalized_ordered hp (by dsimp [h,p]; omega) hD) q
  have hfac : D.choose (q+2) * D.choose q * (s+1) * (q+2) =
      D.choose (q+1)^2 * s * (q+1) := by
    have h1 := Nat.choose_succ_right_eq D q
    have h2 := Nat.choose_succ_right_eq D (q+1)
    rw [hqS] at h1
    rw [hqS'] at h2
    calc
      _ = (D.choose q * (s+1)) * (D.choose (q+2) * (q+2)) := by ring
      _ = _ := by rw [← h1,h2]; ring
  have hfac' : (D.choose (q+2):ℝ) * D.choose q * ((s:ℝ)+1) * ((q:ℝ)+2) =
      (D.choose (q+1):ℝ)^2 * s * ((q:ℝ)+1) := by exact_mod_cast hfac
  have hscale : 0 ≤ (D.choose (q+1):ℝ)^2 * s * ((q:ℝ)+1) := by positivity
  have hreal : (w.entry n r (s-1):ℝ) * w.entry n r (s+1) * ((s:ℝ)+1) * ((q:ℝ)+2) ≤
      (w.entry n r s:ℝ)^2 * s * ((q:ℝ)+1) := by
    rw [hq2,hq0,hq1]
    calc
      _ = ((D.choose (q+2):ℝ) * D.choose q * ((s:ℝ)+1) * ((q:ℝ)+2)) *
          (transform (w.normalized h p D) q 0 *
            transform (w.normalized h p D) (q+2) 0) := by ring
      _ ≤ _ := by
        rw [hfac']
        convert mul_le_mul_of_nonneg_left hy hscale using 1
        ring
  change w.entry n r (s-1) * w.entry n r (s+1) * ((s:ℝ)+1) * ((↑(D-s):ℝ)+1) ≤
      w.entry n r s ^ 2 * s * ↑(D-s)
  rw [← hqs, Nat.cast_add, Nat.cast_one, add_assoc (q:ℝ) 1 1, one_add_one_eq_two]
  exact hreal

end Law
end Patterns.EdgePath
