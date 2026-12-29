import Pulse26

/-! Uniform growth estimates with constants independent of both
lengths. A single gap in distance outweighs all boundary effects. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

theorem U_bounds (m d : ℕ) (p : 0<d) :
    24*U m*F d ≤ U (m+d) ∧ U (m+d) ≤ 29*U m*F d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have a := U_pos m
  have b := (F_size j).1
  have c := F_pos p
  have x := U_size m
  have y := F_size j
  rw [U_add]
  constructor <;> nlinarith

theorem F_bounds (m d : ℕ) (e : 0<m) (p : 0<d) :
    24*F m*F d ≤ F (m+d) ∧ F (m+d) ≤ 26*F m*F d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have u : F (m+1)≤26*F m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    have := F_size k
    rw [F_step k,Nat.succ_eq_add_one k]
    omega
  have a := F_pos e
  have b := (F_size j).1
  have c := F_pos p
  have x := F_size m
  have y := F_size j
  rw [F_add]
  constructor <;> nlinarith

theorem F_double (m d : ℕ) (e : 0<m) (p : 0<d) :
    24^2*F m*F d^2 ≤ F (m+2*d) ∧ F (m+2*d) ≤ 26^2*F m*F d^2 := by
  rw [two_mul,← add_assoc]
  have w := F_bounds m d e p
  have r := F_bounds (m+d) d (by omega) p
  have y := F_pos p
  constructor
  · apply le_trans _ r.1
    have z := mul_le_mul_of_nonneg_right w.1 y.le
    linarith
  apply le_trans r.2
  have z := mul_le_mul_of_nonneg_right w.2 y.le
  linarith

theorem larger_gap (a : ℕ) (e : 0<m) (p : 0<d) (q : d<j) :
    U (a+d)^2*F m < U a^2*F (m+2*j) ∧ U a^2*F (m+2*d) < U (a+j)^2*F m := by
  have u := F_mono.monotone (show d+1≤j by omega)
  have x := U_pos a
  have y := F_pos e
  have z := F_pos p
  have s : 29*F d<24*F j ∧ 26*F d<24*F j := by
    have := F_size d
    omega
  have b := F_pos (p.trans q)
  have c := U_pos (a+d)
  have v := U_pos (a+j)
  constructor
  · have w : U (a+d)<U a*(24*F j) :=
      (U_bounds a d p).2.trans_lt (by rw [mul_comm 29, mul_assoc];exact mul_lt_mul_of_pos_left s.1 x)
    calc
      _ < (U a*(24*F j))^2*F m := by gcongr
      _ = U a^2*(24^2*F m*F j^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (F_double m j e (p.trans q)).1 (sq_nonneg (U a))
  have w : U a*(26*F d)<U (a+j) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left s.2 x)
      ((show U a*(24*F j)=24*U a*F j by ring).le.trans (U_bounds a j (p.trans q)).1)
  calc
    _ ≤ U a^2*(26^2*F m*F d^2) :=
      mul_le_mul_of_nonneg_left (F_double m d e p).2 (sq_nonneg (U a))
    _ = (U a*(26*F d))^2*F m := by ring
    _ < _ := by gcongr

end Hex.Honey.Radial
