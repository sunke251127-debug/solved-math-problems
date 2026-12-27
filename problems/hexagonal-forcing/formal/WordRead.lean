import WordBill
import BigRates

/-! Read the entire distribution using the list of amounts. All
statements here concern arbitrary admissible words or arbitrary
paths, with the local tests discharged in BigRates. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

open World

theorem large_rates : BigTests := ⟨ten_rates,dozen_rates⟩

theorem pass_next (q : L ≠ []) (d : ℕ) (v : Strip ℕ[X]) (j : ℕ) :
    readRest (0::d::L) true (meter v j)=
      readRest L true (meter (relay (plane d) X₀ v) j) := by
  cases L with
  | nil => contradiction
  | cons c L =>
    rw [readRest,readRest,Bool.not_true,Bool.not_false]
    simp only [innerPacket,if_true,Bool.false_eq_true,if_false,fold_inside,relay]

theorem pass_last (b : d≤3) (v : Strip ℕ[X]) (j : ℕ) :
    readRest [0,d] true (meter v j)=
      (shut X₀ (relay (plane d) X₀ v)).coeff j := by
  rw [readRest,readRest,Bool.not_true]
  simp only [innerPacket,endPacket,if_true,Bool.false_eq_true,if_false,fold_inside,
    fold_final,edge_right b,shut_bill,relay]

theorem pass_word (q : L ≠ []) (b : L.sum≤3) (v : Vec ℕ[X]) (h j : ℕ) :
    readRest (0::L.intersperse 0) true (meter (emit h v X₀) j)=
      (X₀^(h+4*L.length+L.sum+1)*finish (journey X₀ v L) X₀).coeff j := by
  induction L generalizing v h with
  | nil => contradiction
  | cons d L ih =>
    rw [List.sum_cons] at b
    have y : d≤3 := by omega
    cases L with
    | nil =>
      rw [show List.intersperse 0 [d]=[d] from rfl,pass_last y,plane_step y,close_emit]
      simp [journey]
    | cons c L =>
      rw [List.intersperse_cons₂,pass_next (by simp),plane_step y,
        ih (by simp) (by omega),show journey X₀ v (d::c::L)=journey X₀ (grow d v X₀) (c::L) from rfl]
      rw [show h+4+d+4*(c::L).length+(c::L).sum+1=
        h+4*(d::c::L).length+(d::c::L).sum+1 by
          simp only [List.length_cons,List.sum_cons];omega]

theorem read_full (p : 0<n) (l : W.length=n+1) (b : W.sum≤3)
    (t : k=3+4*n+W.sum) : readFull (W.intersperse 0)=readout k W := by
  cases W with
  | nil => simp at l
  | cons d W =>
    cases W with
    | nil => simp at l;omega
    | cons c W =>
      have a : d≤3 := by rw [List.sum_cons] at b;omega
      have y : (c::W).sum≤3 := by rw [List.sum_cons] at b;omega
      funext j
      rw [List.intersperse_cons₂,readFull]
      change readRest (0::(c::W).intersperse 0) true
        (foldBill (blockEnd (edge d)) (checkAt j))=_
      rw [fold_initial,edge_left a,pass_word (by simp) y,readout,series]
      rw [List.length_cons] at l
      rw [List.sum_cons] at t
      rw [show 2+d+4*(c::W).length+(c::W).sum+1=k by omega]

end Hex.Honey.Charge

namespace Hex.Honey.World
open Charge
set_option autoImplicit false
variable {W : List ℕ} {k : ℕ} (D : World)

theorem reading_law (s : SingleSix) (hk : 7≤k) (a : Optimal D.A k)
    (q : ∀ i, D.PathSite i) (p : D.Reading ((k-3)/4) W) :
    frequency D.A=readout k W := by
  obtain ⟨l,b⟩ := p.exact (by omega) a
  exact (D.read_word s large_rates hk a q p).trans
    (read_full (by omega) l (by omega) (by omega))

end Hex.Honey.World
