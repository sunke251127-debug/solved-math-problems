import PortSphere
import Mathlib.Tactic.Positivity

namespace Screening.Ports
open Finset

lemma natSmall (d : ℕ) : d+1 ≤ 2^d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ];omega

theorem cubeScale {d s : ℕ} (hd : 4 ≤ d)
    (hs : (2^d)^d ≤ (d*(2^d)^2+1)*s) :
    2^(d^2-3*d) ≤ s := by
  have δ : 3*d ≤ d^2 := by nlinarith
  have u : d*(2^d)^2+1 ≤ 2^(3*d) := by
    calc
      _ ≤ (d+1)*(2^d)^2 := by
        rw [add_mul,one_mul]
        have h : 0 < (2^d)^2 := by positivity
        omega
      _ ≤ 2^d*(2^d)^2 := Nat.mul_le_mul_right _ (natSmall _)
      _ = _ := by rw [← pow_mul,←pow_add];congr 1;ring
  have w := hs.trans (Nat.mul_le_mul_right s u)
  rw [← pow_mul,← pow_two] at w
  have c : 2^(3*d)*2^(d^2-3*d) ≤ 2^(3*d)*s := by
    rw [← pow_add,Nat.add_sub_of_le δ]
    exact w
  exact Nat.le_of_mul_le_mul_left c (by positivity)

def sizes (d : ℕ) := (2*2^d)^d

lemma sizePower (d : ℕ) : sizes d = 2^(d^2+d) := by
  unfold sizes
  rw [mul_comm 2 (2^d),←pow_succ,←pow_mul]
  congr 1
  ring

lemma countPower (d : ℕ) : sizes d ^ d = 2^(d^3+d^2) := by
  rw [sizePower,←pow_mul];congr 1;ring

theorem leads {d s : ℕ} (hd : 4 ≤ d)
    (hs : (2^d)^d ≤ (d*(2^d)^2+1)*s) :
    2^(3*d^3-d^2) ≤ (sizes d ^ d)^2 * s^d ∧
    2^(4*d^3-4*d^2) ≤ (sizes d ^ d * s^d)^2 := by
  have h := Nat.pow_le_pow_left (cubeScale hd hs) d
  have t : 3*d ≤ d^2 := by nlinarith
  rw [countPower]
  constructor
  · refine le_trans ?_ (Nat.mul_le_mul_left _ h)
    rw [←pow_mul,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    rw [Nat.sub_mul]
    have e : (d^3+d^2)*2=2*d^3+2*d^2 := by ring
    have g : d^2*d=d^3 := by ring
    have j : 3*d*d=3*d^2 := by ring
    omega
  · refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)
    rw [←pow_mul,←pow_add,←pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    rw [Nat.sub_mul]
    have g : d^2*d=d^3 := by ring
    have j : 3*d*d=3*d^2 := by ring
    omega

theorem cap {d n b q : ℕ} (hd : 4 ≤ d) (hn : n = sizes d ^ d)
    (hb : b = sizes d) :
    let C := d*(2*n)*(b-1)
    let a := price n q C
    2*((n-1)+a)+2 ≤ 2^(d^3+3*d^2) ∧
      4*a+2 ≤ 2^(d^3+3*d^2) := by
  intro C a
  have bn : 0 < b := by rw [hb,sizePower];positivity
  have nn : 0 < n := by rw [hn,countPower];positivity
  have k : C + d*(2*n) = d*(2*n)*b := by
    unfold C
    rw [←Nat.mul_succ,show (b-1).succ=b by omega]
  have large : 4*n ≤ d*(2*n) := by nlinarith
  have order : 8*d*n*b ≤ 2^(d^3+3*d^2) := by
    have r : 8*d ≤ 2^(3+d) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left 8 ((Nat.le_succ _).trans (natSmall d))
    calc
      _ ≤ 2^(3+d)*n*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right n r)
      _ ≤ _ := by
        rw [hn,hb,countPower,sizePower,←pow_add,←pow_add]
        apply Nat.pow_le_pow_right (by decide : 0<2)
        nlinarith
  have w : 8*d*n*b = 4*(d*(2*n)*b) := by ring
  dsimp only [a,price]
  omega

theorem transfer {r d u v : ℕ} (hd : 4 ≤ d)
    (hr : r < 2^((d+1)^3+3*(d+1)^2))
    (hu : 2^(3*d^3-d^2) ≤ u) (hv : 2^(4*d^3-4*d^2) ≤ v) :
    r^3 ≤ u*2^(28*d^2) ∧ r^4 ≤ v*2^(40*d^2) := by
  have exp : (d+1)^3+3*(d+1)^2 ≤ d^3+9*d^2 := by nlinarith
  have h := hr.le.trans (Nat.pow_le_pow_right (by decide : 0<2) exp)
  constructor
  · refine (Nat.pow_le_pow_left h 3).trans (le_trans ?_ (Nat.mul_le_mul_right _ hu))
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  · refine (Nat.pow_le_pow_left h 4).trans (le_trans ?_ (Nat.mul_le_mul_right _ hv))
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
end Screening.Ports
