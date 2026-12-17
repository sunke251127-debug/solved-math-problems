import Patterns.LengthExcess

/-! Coordinates are the number of parts and the excess total
over one per part. Support is filled between opposite corners. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def grid (m : Coeffs) (s e : ℕ) := normalized m (s+e) s

variable {m : Coeffs} {s t a b i j : ℕ}

theorem grid_nn (hm : Kernel m) (hs : 1 ≤ s) (e : ℕ) :
    0 ≤ grid m s e := normalized_nn hm hs _

theorem grid_pos (hs : 1 ≤ s) (e : ℕ) :
    0 < grid m s e ↔ 0 < parts m s (s+e) :=
  normalized_pos hs (by omega)

private theorem shrink (hm : Kernel m) (hi : 1 ≤ i) (hit : i ≤ t)
    (hh : 0 < grid m t b) : ∃ v, v ≤ b ∧ 0 < grid m i v := by
  induction t,hit using Nat.le_induction generalizing b with
  | base => exact ⟨b,le_rfl,hh⟩
  | succ t hit ih =>
    have ht := hi.trans hit
    rw [grid_pos (by omega)] at hh
    have hk := hm.factors t ht
    obtain ⟨x,y,he,hx,hy⟩ := (convolve_pos_iff hm.nn hk.reg.nn).mp hh
    have hu := hm.start hx
    have hv := hk.start _ hy
    obtain ⟨v,hv',hp⟩ := ih (b := y-t)
      ((grid_pos ht _).mpr (by rwa [Nat.add_sub_of_le hv]))
    exact ⟨v,by omega,hp⟩

private theorem grow (hm : Kernel m) (hs : 1 ≤ s) (hsi : s ≤ i)
    (hh : 0 < grid m s a) : ∃ v, a ≤ v ∧ 0 < grid m i v := by
  rw [grid_pos hs] at hh
  have hx : ∃ x, 0 < m x := by
    by_contra! h
    have he : m = 0 := funext fun x => le_antisymm (h x) (hm.nn _)
    obtain _|k := s
    · omega
    simp [parts,convolve,he] at hh
  obtain ⟨x,hx⟩ := hx
  have hx' := hm.start hx
  induction i,hsi using Nat.le_induction with
  | base => exact ⟨a,le_rfl,(grid_pos hs a).mpr hh⟩
  | succ i hsi ih =>
    obtain ⟨v,hv,hp⟩ := ih
    have hi := hs.trans hsi
    rw [grid_pos hi] at hp
    refine ⟨x+v-1,by omega,(grid_pos (by omega) _).mpr ?_⟩
    rw [show i+1+(x+v-1)=x+(i+v) by omega]
    exact hm.extend_one hi hp hx

theorem Kernel.filled (hm : Kernel m) (hs : 1 ≤ s) (hl : 0 < grid m s a)
    (hr : 0 < grid m t b) (hi : s ≤ i) (hi' : i ≤ t) (hj : b ≤ j) (hj' : j ≤ a) :
    0 < grid m i j := by
  have ht := hs.trans hi
  obtain ⟨v,hv,hp⟩ := shrink hm ht hi' hr
  obtain ⟨w,hw,hq⟩ := grow hm hs hi hl
  rw [grid_pos ht] at hp hq ⊢
  exact (hm.factors i ht).reg.between hp hq (by omega) (by omega)

theorem Kernel.grid_tp (hm : Kernel m) (hs : 1 ≤ s) (h : b ≤ a) :
    grid m s a * grid m (s+1) b ≤ grid m s b * grid m (s+1) a := by
  have hh (v : ℕ) : moment (parts m s) (s+v) =
      ((s+v).choose s:ℝ)*s*grid m s v := by
    rw [moment,parts_scale m hs (by omega),← mul_assoc,
      choose_step hs (by omega : s ≤ s+v)]
    rfl
  have hk (v : ℕ) : advance (parts m (s+1)) (s+v) =
      ((s+v).choose s:ℝ)*grid m (s+1) v := by
    rw [advance,parts_scale m (by omega) (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,
      grid,show s+v+1=s+1+v by omega]
  have he := hm.rise_power hs (s+b) (s+a) (by omega)
  rw [hh,hh,hk,hk] at he
  have hp (v : ℕ) : 0 < ((s+v).choose s:ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ s+v by omega)
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (hp a) (hp b))
    (show 0 < (s:ℝ) by exact_mod_cast hs))
  linarith only [he]

end Patterns.Length
