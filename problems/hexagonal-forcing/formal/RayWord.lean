import RayZero

/-! Equality of the true bottom coefficients implies equality of the
scaled excess over the all-zero word. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Charge
variable {W L : List ℕ} {n d k : ℕ}

def walk : Vec ℝ → List ℕ → Vec ℝ
  | v, [] => v
  | v, h::V => walk (kick (charge h) v) V

theorem walk_append (v : Vec ℝ) (W L : List ℕ) :
    walk v (W++L)=walk (walk v W) L := by
  induction W generalizing v with
  | nil => rfl
  | cons d W ih => exact ih _

theorem walk_times (c : ℝ) (v : Vec ℝ) (W : List ℕ) :
    walk (times c v) W=times c (walk v W) := by
  induction W generalizing v with
  | nil => rfl
  | cons d W ih => rw [walk,kick_times,ih,walk]

theorem walk_view (v : Vec ℝ) (W : List ℕ) :
    times (4^W.length*2^W.sum) (walk (view v) W)=
    times (τ^W.length) (view (journey 0 v W)) := by
  induction W generalizing v with
  | nil => simp only [List.length_nil,List.sum_nil,pow_zero,mul_one,walk,journey]
  | cons d W ih =>
    rw [List.length_cons,List.sum_cons,walk,journey,
      show (4:ℝ)^(W.length+1)*2^(d+W.sum)=4^W.length*2^W.sum*(4*2^d) by
        rw [pow_succ,pow_add];ring,
      ← times_twice,← walk_times,view_next,walk_times,times_twice,mul_comm _ τ,
      ← times_twice,ih,times_twice,pow_succ,mul_comm τ]

def delta (v : Vec ℝ) := v.a-v.b

theorem delta_times (c : ℝ) (v : Vec ℝ) : delta (times c v)=c*delta v := by
  simp [delta,times,mul_sub]

theorem bottom_transfer (h : W ≠ []) (k : ℕ) :
    4^W.length*2^W.sum*((1-τ)/2)*delta (walk ones W)=
      τ^W.length*((1+τ)*(readout k W k:ℝ)) := by
  have e := congrArg delta (walk_view ground W)
  have o : finish (journey 0 ground W) 0=series (0:ℝ) W := by
    cases W with
    | nil => contradiction
    | cons d W => rw [journey,initial,series]
  rw [view_ground,walk_times,delta_times,delta_times,delta_times,
    show delta (view (journey 0 ground W))=_ from view_end _,o,← mul_assoc] at e
  rw [word_bottom]
  have w : ((series (0:ℕ) W : ℕ) : ℝ)=series (0:ℝ) W := by
    change Nat.castRingHom ℝ (series (0:ℕ) W)=_
    rw [map_series,map_zero]
  rwa [w]

def excess (W : List ℕ) :=
  8*77*(1+q)*(delta (walk ones W)-(1-q^W.length))/σ

theorem excess_eq (a : W ≠ []) (l : W.length=L.length) (s : W.sum=L.sum)
    (e : readout k W k=readout k L k) : excess W=excess L := by
  have b : L ≠ [] := by
    intro z
    apply a
    exact List.length_eq_zero_iff.mp (by rw [l,z];rfl)
  have h := bottom_transfer a k
  rw [s,l,e,← bottom_transfer b k] at h
  have x : 0<1-τ := sub_pos.mpr tau_lt
  have y := mul_left_cancel₀ (by positivity) h
  rw [excess,excess,y,l]

theorem drift (v : Vec ℝ) (n : ℕ) :
    walk v (List.replicate n 0)=⟨v.a,q^n*v.b⟩ := by
  induction n generalizing v with
  | zero => simp [walk]
  | succ n ih =>
    rw [List.replicate_succ,walk,ih]
    apply vector <;> simp [kick,charge,pow_succ,mul_assoc]

end
end Hex.Honey.Low
