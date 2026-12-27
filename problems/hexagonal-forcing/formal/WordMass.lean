import WordStride
import LawCounts

/-! Evaluation at an arbitrary semiring element, in particular at
zero and one. No restriction on the individual letters is needed. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

theorem map_journey {S : Type} [CommSemiring S] (f : R →+* S) (z : R)
    (v : Vec R) (w : Vec S) (a : f v.a=w.a) (b : f v.b=w.b) (W : List ℕ) :
    f (journey z v W).a=(journey (f z) w W).a ∧
    f (journey z v W).b=(journey (f z) w W).b := by
  induction W generalizing v w with
  | nil => exact ⟨a,b⟩
  | cons d W ih =>
    simp only [journey]
    apply ih <;> simp [grow,gain,stride,map_ofNat,a,b]

theorem map_series {S : Type} [CommSemiring S] (f : R →+* S) (z : R) (W : List ℕ) :
    f (series z W)=series (f z) W := by
  cases W with
  | nil => exact map_zero f
  | cons d L =>
    have e := map_journey f z (seed d z) (seed d (f z))
      (by simp [seed,map_ofNat]) (by simp [seed,map_ofNat]) L
    simp [series,finish,e]

theorem grow_one_at (d : ℕ) (v : Vec ℕ) :
    grow d v 1=⟨2^d*(stride v 1).a, 2^d*(stride v 1).b⟩ := by
  have e : gain v 1=(stride v 1).a := by simp only [gain,stride];ring
  rw [grow,e,Nat.cast_id,← one_add_mul, show 1+(2^d-1)=2^d by have := Nat.two_pow_pos d;omega]

theorem journey_one (W : List ℕ) (v : Vec ℕ)
    (a : v.a=2^r*(after 0 (1:ℕ) n).a) (b : v.b=2^r*(after 0 (1:ℕ) n).b) :
    (journey 1 v W).a=2^(r+W.sum)*(after 0 (1:ℕ) (n+W.length)).a ∧
    (journey 1 v W).b=2^(r+W.sum)*(after 0 (1:ℕ) (n+W.length)).b := by
  induction W generalizing v n r with
  | nil => simpa [journey] using And.intro a b
  | cons d L ih =>
    rw [List.sum_cons,List.length_cons,show r+(d+L.sum)=d+r+L.sum by omega,
      show n+(L.length+1)=n+1+L.length by omega,journey]
    apply ih <;> rw [grow_one_at,pow_add,after] <;> simp only [stride,a,b] <;> ring

theorem series_one (l : W.length=n+1) : series (1:ℕ) W=2^W.sum*total n := by
  cases W with
  | nil => simp at l
  | cons d L =>
    have h := Nat.two_pow_pos d
    have x := journey_one (n:=0) (r:=d) L (seed d 1)
      (by norm_num [seed,after,pow_add];omega) (by norm_num [seed,after,pow_add];omega)
    rw [List.length_cons] at l
    rw [zero_add,show L.length=n by omega] at x
    rw [series,List.sum_cons,total,Q,finish,x.1,x.2]
    ring

theorem word_bottom (k : ℕ) (W : List ℕ) : readout k W k=series (0:ℕ) W := by
  rw [readout,coeff_X_pow_mul',if_pos le_rfl,tsub_self]
  change constantCoeff (series X₀ W)=series (0:ℕ) W
  have h : constantCoeff X₀=0 := by change coeff X₀ 0=0; simp
  rw [map_series,h]

end Hex.Honey.Charge
