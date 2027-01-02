import Patterns.AxisFlowTransportOff

/-!
# Comparing two columns before summing over the boundary

A column records the three scores at a given hit index, and the
preceding central count. The inequality is bilinear in the two
columns. Its denominator-free version permits missing entries.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

structure ScoreSlice where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  prev : ℝ

def ScoreSlice.excess (F G : ScoreSlice) :=
  F.lo*G.hi+F.hi*G.lo-2*(F.mid*G.mid)

def ScoreSlice.merge (x : ℝ) (F G : ScoreSlice) : ScoreSlice :=
  ⟨F.lo+x*G.lo,F.mid+x*G.mid,F.hi+x*G.hi,F.prev+x*G.prev⟩

def ScoreSlice.Pays (k i j : ℕ) (A B : ℝ) (F G : ScoreSlice) : Prop :=
  ((k:ℝ)+1)^2*i*F.excess G ≤
    ((i:ℝ)-j)^2*G.mid*(A*((k:ℝ)+1)*F.prev+B*i*F.mid)

open ScoreSlice

variable {S T S' T' : ScoreSlice}

theorem ScoreSlice.Pays.left (hh : Pays k i j A B S T) (hl : Pays k i j A B S' T)
    (hx : 0 ≤ x) : Pays k i j A B (ScoreSlice.merge x S S') T := by
  unfold Pays excess at hh hl ⊢
  simp only [ScoreSlice.merge]
  linarith only [hh,mul_le_mul_of_nonneg_left hl hx]

theorem ScoreSlice.Pays.right (hh : Pays k i j A B S T) (hr : Pays k i j A B S T')
    (hx : 0 ≤ x) : Pays k i j A B S (ScoreSlice.merge x T T') := by
  unfold Pays excess at hh hr ⊢
  simp only [ScoreSlice.merge]
  linarith only [hh,mul_le_mul_of_nonneg_left hr hx]

theorem ScoreSlice.pays_iff (hi : 1 ≤ i) :
    Pays k i j A B S T ↔
      ((k:ℝ)+1)*S.excess T ≤ A*(((i:ℝ)-j)^2/i*(S.prev*T.mid))+
        B/((k:ℝ)+1)*(((i:ℝ)-j)^2*(S.mid*T.mid)) := by
  have h : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  unfold Pays
  constructor <;> intro he
  · field_simp
    linarith only [he]
  field_simp at he
  linarith only [he]

end Patterns.Weighted.AxisFlow
