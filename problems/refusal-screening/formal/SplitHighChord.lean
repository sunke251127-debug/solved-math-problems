import SplitHighAccount

/-! A product of increasing nonnegative affine factors lies below its
chord. This reduces the competing degrees to the ends of an interval. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable {L x' U : ℚ}

structure Along (L x U : ℚ) (f : ℚ → ℚ) : Prop where
  pos : 0 ≤ f L
  down : f L ≤ f x
  up : f x ≤ f U
  line : (U-L)*f x ≤ (U-x)*f L+(x-L)*f U

theorem affine (lo : L ≤ x') (hi : x' ≤ U) (k : ℚ) (z : 0 ≤ k+L) :
    Along L x' U (fun a => k+a) := by
  refine ⟨z,add_le_add_right lo k,add_le_add_right hi k,?_⟩
  dsimp
  exact le_of_eq (by ring)

theorem Along.step (lo : L ≤ x') (_hi : x' ≤ U) {f g : ℚ → ℚ}
    (p : Along L x' U f) (q : Along L x' U g) :
    Along L x' U (fun a => f a*g a) := by
  have p0 := p.pos.trans p.down
  have q0 := q.pos.trans q.down
  refine ⟨mul_nonneg p.pos q.pos,mul_le_mul p.down q.down q.pos p0,
    mul_le_mul p.up q.up q0 (p0.trans p.up),?_⟩
  dsimp
  have l := mul_le_mul_of_nonneg_right p.line q0
  have r := mul_le_mul_of_nonneg_right q.line p.pos
  have z := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (p.down.trans p.up)))
    (sub_nonneg.mpr q.up)
  linarith only [l,r,z]

theorem Along.compare {f : ℚ → ℚ} (p : Along L x' U f)
    (lo : L ≤ x') (hi : x' ≤ U) (k : ℚ) (n : 0 ≤ k)
    (left : k*f L ≤ 2*(L+1)) (right : k*f U ≤ 2*(U+1)) :
    k*f x' ≤ 2*(x'+1) := by
  rcases (lo.trans hi).eq_or_lt with e|e
  · rw [show x'=L by linarith]
    exact left
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  have mid := mul_le_mul_of_nonneg_left p.line n
  have a := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi)
  have b := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo)
  linarith only [mid,a,b]

def rateAt (h d a : ℚ) := bonus h a ((a+1)/(d+(a+1)))

theorem cube_pos {k : ℚ} (a : 2 < k) : 0 < cube k :=
  mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem at_pos {h d a : ℚ} (hh : 2 < h) (dd : 0 ≤ d) (aa : 0 ≤ a) :
    0 ≤ rateAt h d a := by
  have p := cube_pos (show 2 < h+a by linarith)
  unfold rateAt bonus
  positivity

theorem rate_comparison {h d a p : ℚ} (hh : 2 < h) (dd : 0 ≤ d) (aa : 0 ≤ a) :
    p ≤ rateAt h d a ↔ p*((d+1+a)*cube (h+a)) ≤ 2*(a+1) := by
  have q := cube_pos (show 2 < h+a by linarith)
  rw [rateAt,bonus,div_mul_div_comm,le_div_iff₀ (by positivity)]
  ring_nf

theorem ends {h d : ℚ} (hh : 2 < h) (dd : 0 ≤ d)
    (ll : 0 ≤ L) (lo : L ≤ x') (hi : x' ≤ U) :
    min (rateAt h d L) (rateAt h d U) ≤ rateAt h d x' := by
  let k := min (rateAt h d L) (rateAt h d U)
  have line : Along L x' U (fun a => (d+1+a)*cube (h+a)) := by
    have a := affine lo hi (d+1) (by linarith)
    have b := affine lo hi h (by linarith)
    have c := affine lo hi (h-1) (by linarith)
    have e := affine lo hi (h-2) (by linarith)
    have eq : (fun a => (d+1+a)*cube (h+a)) =
        fun a => (d+1+a)*((h+a)*(h-1+a)*(h-2+a)) := by
      funext i
      unfold cube
      ring
    rw [eq]
    exact a.step lo hi ((b.step lo hi c).step lo hi e)
  exact (rate_comparison hh dd (ll.trans lo)).mpr
    (line.compare lo hi k (le_min (at_pos hh dd ll) (at_pos hh dd (ll.trans (lo.trans hi))))
      ((rate_comparison hh dd ll).mp (min_le_left _ _))
      ((rate_comparison hh dd (ll.trans (lo.trans hi))).mp (min_le_right _ _)))

end Screening.Split.High
