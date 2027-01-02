import SplitTail

/-! The large-t local comparison, with t,s and the prices treated
as rationals. We keep the distinction between the two edge types. -/
namespace Screening.Split
variable {t s b l Z r v d D : ℚ}

def step (t l : ℚ) := if l ≤ t/3 then 1/(12*(t+1)) else 1/53

theorem primary_room (ht : 80 ≤ t) (hs : t/2 ≤ s)
    (bp : 1 ≤ b) (bt : b ≤ s+1) (hl : l = 0 ∨ 1 ≤ l)
    (lt : l ≤ t-1) (short : (t-1)/2+b ≤ (13/20)*(s+(t+2)/2))
    (hz : (s+(t+2)/2)^2/4 < Z) :
    let z := (t-1)/2+b
    let H := z+l
    let h := t+b
    (Z/z+l*step t l ≤ Z*(insidePrice h l/H)) ∧
    (Z/z+l*step t l ≤ Z*(outsidePrice h l H/H)) := by
  dsimp only
  have tp : 0 < t := by linarith
  have zp : 0 < Z := by nlinarith [sq_nonneg (s+(t+2)/2)]
  rcases hl with rfl|hl
  · simp [insidePrice,outsidePrice,div_eq_mul_inv]
  let n := t+b-1
  let z := (t-1)/2+b
  let H := z+l
  have np : 0 < n := by unfold n;linarith
  have hp : 0 < H := by unfold H z;linarith
  have coeff : 1/12 < Z/(H*n) :=
    basic_ratio np hp (by unfold n;linarith) (by unfold H z;linarith) hz
  have pay : step t l ≤ Z/(H*n)*bonus n b (l-1) := by
    unfold step n
    split
    · have e := mul_le_mul coeff.le (lower_bonus ht bp hl)
        (by positivity) (by positivity)
      unfold n at e
      exact le_trans (le_of_eq (by field_simp)) e
    · rename_i middle
      by_cases later : t/2 < l
      · have j := relative_primary (c:=23/20) (e:=33/20) np hp
          (by unfold n;linarith) (by unfold H z;linarith) hz (by norm_num) (by norm_num)
        have e := mul_le_mul j.le (late_bonus ht bp later) (by norm_num) (by positivity)
        unfold n at e
        refine le_trans ?_ e
        norm_num
      · have j := relative_primary (c:=23/20) (e:=23/20) np hp
          (by unfold n;linarith) (by unfold H z;linarith) hz (by norm_num) (by norm_num)
        have e := mul_le_mul j.le (mid_bonus ht bp (lt_of_not_ge middle))
          (by norm_num) (by positivity)
        unfold n at e
        refine le_trans ?_ e
        norm_num
  have h := both_gains np bp (show 0 ≤ l-1 by linarith)
  dsimp only at h
  rw [show (n+b)/2 = z by unfold n z;ring,
      show n+1=t+b by unfold n;ring, sub_add_cancel] at h
  have q : Z/z+l*step t l ≤ Z*(1/z+l/((z+l)*n)*bonus n b (l-1)) := by
    refine (add_le_add (le_refl (Z/z)) (mul_le_mul_of_nonneg_left pay (by linarith))).trans
      (le_of_eq ?_)
    unfold H
    ring
  exact ⟨q.trans (mul_le_mul_of_nonneg_left h.1 zp.le),
         q.trans (mul_le_mul_of_nonneg_left h.2 zp.le)⟩

def priceI (t s b l Z : ℚ) :=
  Z/(2*((t-1)/2+b+l+(t+s))*(t+b+l-2+(t+s)))
def priceX (t s b l Z : ℚ) :=
  Z/(2*((t-1)/2+b+l+(t+s))*((t-1)/2+b+l-1+(t+s)))

theorem rates (ht : 80 ≤ t) (hs : t/2 ≤ s) (bp : 1 ≤ b)
    (_bt : b ≤ s+1) (hl : 0 ≤ l) (lt : l ≤ t-1)
    (short : (t-1)/2+b ≤ (13/20)*(s+(t+2)/2)) (hz : (s+(t+2)/2)^2/4 < Z) :
    (1/92 < priceI t s b l Z ∧ 1/80 < priceX t s b l Z) ∧
    (l ≤ t/3 → 1/60 < priceI t s b l Z ∧ 1/50 < priceX t s b l Z) := by
  unfold priceI priceX
  have x : 0 < (t-1)/2+b+l+(t+s) := by linarith
  have y : 0 < t+b+l-2+(t+s) := by linarith
  have z : 0 < (t-1)/2+b+l-1+(t+s) := by linarith
  constructor
  · constructor
    · refine lt_of_le_of_lt ?_ (event_ratio (c:=73/20) (e:=63/20) y x (by linarith) (by linarith) hz
        (by norm_num) (by norm_num))
      norm_num
    · refine lt_of_le_of_lt ?_ (event_ratio (c:=63/20) (e:=63/20) z x (by linarith) (by linarith) hz
        (by norm_num) (by norm_num))
      norm_num
  · intro small
    constructor
    · refine lt_of_le_of_lt ?_ (event_ratio (c:=3) (e:=5/2) y x (by linarith) (by linarith) hz
        (by norm_num) (by norm_num))
      norm_num
    · refine lt_of_le_of_lt ?_ (event_ratio (c:=5/2) (e:=5/2) z x (by linarith) (by linarith) hz
        (by norm_num) (by norm_num))
      norm_num

theorem collect {l r v x y a c g u w i j : ℚ} (hl : 0 ≤ l) (hr : l ≤ r)
    (hv : l ≤ v) (pos : 0 < r+v)
    (x₀ : x ≤ l*a+(r-l)*u) (y₀ : y ≤ l*c+(v-l)*w)
    (a₀ : a+c < g) (i₀ : u < i) (j₀ : w < j) :
    x+y < l*g+(r-l)*i+(v-l)*j := by
  have p := mul_nonneg hl (sub_nonneg.mpr a₀.le)
  have q := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr i₀.le)
  have z := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr j₀.le)
  rcases hl.eq_or_lt with he|he
  · rcases hr.eq_or_lt with u|u
    · nlinarith [mul_pos (show 0 < v-l by linarith) (sub_pos.mpr j₀)]
    · nlinarith [mul_pos (sub_pos.mpr u) (sub_pos.mpr i₀)]
  · nlinarith [mul_pos he (sub_pos.mpr a₀)]

end Screening.Split
