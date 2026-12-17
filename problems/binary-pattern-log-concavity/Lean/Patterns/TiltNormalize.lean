import Patterns.TiltRow

/-! An exponential change of scale preserves the adjacent ratio.
A maximizing split of the central coefficient can be made a mode of
each multiplier by a single common change of scale. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m n i j k : ℕ} {a b f g : Coeffs} {c t : ℝ}

def tip (c t : ℝ) (a : Coeffs) (i : ℕ) := c * t^i * a i

theorem Row.tip (ha : Row m a) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Row m (Relative.tip c t a) := by
  refine ⟨fun i => mul_nonneg (mul_nonneg hc (pow_nonneg ht i)) (ha.nn i),
    fun i hi => by simp [Relative.tip,ha.off i hi],?_⟩
  intro i j d hij
  have h := mul_le_mul_of_nonneg_left (ha.cross i j d hij)
    (by positivity : 0 ≤ c^2*t^i*t^j*t^d)
  simp only [Relative.tip,pow_add]
  linarith only [h]

theorem mix_tip (f g a b : Coeffs) (c d t : ℝ) (k : ℕ) :
    mix f g (tip c t a) (tip d t b) k = c*d*t^k*mix f g a b k := by
  simp only [mix,convolve,mul_sum,Pi.mul_apply,tip]
  refine sum_congr rfl fun i hi => ?_
  have he : t^k = t^i * t^(k-i) := by
    rw [← pow_add,Nat.add_sub_of_le (by have := mem_range.mp hi; omega)]
  rw [he]
  ring

def prev (a : Coeffs) (i : ℕ) := if i = 0 then 0 else a (i-1)

private theorem local_max (ha : Row m a) (hp : 0 < a i)
    (hl : prev a i ≤ a i) (hr : a (i+1) ≤ a i) (x : ℕ) : a x ≤ a i := by
  rcases lt_trichotomy x i with hx|hx|hx
  · rw [prev,if_neg (by omega : i ≠ 0)] at hl
    suffices hh : ∀ d y, y+d=i → a y ≤ a i from hh (i-x) x (by omega)
    intro d
    induction d with
    | zero => intro y h; rw [show y=i by omega]
    | succ d ih =>
      intro y h
      have hu := ha.cross y (i-1) 1 (by omega)
      rw [show i-1+1=i by omega] at hu
      exact le_of_mul_le_mul_right
        (hu.trans (mul_le_mul (ih (y+1) (by omega)) hl (ha.nn _) (ha.nn _))) hp
  · rw [hx]
  · induction x,hx using Nat.le_induction with
    | base => exact hr
    | succ x h ih =>
      exact le_of_mul_le_mul_left ((ha.cross i x 1 (by omega)).trans
        (mul_le_mul hr ih (ha.nn _) (ha.nn _))) hp

private theorem prev_cross (ha : Row m a) (hb : Row n b)
    (he : ∀ x y, x+y=i+j → a x*b y ≤ a i*b j) :
    prev a i * b (j+1) ≤ a i * b j := by
  unfold prev
  split
  · rw [zero_mul]; exact mul_nonneg (ha.nn _) (hb.nn _)
  · exact he _ _ (by omega)

private theorem prev_self (ha : Row m a) (i : ℕ) :
    prev a i * a (i+1) ≤ a i * a i := by
  cases i with
  | zero => simpa [prev] using mul_nonneg (ha.nn 0) (ha.nn 0)
  | succ i => simpa [prev,sq] using ha.adj i

private theorem common (ha : Row m a) (hb : Row n b) (hi : 0 < a i) (hj : 0 < b j)
    (he : ∀ x y, x+y=i+j → a x*b y ≤ a i*b j) :
    ∃ t : ℝ, 0 < t ∧ prev a i ≤ t*a i ∧ t*a (i+1) ≤ a i ∧
      prev b j ≤ t*b j ∧ t*b (j+1) ≤ b j := by
  let w := min (a i/(a (i+1)+1)) (b j/(b (j+1)+1))
  have hp := ha.nn (i+1)
  have hq := hb.nn (j+1)
  have hw : 0 < w := by unfold w; positivity
  have hh : ∀ x y, x+y=j+i → b x*a y ≤ b j*a i := by
    intro x y e
    rw [mul_comm,mul_comm (b j)]
    exact he y x (by omega)
  let t := max (max (prev a i/a i) (prev b j/b j)) w
  have ht : 0 < t := hw.trans_le (le_max_right _ _)
  refine ⟨t,ht,(div_le_iff₀ hi).mp ((le_max_left _ _).trans (le_max_left _ _)),?_,
    (div_le_iff₀ hj).mp ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  · unfold t
    rw [max_mul_of_nonneg _ _ hp,max_mul_of_nonneg _ _ hp]
    refine max_le (max_le ?_ ?_) ?_
    · rw [div_mul_eq_mul_div,div_le_iff₀ hi]
      exact prev_self ha _
    · rw [div_mul_eq_mul_div,div_le_iff₀ hj,mul_comm (a i)]
      exact prev_cross hb ha hh
    · exact (mul_le_mul_of_nonneg_left (by linarith : a (i+1) ≤ a (i+1)+1) hw.le).trans
        ((le_div_iff₀ (by positivity)).mp (min_le_left _ _))
  · unfold t
    rw [max_mul_of_nonneg _ _ hq,max_mul_of_nonneg _ _ hq]
    refine max_le (max_le ?_ ?_) ?_
    · rw [div_mul_eq_mul_div,div_le_iff₀ hi,mul_comm (b j)]
      exact prev_cross ha hb he
    · rw [div_mul_eq_mul_div,div_le_iff₀ hj]
      exact prev_self hb _
    · exact (mul_le_mul_of_nonneg_left (by linarith : b (j+1) ≤ b (j+1)+1) hw.le).trans
        ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))

private theorem unit_mode (ha : Row m a) (hi : 0 < a i) (ht : 0 < t)
    (hl : prev a i ≤ t*a i) (hr : t*a (i+1) ≤ a i) :
    ∃ c : ℝ, 0 < c ∧ tip c t a i = 1 ∧ tip c t a ≤ 1 := by
  let c := (t^i*a i)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : tip c t a i = 1 := by
    rw [tip,mul_assoc,inv_mul_cancel₀ (by positivity : t^i*a i ≠ 0)]
  refine ⟨c,hc,he,fun x => ?_⟩
  change tip c t a x ≤ 1
  rw [← he]
  apply local_max (ha.tip hc.le ht.le) (by rw [he]; exact zero_lt_one)
  · cases i with
    | zero => simp [prev,he]
    | succ i =>
      simp only [prev,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at hl ⊢
      rw [tip,tip,pow_succ,mul_assoc c,mul_assoc c]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hl
        (by positivity : 0 ≤ c * t^i)
  · simp only [tip,pow_succ,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ c * t^i)

theorem normalize_split (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b)
    (hk : 0 < mix f g a b k) :
    ∃ c d t : ℝ, 0 < c ∧ 0 < d ∧ 0 < t ∧ tip c t a ≤ 1 ∧ tip d t b ≤ 1 ∧
      ∃ x : Fin (k+1), tip c t a x = 1 ∧ tip d t b (k-x.val) = 1 := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range (k+1)) (fun i => a i*b (k-i))
    ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨u,v,huv,hu,hv⟩ := (mix_pos_iff hf hg ha hb).mp hk
  have hvu := he u (mem_range.mpr (by omega))
  rw [show k-u=v by omega] at hvu
  have hp := (mul_pos hu hv).trans_le hvu
  have hki := mem_range.mp hi
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := common ha hb (pos_of_mul_pos_left hp (hb.nn _))
    (pos_of_mul_pos_right hp (ha.nn _)) (by
      intro x y e
      rw [show y=k-x by omega]
      exact he x (mem_range.mpr (by omega)))
  obtain ⟨c,hc,hci,hca⟩ := unit_mode ha (pos_of_mul_pos_left hp (hb.nn _)) ht h₁ h₂
  obtain ⟨d,hd,hdj,hdb⟩ := unit_mode hb (pos_of_mul_pos_right hp (ha.nn _)) ht h₃ h₄
  exact ⟨c,d,t,hc,hd,ht,hca,hdb,⟨i,hki⟩,hci,hdj⟩

end Patterns.Relative
