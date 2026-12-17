import Patterns.TiltReverse

/-! At strict curvature, every feasible split occurs at the center
of a geometric maximizing pair. Filling all remaining zeros can only
increase the two neighboring coefficients. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {i j m n k : ℕ} {a b f g : Coeffs} {r c t : ℝ}

structure StrictRef (m : ℕ) (f : Coeffs) : Prop extends Base m f, Row m f where
  up : StrictForward m f
  down : StrictForward m (rev m f)

private theorem all_left (h : Hit m n f g k r a b) (hf : StrictRef m f) (hg : StrictRef n g)
    (hr : 0 < r) (hu : Universal m n f g k r) (ha : Geo a) (hb : Geo b)
    (he : i+j=k+1) (hi : 0 < a i) (hj : 0 < b j) (d : ℕ)
    (huv : d ≤ i) (hn : j+d ≤ n) : 0 < a (i-d) ∧ 0 < b (j+d) := by
  induction d with
  | zero => exact ⟨hi,hj⟩
  | succ d ih =>
    obtain ⟨hp,hq⟩ := ih (by omega) (by omega)
    rw [show i-d=i-(d+1)+1 by omega] at hp
    refine ⟨lower_edge h hf.toBase hg.toBase hg.up hg.toRow hr hu hb
      (by omega : i-(d+1)+1+(j+d)=k+1) hp hq (by omega),?_⟩
    exact upper_edge (i := j+d) (j := i-(d+1)) h.swap hg.toBase hf.toBase hf.down hf.toRow hr hu.swap ha
      (by omega : j+d+(i-(d+1)+1)=k+1) hq hp (by omega)

theorem central_support (h : Hit m n f g k r a b) (hf : StrictRef m f) (hg : StrictRef n g)
    (hr : 0 < r) (hu : Universal m n f g k r) (ha : Geo a) (hb : Geo b)
    (he : i+j=k+1) (hi : i ≤ m) (hj : j ≤ n) : 0 < a i ∧ 0 < b j := by
  obtain ⟨u,v,huv,hp,hq⟩ := (mix_pos_iff hf.toBase hg.toBase h.left h.right).mp h.mid
  rcases le_total i u with h₁|h₁
  · have ht := all_left h hf hg hr hu ha hb huv hp hq (u-i) (by omega) (by omega)
    rwa [show u-(u-i)=i by omega,show v+(u-i)=j by omega] at ht
  · have ht := all_left h.swap hg hf hr hu.swap hb ha (by omega : v+u=k+1)
      hq hp (v-j) (by omega) (by omega)
    rw [show v-(v-j)=j by omega,show u+(v-j)=i by omega] at ht
    exact ht.symm

theorem Geo.fill (ha : Row m a) (h : Geo a) :
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ a ≤ Relative.band 0 m c t ∧
      ∀ i, 0 < a i → a i = Relative.band 0 m c t i := by
  obtain ⟨c,t,hc,ht,he⟩ := h
  have hh (i : ℕ) (hi : 0 < a i) : a i = Relative.band 0 m c t i :=
    (he _ hi).trans (if_pos ⟨Nat.zero_le _,ha.inside hi⟩).symm
  refine ⟨c,t,hc,ht,?_,hh⟩
  intro i
  rcases (ha.nn i).eq_or_lt with hi|hi
  · rw [← hi]
    exact (row_band (l := 0) (u := m) le_rfl hc.le ht.le).nn i
  · exact (hh _ hi).le

private theorem fill_hit (h : Hit m n f g k r a b) (hf : StrictRef m f) (hg : StrictRef n g)
    (hr : 0 < r) (hu : Universal m n f g k r) (ha : Geo a) (hb : Geo b) :
    ∃ c d t s : ℝ, 0 < c ∧ 0 < d ∧ 0 < t ∧ 0 < s ∧
      Hit m n f g k r (band 0 m c t) (band 0 n d s) := by
  obtain ⟨c,t,hc,ht,h₁,e₁⟩ := ha.fill h.left
  obtain ⟨d,s,hd,hs,h₂,e₂⟩ := hb.fill h.right
  let A := band 0 m c t
  let B := band 0 n d s
  have hA : Row m A := row_band le_rfl hc.le ht.le
  have hB : Row n B := row_band le_rfl hd.le hs.le
  have hm : mix f g a b (k+1) = mix f g A B (k+1) := by
    unfold mix convolve
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_range.mp hi
    by_cases hm : i ≤ m
    · by_cases hn : k+1-i ≤ n
      · obtain ⟨h₃,h₄⟩ := central_support h hf hg hr hu ha hb
          (by omega : i+(k+1-i)=k+1) hm hn
        simp only [Pi.mul_apply,e₁ i h₃,e₂ _ h₄,A,B]
      · simp [hg.off _ (by omega : n < k+1-i)]
    · simp [hf.off _ (by omega : m < i)]
  have hv (l : ℕ) : mix f g a b l ≤ mix f g A B l := by
    apply le_trans (mix_mono hf.toBase hg.toBase h.left h₂ _)
    rw [mix_comm,mix_comm f g A B]
    exact mix_mono hg.toBase hf.toBase hB h₁ _
  refine ⟨c,d,t,s,hc,hd,ht,hs,hA,hB,h.mid.trans_eq hm,le_antisymm (hu _ _ hA hB) ?_⟩
  rw [← hm,← h.eq]
  exact mul_le_mul (hv _) (hv _) (mix_nn hf.toBase hg.toBase h.left h.right _)
    (mix_nn hf.toBase hg.toBase hA hB _)

/-- The one-variable coefficient polynomial evaluated at a tilt t. -/
def poly (f g : Coeffs) (t : ℝ) := convolve (fun i => f i * t^i) g

def Test (f g : Coeffs) (k : ℕ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → poly f g t k * poly f g t (k+2) ≤ r*poly f g t (k+1)^2

theorem bands (hf : Base m f) (hg : Base n g) (c d t : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    mix f g (band 0 m c t) (band 0 n d s) k = c*d*s^k*poly f g (t/s) k := by
  unfold mix poly convolve
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  by_cases hm : i ≤ m
  · by_cases hn : k-i ≤ n
    · simp only [Pi.mul_apply,band,if_pos (And.intro (Nat.zero_le _) hm),
        if_pos (And.intro (Nat.zero_le _) hn),div_pow]
      rw [show s^k=s^i*s^(k-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      field_simp
    · simp [hg.off _ (by omega : n < k-i)]
  · simp [hf.off _ (by omega : m < i)]

theorem Universal.test (h : Universal m n f g k r) (hf : Base m f) (hg : Base n g) :
    Test f g k r := by
  intro t ht
  have hh := h _ _ (row_band (l := 0) (u := m) le_rfl (show (0 : ℝ) ≤ 1 from zero_le_one) ht.le)
    (row_band (l := 0) (u := n) le_rfl zero_le_one zero_le_one)
  simpa only [bands hf hg 1 1 t zero_lt_one,one_pow,div_one,one_mul] using hh

theorem strict_iff (hf : StrictRef m f) (hg : StrictRef n g) (hr : 0 ≤ r) :
    Universal m n f g k r ↔ Test f g k r := by
  refine ⟨fun h => h.test hf.toBase hg.toBase,?_⟩
  intro h
  by_contra hn
  obtain ⟨R,hR,hu,a,b,hab,ha,hb⟩ := max_geo hf.toBase hg.toBase hr hn
  obtain ⟨c,d,t,s,hc,hd,ht,hs,he⟩ := fill_hit hab hf hg (hr.trans_lt hR) hu ha hb
  have hx := (mul_lt_mul_of_pos_right hR (pow_pos he.mid 2)).trans_eq he.eq.symm
  simp only [bands hf.toBase hg.toBase c d t hs,pow_add,pow_one] at hx
  have hv := mul_le_mul_of_nonneg_left (h _ (div_pos ht hs))
    (sq_nonneg (c*d*(s^k*s)))
  linarith only [hx,hv]

end Patterns.Relative
