import Patterns.TiltNormalize

/-! Compactness after centering a split. Triple indices throughout
are k, k+1, k+2, so the central index is always positive. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m n k : ℕ} {a b f g : Coeffs} {r : ℝ}

def ratio (p : Coeffs) (k : ℕ) : ℝ := p k * p (k+2) / p (k+1)^2

/-- The sharp-constant problem, with all boundary zeros included. -/
def Universal (m n : ℕ) (f g : Coeffs) (k : ℕ) (r : ℝ) : Prop :=
  ∀ a b, Row m a → Row n b → mix f g a b k * mix f g a b (k+2) ≤ r*mix f g a b (k+1)^2

structure Hit (m n : ℕ) (f g : Coeffs) (k : ℕ) (r : ℝ) (a b : Coeffs) : Prop where
  left : Row m a
  right : Row n b
  mid : 0 < mix f g a b (k+1)
  eq : mix f g a b k * mix f g a b (k+2) = r*mix f g a b (k+1)^2

theorem Hit.low (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g) (hr : 0 < r) :
    0 < mix f g a b k :=
  pos_of_mul_pos_left (h.eq.symm ▸ mul_pos hr (pow_pos h.mid 2) :
    0 < mix f g a b k * mix f g a b (k+2)) (mix_nn hf hg h.left h.right _)

theorem Hit.high (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g) (hr : 0 < r) :
    0 < mix f g a b (k+2) :=
  pos_of_mul_pos_right (h.eq.symm ▸ mul_pos hr (pow_pos h.mid 2) :
    0 < mix f g a b k * mix f g a b (k+2)) (mix_nn hf hg h.left h.right _)

theorem Hit.swap (h : Hit m n f g k r a b) : Hit n m g f k r b a :=
  ⟨h.right,h.left,by rw [mix_comm]; exact h.mid,by rw [mix_comm]; exact h.eq⟩

theorem Universal.swap (h : Universal m n f g k r) : Universal n m g f k r := by
  intro b a hb ha
  rw [mix_comm]
  exact h _ _ ha hb

private def center (m n k : ℕ) : Set (Coeffs × Coeffs) :=
  ({a | Row m a} ∩ Set.Icc 0 1) ×ˢ ({b | Row n b} ∩ Set.Icc 0 1) ∩
    {x | ∃ i : Fin (k+1), x.1 i = 1 ∧ x.2 (k-i.val) = 1}

private theorem compact_center : IsCompact (center m n k) := by
  refine ((isCompact_Icc.inter_left (closed_rows m)).prod
    (isCompact_Icc.inter_left (closed_rows n))).inter_right ?_
  rw [Set.setOf_exists]
  apply isClosed_iUnion_of_finite
  intro i
  rw [Set.setOf_and]
  exact (isClosed_eq ((continuous_apply i.val).comp continuous_fst) continuous_const).inter
    (isClosed_eq ((continuous_apply (k-i.val)).comp continuous_snd) continuous_const)

private theorem pos_center (hf : Base m f) (hg : Base n g) {x : Coeffs × Coeffs}
    (hx : x ∈ center m n k) : 0 < mix f g x.1 x.2 k := by
  obtain ⟨i,hi,hj⟩ := hx.2
  apply (mix_pos_iff hf hg hx.1.1.1 hx.1.2.1).mpr
  exact ⟨i.val,k-i.val,by omega,by rw [hi]; exact zero_lt_one,by rw [hj]; exact zero_lt_one⟩

private theorem centered (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b)
    (hk : 0 < mix f g a b (k+1)) :
    ∃ x ∈ center m n (k+1), ratio (mix f g x.1 x.2) k = ratio (mix f g a b) k := by
  obtain ⟨c,d,t,hc,hd,ht,h₁,h₂,h₃⟩ := normalize_split hf hg ha hb hk
  have hu := ha.tip hc.le ht.le
  have hv := hb.tip hd.le ht.le
  refine ⟨(tip c t a,tip d t b),⟨⟨⟨hu,hu.nn,h₁⟩,⟨hv,hv.nn,h₂⟩⟩,h₃⟩,?_⟩
  simp only [ratio,mix_tip,pow_add,pow_one]
  field_simp

private theorem center_max (hf : Base m f) (hg : Base n g)
    (h : (center m n (k+1)).Nonempty) :
    ∃ x ∈ center m n (k+1), ∀ y ∈ center m n (k+1),
      ratio (mix f g y.1 y.2) k ≤ ratio (mix f g x.1 x.2) k := by
  have c (i : ℕ) : Continuous (fun x : Coeffs × Coeffs => mix f g x.1 x.2 i) :=
    continuous_mix continuous_const continuous_const continuous_fst continuous_snd i
  have ct : ContinuousOn (fun x => ratio (mix f g x.1 x.2) k) (center m n (k+1)) :=
    ((c k).mul (c (k+2))).continuousOn.div ((c (k+1)).pow 2).continuousOn
      fun x hx => (pow_pos (pos_center hf hg hx) _).ne'
  obtain ⟨x,hx,hy⟩ := compact_center.exists_isMaxOn h ct
  exact ⟨x,hx,fun _ ht => hy ht⟩

private theorem absent (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b)
    (hk : ¬ 0 < mix f g a b (k+1)) :
    mix f g a b k * mix f g a b (k+2) ≤ r*mix f g a b (k+1)^2 := by
  have he := le_antisymm (le_of_not_gt hk) (mix_nn hf hg ha hb _)
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero]
  by_contra! hp
  exact hk (mix_interval hf hg ha hb (by omega : k ≤ k+1) (by omega)
    (pos_of_mul_pos_left hp (mix_nn hf hg ha hb _)) (pos_of_mul_pos_right hp (mix_nn hf hg ha hb _)))

/-- Every failure is witnessed at an attained maximum.
No normalization or support hypothesis is imposed on the candidate rows. -/
theorem maximum (hf : Base m f) (hg : Base n g)
    (h : ¬ Universal m n f g k r) :
    ∃ R, r < R ∧ Universal m n f g k R ∧ ∃ a b, Hit m n f g k R a b := by
  unfold Universal at h
  push Not at h
  obtain ⟨a,b,ha,hb,hab⟩ := h
  have hh : 0 < mix f g a b (k+1) := by
    by_contra ht
    exact hab.not_ge (absent hf hg ha hb ht)
  obtain ⟨u,hu,eq⟩ := centered hf hg ha hb hh
  obtain ⟨x,hx,hmax⟩ := center_max hf hg (k := k) ⟨u,hu⟩
  have hm := pos_center hf hg hx
  refine ⟨ratio (mix f g x.1 x.2) k,?_,?_,x.1,x.2,hx.1.1.1,hx.1.2.1,hm,?_⟩
  · apply lt_of_lt_of_le _ (hmax u hu)
    rw [eq,ratio,lt_div_iff₀ (pow_pos hh _)]
    exact hab
  · intro a b ha hb
    by_cases hp : 0 < mix f g a b (k+1)
    · obtain ⟨y,hy,ey⟩ := centered hf hg ha hb hp
      rw [← div_le_iff₀ (pow_pos hp _)]
      exact ey.symm.le.trans (hmax y hy)
    · exact absent hf hg ha hb hp
  · rw [ratio,div_mul_cancel₀ _ (pow_pos hm 2).ne']

end Patterns.Relative
