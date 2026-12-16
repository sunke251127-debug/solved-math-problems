import Patterns.TiltLocalize

/-! Geometric rows on arbitrary intervals, including singletons.
Extending the top of the second interval past the last central split
preserves equality at a global maximizer. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {i j m n k : ℕ} {a b f g : Coeffs} {r c t : ℝ}

def band (l u : ℕ) (c t : ℝ) (i : ℕ) : ℝ :=
  if l ≤ i ∧ i ≤ u then c*t^i else 0

theorem row_band {l u : ℕ} (hu : u ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Row m (band l u c t) := by
  have h₀ (i : ℕ) : 0 ≤ band l u c t i := by unfold band; split <;> positivity
  refine ⟨h₀,fun i hi => if_neg (by omega),?_⟩
  intro i j d hij
  by_cases he : l ≤ i ∧ j+d ≤ u
  · unfold band
    rw [if_pos (by omega : l ≤ i ∧ i ≤ u),if_pos (by omega : l ≤ j+d ∧ j+d ≤ u),
      if_pos (by omega : l ≤ i+d ∧ i+d ≤ u),if_pos (by omega : l ≤ j ∧ j ≤ u),
      pow_add,pow_add]
    exact le_of_eq (by ring)
  · have hz : band l u c t i * band l u c t (j+d) = 0 := by
      unfold band
      split_ifs <;> first | omega | ring
    rw [hz]
    exact mul_nonneg (h₀ _) (h₀ _)

theorem Geo.band (ha : Row m a) (h : Geo a) (hp : ∃ i, 0 < a i) :
    ∃ l u : ℕ, ∃ c t : ℝ, l ≤ u ∧ u ≤ m ∧ 0 < c ∧ 0 < t ∧
      a = Relative.band l u c t := by
  classical
  obtain ⟨c,t,hc,ht,he⟩ := h
  have hs : ∃ i, i ≤ m ∧ 0 < a (m-i) := by
    obtain ⟨i,hi⟩ := hp
    have hv := ha.inside hi
    exact ⟨m-i,by omega,by rwa [show m-(m-i)=i by omega]⟩
  let l := Nat.find hp
  let u := m-Nat.find hs
  have hl : 0 < a l := Nat.find_spec hp
  have hu : 0 < a u := (Nat.find_spec hs).2
  refine ⟨l,u,c,t,Nat.find_min' hp hu,ha.inside hu,hc,ht,?_⟩
  funext i
  by_cases h : l ≤ i ∧ i ≤ u
  · rw [Relative.band,if_pos h]
    exact he i (ha.interval h.1 h.2 hl hu)
  · rw [Relative.band,if_neg h]
    by_contra hh
    have hi := (ha.nn i).lt_of_ne (Ne.symm hh)
    have hv := ha.inside hi
    have hs' := Nat.find_min' hs (m := m-i) ⟨by omega,by rwa [show m-(m-i)=i by omega]⟩
    exact h ⟨Nat.find_min' hp hi,by unfold u; omega⟩

theorem band_interval {l u : ℕ} (hi : 0 < band l u c t i) : l ≤ i ∧ i ≤ u := by
  by_contra h
  simp [band,h] at hi

theorem mix_mono (hf : Base m f) (hg : Base n g) (ha : Row m a)
    {d : Coeffs} (hbd : b ≤ d) (k : ℕ) :
    mix f g a b k ≤ mix f g a d k := by
  unfold mix convolve
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbd _) (hg.nn _))
    (hf.nonneg ha i)

private theorem zero_left (ha : Row m a) (hi : 0 < a (i+1)) (hz : a i=0)
    {x : ℕ} (hx : x < i+1) : a x=0 := by
  by_contra hn
  exact hz.not_gt (ha.interval (by omega : x ≤ i) (by omega)
    ((ha.nn _).lt_of_ne (Ne.symm hn)) hi)

theorem Hit.raise (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g)
    (hu : Universal m n f g k r) (hi : 0 < a (i+1)) (hz : a i=0)
    (he : k+1=i+1+j) (hj : 0 < b j) (hb : Geo b) :
    ∃ d : Coeffs, Hit m n f g k r a d ∧
      ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ x, (0 < d x ∨ (j ≤ x ∧ x ≤ n)) → d x=c*t^x ∧ 0 < d x := by
  obtain ⟨l,u,c,t,_,hun,hc,ht,huv⟩ := hb.band h.right ⟨j,hj⟩
  let d := band l n c t
  have hd : Row n d := row_band le_rfl hc.le ht.le
  have hju := band_interval (huv ▸ hj : 0 < band l u c t j)
  have hbd : b ≤ d := by
    rw [huv]
    intro x
    by_cases hx : l ≤ x ∧ x ≤ u
    · exact le_of_eq (by unfold d band; rw [if_pos hx,if_pos (by omega : l ≤ x ∧ x ≤ n)])
    · rw [band,if_neg hx]
      exact hd.nn _
  have hc₀ : mix f g a b (k+1) = mix f g a d (k+1) := by
    unfold mix convolve
    refine sum_congr rfl fun x _ => ?_
    by_cases hxi : x < i+1
    · simp [zero_left h.left hi hz hxi]
    · have hh : b (k+1-x) = d (k+1-x) := by
        rw [huv]
        unfold d band
        split_ifs <;> first | rfl | omega
      simp only [Pi.mul_apply,hh]
  refine ⟨d,⟨h.left,hd,hc₀ ▸ h.mid,le_antisymm (hu _ _ h.left hd) ?_⟩,c,t,hc,ht,?_⟩
  · rw [← hc₀,← h.eq]
    exact mul_le_mul (mix_mono hf hg h.left hbd _) (mix_mono hf hg h.left hbd _)
      (mix_nn hf hg h.left h.right _) (mix_nn hf hg h.left hd _)
  · intro x hx
    have hev : d x=c*t^x := if_pos (hx.elim band_interval
      (fun e => ⟨hju.1.trans e.1,e.2⟩))
    exact ⟨hev,by rw [hev]; positivity⟩

end Patterns.Relative
