import Patterns.TiltBend

/-! Fix one linear constraint and a sharp linear bound under that
constraint. Inside the equality set a third linear statistic can be
maximized by a row with no strict interior bend. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m : ℕ} {a : Coeffs}

def total (m : ℕ) : Form where
  toFun a := ∑ i ∈ range (m+1), a i
  map_add' a b := by simp [sum_add_distrib]
  map_smul' t a := by simp [mul_sum]
  cont := continuous_finset_sum _ fun _ _ => continuous_apply _

private def energy (m : ℕ) (a : Coeffs) := ∑ i ∈ range (m+1), a i ^ 2

theorem Row.le_total (ha : Row m a) (i : ℕ) : a i ≤ total m a := by
  change a i ≤ ∑ j ∈ range (m+1), a j
  by_cases h : i ≤ m
  · exact single_le_sum (f := a) (fun j _ => ha.nn j) (mem_range.mpr (by omega : i < m+1))
  · rw [ha.off _ (by omega)]
    exact sum_nonneg fun _ _ => ha.nn _

private theorem compact_mass (m : ℕ) (t : ℝ) :
    IsCompact {a : Coeffs | Row m a ∧ total m a = t} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : Coeffs)) (b := fun _ => t))
  · rw [Set.setOf_and]
    exact (closed_rows m).inter (isClosed_eq (total m).continuous continuous_const)
  · exact fun x hx => ⟨hx.1.nn,fun i => (hx.1.le_total i).trans hx.2.le⟩

private theorem energy_gain {z : Coeffs} (h : ∃ i ≤ m, z i ≠ 0) :
    energy m a + energy m a < energy m (a+z) + energy m (a-z) := by
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  simp only [Pi.add_apply,Pi.sub_apply]
  apply sum_lt_sum
  · intro i _
    linarith only [sq_nonneg (z i)]
  · obtain ⟨i,hi,hz⟩ := h
    exact ⟨i,mem_range.mpr (by omega),by linarith only [sq_pos_of_ne_zero hz]⟩

private theorem linear_rigid {u v w : ℝ} (hp : u+v ≤ w) (hm : u-v ≤ w)
    (he : u=w) : u+v=w ∧ u-v=w := by
  constructor <;> linarith

/-- A finite one-constraint localization principle, including the equality case. -/
theorem select_flat (ha : Row m a) (hp : 0 < total m a) (D E S : Form)
    (hd : D a = 0) (he : E a = 0) (hu : ∀ x, Row m x → D x = 0 → E x ≤ 0) :
    ∃ x, Row m x ∧ D x = 0 ∧ E x = 0 ∧ S a ≤ S x ∧ Flat x := by
  let T := {x : Coeffs | Row m x ∧ total m x = total m a} ∩
    {x | D x = 0} ∩ {x | E x = 0}
  have ht : IsCompact T := ((compact_mass m (total m a)).inter_right
      (isClosed_eq D.continuous continuous_const)).inter_right
      (isClosed_eq E.continuous continuous_const)
  have haT : a ∈ T := ⟨⟨⟨ha,rfl⟩,hd⟩,he⟩
  obtain ⟨b,hb,hs⟩ := ht.exists_isMaxOn ⟨a,haT⟩ S.continuous.continuousOn
  let U := T ∩ {x | S x = S b}
  have hu' : IsCompact U := ht.inter_right (isClosed_eq S.continuous continuous_const)
  have hc : Continuous (energy m) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨x,⟨hx,hsx⟩,hn⟩ := hu'.exists_isMaxOn ⟨b,hb,rfl⟩ hc.continuousOn
  change S x = S b at hsx
  obtain ⟨⟨⟨hx,hxt⟩,hxd⟩,hxe⟩ := hx
  refine ⟨x,hx,hxd,hxe,(hs haT).trans hsx.ge,?_⟩
  by_contra! hf
  obtain ⟨z,hz,hzt,hzd,h₁,h₂⟩ := variation hx hf (total m) D (hp.trans_eq hxt.symm)
  have d₁ : D (x+z) = 0 := by rw [map_add,hxd,hzd,add_zero]
  have d₂ : D (x-z) = 0 := by rw [map_sub,hxd,hzd,sub_zero]
  have e₁ := hu _ h₁ d₁
  have e₂ := hu _ h₂ d₂
  rw [map_add] at e₁
  rw [map_sub] at e₂
  obtain ⟨e₁,e₂⟩ := linear_rigid e₁ e₂ hxe
  have u₁ : x+z ∈ T := ⟨⟨⟨h₁,by rw [map_add,hzt,add_zero,hxt]⟩,d₁⟩,by rw [Set.mem_setOf_eq,map_add,e₁]⟩
  have u₂ : x-z ∈ T := ⟨⟨⟨h₂,by rw [map_sub,hzt,sub_zero,hxt]⟩,d₂⟩,by rw [Set.mem_setOf_eq,map_sub,e₂]⟩
  have s₁ : S (x+z) ≤ S b := hs u₁
  have s₂ : S (x-z) ≤ S b := hs u₂
  rw [map_add] at s₁
  rw [map_sub] at s₂
  obtain ⟨s₁,s₂⟩ := linear_rigid s₁ s₂ hsx
  have v₁ : x+z ∈ U := ⟨u₁,by rw [Set.mem_setOf_eq,map_add,s₁]⟩
  have v₂ : x-z ∈ U := ⟨u₂,by rw [Set.mem_setOf_eq,map_sub,s₂]⟩
  exact (energy_gain hz).not_ge (add_le_add (hn v₁) (hn v₂))

end Patterns.Relative
