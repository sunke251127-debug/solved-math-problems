import Patterns.LengthSplit

/-! Products of factors that precede the same kernel. A length
biased factor and the inserted factor can be compared before summing. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

theorem Precedes.mean {f m : Coeffs} (h : Precedes f m) (n : ℕ) :
    (m ⊛ moment f) n ≤ (moment m ⊛ f) n := by
  let T (i j : ℕ) := m i * moment f j - moment m i * f j
  have ha (i j : ℕ) (hij : i ≤ j) : T i j + T j i ≤ 0 := by
    have ht := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i:ℝ) ≤ j))
      (sub_nonneg.mpr (h i j hij))
    unfold T moment
    linarith only [ht]
  have hb : ∑ i ∈ range (n+1), (T i (n-i) + T (n-i) i) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    rcases le_total i (n-i) with hi|hi
    · exact ha i _ hi
    · rw [add_comm]; exact ha _ i hi
  rw [sum_add_distrib] at hb
  have he : (∑ i ∈ range (n+1), T (n-i) i) = ∑ i ∈ range (n+1), T i (n-i) := by
    rw [← sum_range_reflect (fun i => T (n-i) i)]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    rw [show n+1-1-i=n-i by omega,show n-(n-i)=i by omega]
  rw [he,← two_mul] at hb
  have hc : (∑ i ∈ range (n+1), T i (n-i)) ≤ 0 := by linarith only [hb]
  simpa only [T,sum_sub_distrib,sub_nonpos,convolve] using hc

structure Factors (m f : Coeffs) (s : ℕ) : Prop where
  pos : 1 ≤ s
  reg : Kernel f
  start : ∀ i, 0 < f i → s ≤ i
  order : Precedes (reserve s f) (m ⊛ f)
  mean : ∀ i, (m ⊛ moment f) i ≤ (s:ℝ) * (moment m ⊛ f) i

namespace Factors
variable {m f g : Coeffs} {s t : ℕ}

theorem single (hm : Kernel m) (hf : Kernel f) (h : Precedes f m) :
    Factors m f 1 :=
  ⟨le_rfl,hf,fun _ hi => hf.start hi,h.split hf hm,by simpa using h.mean⟩

theorem self (hm : Kernel m) : Factors m m 1 :=
  single hm hm (by intro i j _; rw [mul_comm])

private theorem lift_mean (hf : Factors m f s) (hg : Kernel g) (n : ℕ) :
    ((m ⊛ moment f) ⊛ g) n ≤ (s:ℝ) * ((moment m ⊛ f) ⊛ g) n := by
  simp only [convolve,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf.mean i) (hg.nn _)

theorem product (hf : Factors m f s) (hg : Factors m g t) :
    Factors m (f ⊛ g) (s+t) := by
  refine ⟨hf.pos.trans (Nat.le_add_right _ _),hf.reg.product hg.reg,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,he,ha,hb⟩ := (convolve_pos_iff hf.reg.nn hg.reg.nn).mp hi
    exact he ▸ Nat.add_le_add (hf.start a ha) (hg.start b hb)
  · have ha := hf.order.product hg.reg
    have hb := hg.order.product hf.reg
    rw [assoc m f g] at ha
    rw [assoc m g f,comm g f,comm (reserve t g) f] at hb
    intro i j hij
    rw [reserve_product,Pi.add_apply,Pi.add_apply,add_mul,add_mul]
    exact add_le_add (ha i j hij) (hb i j hij)
  · intro n
    rw [moment_product,add_right,Pi.add_apply,← assoc m (moment f) g,comm f (moment g),
      ← assoc m (moment g) f,Nat.cast_add,add_mul]
    have ha := hf.lift_mean hg.reg n
    have hb := hg.lift_mean hf.reg n
    rw [assoc (moment m) f g] at ha
    rw [assoc (moment m) g f,comm g f] at hb
    exact add_le_add ha hb

theorem inserted_mean (hf : Factors m f s) (n : ℕ) :
    (n:ℝ)*(m ⊛ f) n ≤ ((s:ℝ)+1)*(moment m ⊛ f) n := by
  have hh := congrFun (moment_product m f) n
  change (n:ℝ)*(m ⊛ f) n = (moment m ⊛ f) n + (m ⊛ moment f) n at hh
  linarith only [hf.mean n,hh]

end Factors

end Patterns.Length
