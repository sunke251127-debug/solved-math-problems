import Patterns.AxisFlowPackTerm

/-!
# Addition and multiplication of certified polynomials

Addition concatenates the two families of monomials. Multiplication
uses their Cartesian product. The integer codes therefore obey the
ordinary ring operations, with no intermediate digit restrictions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

instance : Add Term where
  add p q := {
    value := fun x => p.value x + q.value x
    code := fun k d => p.code k d + q.code k d
    mass := p.mass + q.mass
    degree := p.degree ⊔ q.degree
    valid := by
      obtain ⟨α,_,u,a,hu,ha,hb,hc⟩ := p.valid
      obtain ⟨β,_,v,b,hv,hf,hg,hh⟩ := q.valid
      refine ⟨α ⊕ β,inferInstance,Sum.elim u v,Sum.elim a b,?_,?_,?_,?_⟩
      · rintro (i|j)
        · exact (hu i).trans le_sup_left
        · exact (hv j).trans le_sup_right
      · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using Nat.add_le_add ha hf
      · intro k d
        simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hb,hg]
      · intro x
        simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hc,hh]
  }

instance : Neg Term where
  neg p := {
    value := fun x => -p.value x
    code := fun k d => -p.code k d
    mass := p.mass
    degree := p.degree
    valid := by
      obtain ⟨α,I,u,a,hu,ha,hb,hc⟩ := p.valid
      refine ⟨α,I,u,fun i => -a i,hu,?_,?_,?_⟩
      · simpa only [Int.natAbs_neg] using ha
      · intro k d
        simp only [hb,mul_neg,sum_neg_distrib]
      · intro x
        simp only [hc,Int.cast_neg,mul_neg,sum_neg_distrib]
  }

instance : Sub Term where
  sub p q := p + -q

instance : Mul Term where
  mul p q := {
    value := fun x => p.value x * q.value x
    code := fun k d => p.code k d * q.code k d
    mass := p.mass * q.mass
    degree := p.degree + q.degree
    valid := by
      obtain ⟨α,_,u,a,hu,ha,hb,hc⟩ := p.valid
      obtain ⟨β,_,v,b,hv,hf,hg,hh⟩ := q.valid
      refine ⟨α × β,inferInstance,fun ij => u ij.1 + v ij.2,fun ij => a ij.1 * b ij.2,
        fun ij => powers_add_bound (hu ij.1) (hv ij.2),?_,?_,?_⟩
      · simpa only [Fintype.sum_prod_type,Int.natAbs_mul,sum_mul_sum] using Nat.mul_le_mul ha hf
      · intro k d
        simp only [hb,hg,Fintype.sum_prod_type,sum_mul_sum,index_add,pow_add]
        exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
      · intro x
        simp only [hc,hh,Fintype.sum_prod_type,sum_mul_sum,monomial_add,Int.cast_mul]
        exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  }

end Packed

end Patterns.Weighted.AxisFlow
