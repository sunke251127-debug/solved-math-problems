import CrossingPoint
import WeightSign
import GraphPolynomial

/-! At any two distinct inward distances the graphs have precisely
two intersections on the positive real axis. The order between
the intersections is the reverse of the order outside them. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}

variable {z : ℝ}

theorem compare_profile (q : 0<z) (g : i<j) (v : j≤n/2) :
    (profileAt n i z=profileAt n j z ↔ z=Charge.cross ∨ z=1) ∧
    (profileAt n i z<profileAt n j z ↔ Charge.cross<z ∧ z<1) ∧
    (profileAt n i z>profileAt n j z ↔ z<Charge.cross ∨ 1<z) := by
  have a := profile_difference g.le v z
  have w := weight_positive q g n
  have u := cross_ok.1
  have c := cross_lt_one
  have b : quintic z < 0 ↔ z<Charge.cross := by
    rw [← cross_ok.2]
    exact ⟨fun h => by
      rcases lt_trichotomy z Charge.cross with t|t|t
      · exact t
      · exact (h.ne (congrArg _ t)).elim
      exact (h.not_ge (quintic_lt u.le t).le).elim,quintic_lt q.le⟩
  have y : 0 < quintic z ↔ Charge.cross<z := by
    rw [← cross_ok.2]
    exact ⟨fun h => by
      rcases lt_trichotomy Charge.cross z with t|t|t
      · exact t
      · exact (h.ne (congrArg _ t)).elim
      exact (h.not_ge (quintic_lt q.le t).le).elim,quintic_lt u.le⟩
  have neg (x : ℝ) : weightBetween n i j z*x<0 ↔ x<0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ w (b:=x) (c:=0))
  refine ⟨?_,?_,?_⟩
  · rw [← sub_eq_zero,a,mul_eq_zero,or_iff_right w.ne',mul_eq_zero,sub_eq_zero,root_iff q,or_comm]
  · rw [← sub_neg,a,neg,mul_neg_iff,sub_neg,sub_pos,y,b]
    exact ⟨fun h => h.elim (fun x => ((c.trans x.1).not_ge x.2.le).elim)
      (fun x => x.symm),fun h => .inr h.symm⟩
  rw [gt_iff_lt,← sub_pos,a,mul_pos_iff_of_pos_left w,mul_pos_iff,sub_pos,sub_neg,y,b]
  exact ⟨fun h => h.elim (fun x => .inr x.1) (fun x => .inl x.2),
    fun h => h.elim (fun x => .inr ⟨x.trans c,x⟩) (fun x => .inl ⟨x,c.trans x⟩)⟩

theorem two_crossings (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4))
    (q : 0<z) : forcingSum A z=forcingSum B z ↔
      frequency A=frequency B ∨ z=Charge.cross ∨ z=1 := by
  obtain ⟨i,⟨u,e⟩,_⟩ := extra_spectrum p a
  obtain ⟨j,⟨v,f⟩,_⟩ := extra_spectrum p b
  rw [sum_at_pattern p a u e,sum_at_pattern p b v f,e,f]
  change profileAt n i z=profileAt n j z ↔ _
  rcases lt_trichotomy i j with h|h|h
  · rw [or_iff_right (fun r => h.ne (pattern_inj p u v r))]
    exact (compare_profile q h v).1
  · subst i
    simp
  rw [or_iff_right (fun r => h.ne (pattern_inj p v u r.symm)),eq_comm]
  exact (compare_profile q h u).1

theorem positive_order (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4))
    (o : frequency B (4*n+4)<frequency A (4*n+4)) (q : 0<z) :
    (forcingSum A z<forcingSum B z ↔ Charge.cross<z ∧ z<1) ∧
    (forcingSum A z>forcingSum B z ↔ z<Charge.cross ∨ 1<z) := by
  obtain ⟨i,⟨u,e⟩,_⟩ := extra_spectrum p a
  obtain ⟨j,⟨v,f⟩,_⟩ := extra_spectrum p b
  rw [e,f,low_at p u,low_at p v] at o
  have h : i<j := by
    rcases lt_trichotomy i j with y|y|y
    · exact y
    · exact (o.ne (congrArg _ y.symm)).elim
    exact (o.not_ge (low_descends y u).le).elim
  rw [sum_at_pattern p a u e,sum_at_pattern p b v f]
  exact (compare_profile q h v).2

end Hex.Honey
