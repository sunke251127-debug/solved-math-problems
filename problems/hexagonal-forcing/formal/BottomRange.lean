import BottomPeak

/-! Both extremal words, uniformly over all admissible lengths and masses. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}

def Between (n r : ℕ) (W : List ℕ) : Prop :=
  excess (central n r)≤excess W ∧ excess W≤excess (peak n r)

theorem between_two (p : 0<n) (h : W.sum=2) (l : W.length=n+1) : Between n 2 W := by
  rcases two_cases h with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩
  · refine ⟨solo_min (by decide) l,?_⟩
    exact (solo_split (l.trans (peak_length p (by decide : 2≤(3:ℕ))).symm)).le
  exact ⟨(solo_split ((central_length n 2).trans l.symm)).le,split_max l⟩

theorem between_normal (p : 0<n) (h : Normal W) (l : W.length=n+1) : Between n 3 W := by
  rcases h with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩|⟨x,a,b,y,rfl⟩
  · refine ⟨solo_min (by decide) l,?_⟩
    have q := l.trans (peak_length p (by decide : 3≤(3:ℕ))).symm
    rw [peak] at q ⊢
    by_cases r : n=1
    · rw [if_pos r] at q ⊢
      exact (solo_double q).le
    rw [if_neg r] at q ⊢
    exact (solo_trio q).le
  · exact ⟨(solo_double ((central_length n 3).trans l.symm)).le,double_max l⟩
  exact ⟨(solo_trio ((central_length n 3).trans l.symm)).le,trio_max l⟩

theorem between (p : 0<n) (h : W.sum=t) (z : t≤3) (l : W.length=n+1) : Between n t W := by
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
  · have w : W=central n 0 := by
      rw [no_letters h,l]
      have u := no_letters (central_sum n 0)
      rwa [central_length,eq_comm] at u
    exact ⟨le_of_eq (congrArg excess w.symm),le_of_eq (congrArg excess w)⟩
  · obtain ⟨x,y,rfl⟩ := solo_one h
    exact ⟨solo_min (by decide) l,solo_max (by decide) l⟩
  · exact between_two p h l
  rcases normal h with g|g
  · exact between_normal p g l
  have f := between_normal p g (by simpa using l)
  unfold Between at *
  rwa [excess_reverse h] at f

theorem bounds (p : 0<n) (h : W.sum=t) (z : t≤3) (l : W.length=n+1) (k : ℕ) :
    readout k (central n t) k≤readout k W k ∧ readout k W k≤readout k (peak n t) k := by
  have f := between p h z l
  have a : central n t≠[] := by
    intro e
    have := central_length n t
    rw [e,List.length_nil] at this
    omega
  have b : W≠[] := by intro e;rw [e,List.length_nil] at l;omega
  exact ⟨(compare_excess a ((central_length n t).trans l.symm) ((central_sum n t).trans h.symm)
    k).mpr f.1,(compare_excess b (l.trans (peak_length p z).symm)
    (h.trans (peak_sum n z).symm) k).mpr f.2⟩

end
end Hex.Honey.Low
