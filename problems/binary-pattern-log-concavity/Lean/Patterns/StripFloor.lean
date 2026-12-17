import Patterns.StripClass

/-! A single sharp bound across the four orientations and an unbounded length range. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

def common (P : ℕ) (u : ℝ) := (2:ℝ)/3*(1-2*u/(P:ℝ)^2)

theorem common_le (P : ℕ) (hp : 1 ≤ P) (hl : P ≤ w.a+w.b) (u : ℝ) (hu : w.z ≤ u) :
    common P u ≤ w.best false 1 := by
  apply le_trans _ w.all_orientation_floor.1
  have h : (P:ℝ) ≤ (w.a:ℝ)+w.b := by exact_mod_cast hl
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  unfold common
  have hu' := w.hz.trans hu
  gcongr

theorem common_eq_iff (P : ℕ) (hp : 1 ≤ P) (hl : P ≤ w.a+w.b) (u : ℝ) (hu : w.z ≤ u) :
    w.best false 1 = common P u ↔
      w.base=true ∧ w.start=true ∧ w.z=u ∧ (P=w.a+w.b ∨ u=0) := by
  have hz := w.hz
  have hu' := hz.trans hu
  have hh' : common (w.a+w.b) w.z ≤ w.best false 1 := by
    simpa [common] using w.all_orientation_floor.1
  have h : (P:ℝ) ≤ (w.a:ℝ)+w.b := by exact_mod_cast hl
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have hp'' := hp'.trans_le h
  constructor
  · intro he
    have he' : common (w.a+w.b) w.z ≤ common P u := hh'.trans_eq he
    simp only [common,Nat.cast_add] at he'
    have hq : 2*u/(P:ℝ)^2 ≤ 2*w.z/((w.a:ℝ)+w.b)^2 := by linarith only [he']
    have ha : w.z=u := by
      by_contra! hne
      apply hq.not_gt
      have ha := lt_of_le_of_ne hu hne
      exact (div_lt_div_of_pos_right (by linarith : 2*w.z < 2*u)
        (sq_pos_of_pos hp'')).trans_le (by gcongr)
    have hb : P=w.a+w.b ∨ u=0 := by
      by_contra! hne
      apply hq.not_gt
      rw [ha]
      have ha' := lt_of_le_of_ne hu' (Ne.symm hne.2)
      have hh' : (P:ℝ) < (w.a:ℝ)+w.b := by exact_mod_cast lt_of_le_of_ne hl hne.1
      gcongr
    have ht : w.best false 1 = common (w.a+w.b) w.z := by
      rw [he,ha]
      rcases hb with rfl|rfl
      · rfl
      · simp [common]
    have hbs := w.all_orientation_floor.2.mp (by simpa [common] using ht)
    exact ⟨hbs.1,hbs.2,ha,hb⟩
  · rintro ⟨hb,hs,rfl,h⟩
    rw [w.all_orientation_floor.2.mpr ⟨hb,hs⟩]
    rcases h with rfl|h
    · simp [common]
    · simp [h,common]

theorem all_common (P : ℕ) (hp : 1 ≤ P) (hl : P ≤ w.a+w.b) (u : ℝ) (hu : w.z ≤ u)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hi : 0 < w.words n k) :
    common P u < w.gap false n k :=
  (w.common_le P hp hl u hu).trans_lt (w.all_cutoff_bound false 1 le_rfl n k hn hk hi)

theorem common_sInf (P : ℕ) (hp : 1 ≤ P) (u : ℝ) (hz : 0 ≤ u) (hu : u ≤ 1) (N : ℕ) :
    sInf {x : ℝ | ∃ (v : Family) (n k : ℕ), P ≤ v.a+v.b ∧ v.z ≤ u ∧ 1 ≤ n ∧ N ≤ n ∧
      1 ≤ k ∧ 0 < v.words n k ∧ x = v.gap false n k} = common P u := by
  let v : Family := ⟨true,true,P,0,by omega,u,hz,hu⟩
  have hv : v.best false 1 = common P u :=
    (v.common_eq_iff P hp le_rfl u le_rfl).mpr ⟨rfl,rfl,rfl,Or.inl rfl⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,hn',hk,hi,_⟩ := v.larger_fails false 1 le_rfl _ (lt_add_one _) N
    exact ⟨_,v,n,k,le_rfl,le_rfl,hn,hn',by omega,hi,rfl⟩
  · rintro _ ⟨a,n,k,hl,ha,hn,_,hk,hi,rfl⟩
    exact (a.all_common P hp hl u ha n k hn hk hi).le
  · intro x hx
    obtain ⟨n,k,hn,hn',hk,hi,ht⟩ := v.larger_fails false 1 le_rfl x (hv.trans_lt hx) N
    exact ⟨_,⟨v,n,k,le_rfl,le_rfl,hn,hn',by omega,hi,rfl⟩,ht⟩

end Patterns.Weighted.Family
