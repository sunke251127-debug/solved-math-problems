import Patterns.WindowBase

/-! Propagate the weight comparisons to all tiling indices. -/

noncomputable section
namespace Patterns.Weighted.Window

variable (m t : Model)

theorem plain_weight (hp : m.p=t.p) (he : m.boundary=t.boundary) (hz : m.z ≤ t.z)
    (j : ℕ) : plainSize m j ≤ plainSize t j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [plainSize,mass]
    | 1 =>
      simp only [plainSize,mass,hp,he,pow_one]
      exact div_le_div_of_nonneg_right hz (sq_nonneg _)
    | j+2 =>
      rw [plain_step,plain_step]
      exact mul_le_mul (ih j (by omega)) (step_sq m t hp he hz j)
        (sq_nonneg _) (plain_nonneg t j)

private theorem edge_move (hp : m.p=t.p) (he : m.boundary=t.boundary) (hz : m.z ≤ t.z)
    (j : ℕ) (hj : 1 ≤ j) (h : edgeSize m j ≤ edgeSize t j) :
    edgeSize m (j+2) ≤ edgeSize t (j+2) := by
  rw [edge_step _ _ hj,edge_step _ _ hj]
  exact mul_le_mul h (step_sq m t hp he hz j) (sq_nonneg _) (edge_nonneg t j)

theorem edge_weight (hp : m.p=t.p) (he : m.boundary=1) (hf : t.boundary=1)
    (hz : m.z ≤ t.z) (hp2 : 2 ≤ t.p)
    (i : ℕ) : edgeSize m (2*i+2) ≤ edgeSize t (2*i+2) := by
  induction i with
  | zero =>
    unfold edgeSize
    rw [div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _))]
    norm_num [mass,he,hf,hp]
    exact pair_high t.p m.z t.z hp2 m.hz hz t.hz'
  | succ i ih =>
    rw [show 2*(i+1)+2=2*i+2+2 by omega]
    exact edge_move m t hp (he.trans hf.symm) hz _ (by omega) ih

theorem edge_weight_pair (hp : m.p=1) (hq : t.p=1) (he : m.boundary=1) (hf : t.boundary=1)
    (hz : (m.z ≤ t.z ∧ t.z ≤ 2/3) ∨ (2/3 ≤ t.z ∧ t.z ≤ m.z)) :
    edgeSize m 2 ≤ edgeSize t 2 := by
  unfold edgeSize
  rw [div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _))]
  simpa [mass,he,hf,hp,hq] using pair_one _ _ m.hz t.hz hz

private theorem edge_four (hp : m.p=1) (he : m.boundary=1) :
    mass m 4 = 2+5*m.z+m.z^2 := by
  norm_num [mass,hp,he]
  ring

theorem edge_weight_large (hp : m.p=1) (hq : t.p=1) (he : m.boundary=1) (hf : t.boundary=1)
    (hz : m.z ≤ t.z) (i : ℕ) : edgeSize m (2*i+4) ≤ edgeSize t (2*i+4) := by
  induction i with
  | zero =>
    change edgeSize m 4 ≤ edgeSize t 4
    unfold edgeSize
    rw [div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _)),
      edge_four m hp he,edge_four t hq hf,hp,hq]
    norm_num
    exact four_one m.z t.z m.hz hz t.hz'
  | succ i ih =>
    rw [show 2*(i+1)+4=2*i+4+2 by omega]
    exact edge_move m t (hp.trans hq.symm) (he.trans hf.symm) hz _ (by omega) ih

end Patterns.Weighted.Window
