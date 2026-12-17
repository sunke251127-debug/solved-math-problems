import Patterns.DensityVariance

/-! The profile of the two-run matrix at positive real radius x.
The length of the extra pattern is p+2. The parameter e is the monomer
fraction at this radius. All four boundary conditions give the same profile. -/

noncomputable section
namespace Patterns.Density

def words (p : ℕ) (x : ℝ) : ℝ := x * (1-x^p)/(1-x)
def share (p : ℕ) (x z : ℝ) : ℝ :=
  words p x / Real.sqrt (words p x ^ 2 + 4*z*x^p)
def cost (p : ℕ) : ℝ := (p:ℝ)/2 - 1
def slope (p : ℕ) (x e : ℝ) : ℝ :=
  2 + geom x + (1-e)*cost p + e*mean p x
def spread (p : ℕ) (x e : ℝ) : ℝ :=
  geom x * (1 + geom x) + e*variance p x +
    e*(1-e^2)*(cost p - mean p x)^2
def profile (p : ℕ) (x z : ℝ) : ℝ :=
  slope p x (share p x z)^2 / spread p x (share p x z)

variable {p : ℕ} {x z : ℝ}

theorem words_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) : 0 < words p x :=
  div_pos (mul_pos hx (sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne'))) (sub_pos.mpr h)

theorem share_bounds (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < share p x z ∧ share p x z < 1 := by
  have hu := words_pos hp hx h
  have hpz : 0 < 4*z*x^p := by positivity
  unfold share
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact (Real.lt_sqrt hu.le).mpr (lt_add_of_pos_right _ hpz)

theorem spread_pos {e : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x < 1)
    (he : 0 < e) (he' : e < 1) : 0 < spread p x e := by
  have hm := geom_pos hx h
  have hv := variance_nonneg hp hx h
  have hs : 0 < 1-e^2 := by nlinarith
  unfold spread
  positivity

/-- The exact weight selecting share 5/6, with no approximation to a root. -/
def witness (p : ℕ) (x : ℝ) : ℝ := 11 * words p x ^ 2 / (100 * x^p)

theorem witness_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    0 < witness p x := by
  have hu := words_pos hp hx h
  unfold witness
  positivity

theorem witness_share (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    share p x (witness p x) = 5/6 := by
  have hu := words_pos hp hx h
  have he : words p x ^ 2 + 4*witness p x*x^p = (6*words p x / 5)^2 := by
    unfold witness
    field_simp
    ring
  unfold share
  rw [he, Real.sqrt_sq (by positivity)]
  field_simp

end Patterns.Density
