import PulseFold

/-! First differing depth dominates all contributions farther in. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h : ℕ → ℤ}

private theorem earlier (u : Small n g) (v : Small n h) (s : a≤n)
    (p : ∀ i, i≤n → depth n i<depth n a → foldAt n g i=foldAt n h i)
    (t : foldAt n h a<foldAt n g a) :
    reduced n (foldAt n h)<reduced n (foldAt n g) := by
  let cost (i : ℕ) := 25*(foldAt n g i*dropAt n i-foldAt n h i*dropAt n i)+
    foldAt n h i*dropAt n a
  have m := drop_positive s
  have z (i) (e : i ∈ sites n) : 0≤cost i := by
    have l := in_sites.mp e
    have h1 := fold_pos v l
    have h2 := fold_pos u l
    have b := drop_positive l
    unfold cost
    rcases lt_trichotomy (depth n i) (depth n a) with k|k|k
    · rw [p i l k,sub_self, mul_zero, zero_add]
      exact mul_nonneg h1 m.le
    · have r : foldAt n h i<foldAt n g i := by
        rw [← fold_depth l,← fold_depth l g,k,fold_depth s,fold_depth s]
        exact t
      have y := mul_le_mul_of_nonneg_right r.le b.le
      exact add_nonneg (mul_nonneg (by decide) (sub_nonneg.mpr y)) (mul_nonneg h1 m.le)
    have r := mul_le_mul_of_nonneg_left (drop_deep s l k) h1
    have r' := mul_nonneg h2 b.le
    linarith only [r,r']
  have d : 25*dropAt n a ≤ cost a := by
    have q := mul_le_mul_of_nonneg_right (show foldAt n h a+1≤foldAt n g a by omega) m.le
    have q' := mul_nonneg (fold_pos v s) m.le
    unfold cost
    linarith only [q,q']
  have e := d.trans (single_le_sum (f:=cost) z (in_sites.mpr s))
  have x : ∑ i ∈ sites n, cost i =
      25*(reduced n (foldAt n g)-reduced n (foldAt n h))+stock n (foldAt n h)*dropAt n a := by
    simp only [cost,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,reduced,stock]
  rw [x, fold_total] at e
  have r := mul_le_mul_of_nonneg_right v.total m.le
  linarith only [e,r,m]

theorem low_iff (u : Small n g) (v : Small n h) :
    lowScore n g=lowScore n h ↔ ∀ i, i≤n → foldAt n g i=foldAt n h i := by
  constructor
  · intro p
    have x : reduced n (foldAt n g)=reduced n (foldAt n h) := by
      rw [reduced_fold,reduced_fold,same_stock u v p,p]
    by_contra! d
    obtain ⟨b,e,w⟩ := d
    let S := (sites n).filter fun i => foldAt n g i≠foldAt n h i
    have y : S.Nonempty := ⟨b,mem_filter.mpr ⟨in_sites.mpr e,w⟩⟩
    obtain ⟨a,m,t⟩ := exists_min_image S (depth n) y
    obtain ⟨l,z⟩ := mem_filter.mp m
    have r (i) (s : i≤n) (b : depth n i<depth n a) : foldAt n g i=foldAt n h i :=
      by_contra fun h => b.not_ge (t i (mem_filter.mpr ⟨in_sites.mpr s,h⟩))
    rcases lt_or_gt_of_ne z with c|c
    · exact (earlier v u (in_sites.mp l) (fun i j k => (r i j k).symm) c).ne x
    exact (earlier u v (in_sites.mp l) r c).ne x.symm
  intro p
  have y (f : ℕ → ℤ) :
      ∑ i ∈ sites n, foldAt n f i*loadAt n i=2*lowScore n f := by
    have z : ∑ i ∈ sites n, f (n-i)*loadAt n i=lowScore n f := by
      rw [lowScore,← reflect_sum n (fun i => f i*loadAt n i)]
      exact sum_congr rfl fun i u => by rw [load_symm (in_sites.mp u)]
    simp only [foldAt,add_mul,sum_add_distrib,z,lowScore,two_mul]
  have e := sum_congr (rfl : sites n=sites n) fun i t =>
    congrArg (fun x => x*loadAt n i) (p i (in_sites.mp t))
  dsimp only at e
  rw [y,y] at e
  omega

end Hex.Honey.Radial
