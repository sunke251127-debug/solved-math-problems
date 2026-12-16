import Patterns.TiltForward

/-! Reflection swaps the neighbors of a central coefficient and
converts forward adjacent-ratio convexity into its backward counterpart. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {i j m n k l : ℕ} {a b f g : Coeffs} {r : ℝ}

def rev (m : ℕ) (a : Coeffs) (i : ℕ) := if i ≤ m then a (m-i) else 0

theorem rev_val (a : Coeffs) (h : i ≤ m) : rev m a i = a (m-i) := if_pos h

theorem rev_rev (ha : ∀ i, m < i → a i=0) : rev m (rev m a) = a := by
  funext i
  rcases le_or_gt i m with h|h
  · rw [rev_val _ h,rev_val _ (by omega : m-i ≤ m),show m-(m-i)=i by omega]
  · simp [rev,h.not_ge,ha i h]

theorem rev_mul (m : ℕ) (a b : Coeffs) :
    rev m (a*b) = rev m a * rev m b := by
  funext i
  simp only [rev,Pi.mul_apply]
  split <;> simp

theorem Base.rev (hf : Base m f) : Base m (Relative.rev m f) := by
  refine ⟨fun i hi => ?_,fun i hi => if_neg hi.not_ge⟩
  rw [rev_val _ hi]
  exact hf.pos _ (by omega)

theorem Row.rev (ha : Row m a) : Row m (Relative.rev m a) := by
  have hn (i : ℕ) : 0 ≤ Relative.rev m a i := by
    unfold Relative.rev
    split
    · exact ha.nn _
    · exact le_rfl
  refine ⟨hn,fun i hi => if_neg hi.not_ge,?_⟩
  intro u v d huv
  rcases le_or_gt (v+d) m with h|h
  · rw [rev_val _ h,rev_val _ (by omega : u ≤ m),rev_val _ (by omega : u+d ≤ m),
      rev_val _ (by omega : v ≤ m),mul_comm,mul_comm (a (m-(u+d)))]
    have hh := ha.cross (m-(v+d)) (m-(u+d)) d (by omega)
    rwa [show m-(u+d)+d=m-u by omega,show m-(v+d)+d=m-v by omega] at hh
  · rw [show Relative.rev m a (v+d)=0 from if_neg h.not_ge,mul_zero]
    exact mul_nonneg (hn _) (hn _)

theorem Geo.rev (ha : Geo a) (m : ℕ) : Geo (Relative.rev m a) := by
  obtain ⟨c,t,hc,ht,he⟩ := ha
  refine ⟨c*t^m,t⁻¹,by positivity,by positivity,?_⟩
  intro i hi
  by_cases h : i ≤ m
  · rw [rev_val _ h] at hi ⊢
    rw [he _ hi,inv_pow,← div_eq_mul_inv,eq_div_iff (pow_pos ht _).ne',
      mul_assoc,← pow_add,Nat.sub_add_cancel h]
  · simp [Relative.rev,h] at hi

private theorem padded (ha : ∀ i, m < i → a i=0) (hb : ∀ i, n < i → b i=0) (k : ℕ) :
    convolve a b k =
      ∑ i ∈ range (m+1), if i ≤ k ∧ k-i ≤ n then a i*b (k-i) else 0 := by
  let p (i : ℕ) := i ≤ k ∧ k-i ≤ n
  have he : convolve a b k =
      ∑ i ∈ range (k+1), if p i then a i*b (k-i) else 0 := by
    unfold convolve
    refine sum_congr rfl fun i hi => ?_
    have him := mem_range.mp hi
    unfold p
    split
    · rfl
    · rw [hb _ (by omega : n < k-i),mul_zero]
  rw [he]
  rcases le_total k m with h|h
  · apply sum_subset (range_mono (by omega : k+1 ≤ m+1))
    intro i _ hi
    have := not_lt.mp (mt mem_range.mpr hi)
    exact if_neg (by unfold p; omega)
  · symm
    apply sum_subset (range_mono (by omega : m+1 ≤ k+1))
    intro i _ hi
    have := not_lt.mp (mt mem_range.mpr hi)
    split
    · rw [ha _ (by omega : m < i),zero_mul]
    · rfl

theorem mix_rev (ha : Row m a) (hb : Row n b) (f g : Coeffs) (h : k+l=m+n) :
    mix (rev m f) (rev n g) (rev m a) (rev n b) l = mix f g a b k := by
  have ho {u : ℕ} {x : Coeffs} (y : Coeffs) (hx : Row u x) (i : ℕ) (hi : u < i) :
      (y*x) i=0 := by simp [hx.off i hi]
  unfold mix
  rw [padded (ho _ ha.rev) (ho _ hb.rev),padded (ho _ ha) (ho _ hb),
      ← rev_mul,← rev_mul,← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  split_ifs <;> try omega
  · rw [rev_val _ (by omega : m+1-1-i ≤ m),
      rev_val _ (by omega : l-(m+1-1-i) ≤ n),
      show m-(m+1-1-i)=i by omega,show n-(l-(m+1-1-i))=k-i by omega]
  · rfl

theorem Universal.rev (hu : Universal m n f g k r) (he : k+l+2=m+n) :
    Universal m n (Relative.rev m f) (Relative.rev n g) l r := by
  intro a b ha hb
  have e (u v : ℕ) (h : u+v=m+n) :
      mix (Relative.rev m f) (Relative.rev n g) a b v =
        mix f g (Relative.rev m a) (Relative.rev n b) u := by
    simpa only [rev_rev ha.off,rev_rev hb.off] using mix_rev ha.rev hb.rev f g h
  rw [e (k+2) l (by omega),e k (l+2) (by omega),e (k+1) (l+1) (by omega),mul_comm]
  exact hu _ _ ha.rev hb.rev

theorem Hit.rev (h : Hit m n f g k r a b) (he : k+l+2=m+n) :
    Hit m n (Relative.rev m f) (Relative.rev n g) l r (Relative.rev m a) (Relative.rev n b) := by
  refine ⟨h.left.rev,h.right.rev,?_,?_⟩
  · rw [mix_rev h.left h.right f g (by omega : k+1+(l+1)=m+n)]
    exact h.mid
  · rw [mix_rev h.left h.right f g (by omega : k+2+l=m+n),
      mix_rev h.left h.right f g (by omega : k+(l+2)=m+n),
      mix_rev h.left h.right f g (by omega : k+1+(l+1)=m+n),mul_comm]
    exact h.eq

theorem upper_edge (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g)
    (hc : StrictForward n (rev n g)) (hl : Row n g) (hr : 0 < r)
    (hu : Universal m n f g k r) (hb : Geo b) (he : i+(j+1)=k+1)
    (hi : 0 < a i) (hj : 0 < b (j+1)) (hm : i < m) : 0 < a (i+1) := by
  have hn := h.right.inside hj
  let v := m+n-(k+2)
  have hv : k+v+2=m+n := by unfold v; omega
  have ho := lower_edge (h.rev hv) hf.rev hg.rev hc hl.rev hr (hu.rev hv) (hb.rev n)
    (by omega : m-(i+1)+1+(n-(j+1))=v+1)
    (by rw [rev_val _ (by omega : m-(i+1)+1 ≤ m),show m-(m-(i+1)+1)=i by omega]; exact hi)
    (by rw [rev_val _ (by omega : n-(j+1) ≤ n),show n-(n-(j+1))=j+1 by omega]; exact hj)
    (by omega)
  rwa [rev_val _ (by omega : m-(i+1) ≤ m),show m-(m-(i+1))=i+1 by omega] at ho

end Patterns.Relative
