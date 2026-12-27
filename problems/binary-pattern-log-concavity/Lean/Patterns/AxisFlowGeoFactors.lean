import Patterns.AxisFlowGeoBounds
import Patterns.DimerPathSplit

/-!
# The tilted mass of a path as a product of blocks

Factor the finite path polynomial in the activity
and restore the ordinary mass in each factor. Only
the nonnegativity of the factors' parameters is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Polynomial PathSpectrum Set Filter Topology

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

def cluster (p : ℕ) (z : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 1
  | b::l, q => blockMass p (b*z) q*cluster p z l q

def indexMass (p : ℕ) (z : ℝ) (i : ℕ) (q : ℝ) :=
  words p q^i * eval (z*q^p/words p q^2) (path i)

theorem cluster_eval (hp : 0 < p) (hq : 0 < q) (hu : q < 1) (z : ℝ) (r : List ℝ) :
    words p q^(2*r.length) * eval (z*q^p/words p q^2) (series r) = cluster p z r q := by
  have hs := words_pos hp hq hu
  induction r with
  | nil => simp [series,cluster]
  | cons b r ih =>
    have hf : PathSpectrum.factor b = C b*X+1 := rfl
    rw [cluster,← ih,series,hf,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_one,
      List.length_cons,Nat.mul_succ,pow_add,blockMass]
    field_simp <;> ring

theorem index_recur (hp : 0 < p) (hq : 0 < q) (hu : q < 1) (z : ℝ) (i : ℕ) :
    indexMass p z (i+2) q = words p q*indexMass p z (i+1) q+
      z*q^p*indexMass p z i q := by
  have hs := words_pos hp hq hu
  rw [indexMass,indexMass,indexMass,path,eval_add,eval_mul,eval_X,pow_add,pow_succ (words p q) i]
  field_simp

def InBand (p i : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ E V : ℝ → ℝ, GeoLaw F E V ∧ ∀ q, 0 < q → q < 1 → VarianceLine p i q (E q) (V q)

theorem InBand.mul (h : InBand p i F) (h' : InBand p j G) :
    InBand p (i+j) (fun q => F q*G q) := by
  obtain ⟨E,V,hf,he⟩ := h
  obtain ⟨H,W,hg,hh⟩ := h'
  exact ⟨_,_,hf.times hg,fun q hq hu => (he q hq hu).add (hh q hq hu)⟩

theorem InBand.same (h : InBand p i F) (he : ∀ q, 0 < q → q < 1 → G q = F q) :
    InBand p i G := by
  obtain ⟨E,V,hf,ht⟩ := h
  refine ⟨E,V,⟨?_,?_,hf.second⟩,ht⟩
  · intro q hq hu
    rw [he q hq hu]
    exact hf.pos hq hu
  intro q hq hu
  rw [he q hq hu]
  apply (hf.first hq hu).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq hu] with t ht
  exact he t ht.1 ht.2

end Patterns.Weighted.AxisFlow
