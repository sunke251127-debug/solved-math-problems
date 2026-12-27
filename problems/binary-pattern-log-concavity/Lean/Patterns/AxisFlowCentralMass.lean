import Patterns.AxisFlowCentralLimit
import Patterns.AxisFlowCentralRatio
import Patterns.AxisFlowCentralDistance

/-!
# Comparing adjacent masses over a single step

At lower order the mean at the last offset is enough.
The Pascal identity turns it into the same geometric
lower bound on all the consecutive mass ratios.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem mass_ratio (hf : 0 < f s) (h : g (s+1) = f (s+1)+f s)
    (ht : q*(freeMean f s+((s:ℝ)+1)) ≤ freeMean f s) :
    q*g (s+1) ≤ f (s+1) := by
  have he := mul_le_mul_of_nonneg_right ht hf.le
  rw [mul_assoc,add_mul,mean_mul hf,firstMoment] at he
  rw [h]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s+1 by positivity)
  linarith only [he]

theorem Inside.order_move (h : Inside p n (i+2) b s) (hab : a ≤ b)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2) :
    freeMean (tier m p n i b) s ≤ freeMean (tier m p n i a) s ∧
    freeMean (tier m p n i a) s-freeMean (tier m p n i b) s ≤ (b:ℝ)-a := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ht := h.lower (Nat.le_succ s)
  exact ⟨ht.before hab m hp (by omega) hi,(ht.full_move hab m hp (by omega) hi).2⟩

def Reaches (m : Model Z) (p n i s a : ℕ) (T : ℝ) : Prop :=
  205/1000*p ≤ T ∧ T ≤ 23/50*p ∧
    T*((s:ℝ)+1)-2*p ≤ freeMean (tier m p n i (a+p)) s+((s:ℝ)+1)

theorem Inside.distance_bound (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2)
    (ht : Reaches m p n i s a T) :
    2/3*T*walk m p n i a (s+1) ≤
    ∑ j ∈ range p, ((j:ℝ)+1)*tier m p n i (a+j+1) (s+1) := by
  obtain ⟨q,hq,hu,hl,hw⟩ := shared_radius hp
    (by exact_mod_cast (by omega : 277 ≤ s+1) : (277:ℝ) ≤ (s:ℝ)+1) ht.1 ht.2.1
  have hf := h.pair.fewer (by omega : i ≤ i+2)
  have hn : 0 ≤ walk m p n i a (s+1) := by
    unfold walk
    apply sum_nonneg
    intro j hj
    have := mem_range.mp hj
    exact ((hf.earlier (by omega : a+j+1 ≤ a+p)).mass_pos m hp (by omega) (by omega)).2.le
  apply le_trans (mul_le_mul_of_nonneg_right hl hn)
  apply geo_compare (f:=fun j => tier m p n i (a+j+1) (s+1)) (by omega) hq hu
  intro j hj
  have hb : a+j+1+1 ≤ a+p := by omega
  have hg := hf.earlier hb
  rw [show a+(j+1)+1=a+j+1+1 by omega]
  apply mass_ratio (hg.mass_pos m hp (by omega) (by omega)).1
    (tier_pascal m p n i (a+j+1) s hg.le)
  exact hw _ (ht.2.2.trans (add_le_add (h.pair.order_move hb m hp hs hi).1 le_rfl))

end Patterns.Weighted.AxisFlow
