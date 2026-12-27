import LargeEndpoint

/-! Exact multilinearity of the local two-coordinate messages. -/
namespace Hex.Honey.Branch
variable {x y u v : Vec} {p q : Prop}

theorem Comparison.combine (h : Comparison x y p) (g : Comparison u v q)
    {a b : ℕ} (i : 0<a) (j : 0<b) :
    Comparison (mix a b x u) (mix a b y v) (p ∧ q) :=
  ⟨h.lower.mix_le g.lower a b,
    (h.lower.mix_eq g.lower i j).trans (and_congr h.equal g.equal)⟩

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}
variable {d : D.Gate → ℕ}

noncomputable def feed (d : D.Gate → ℕ) (K : Finset D.Gate) : D.WeightFn :=
  fun s => ∏ u ∈ K, (X (d u)).get (D.activeAt u s)
noncomputable def mixed (d : D.Gate → ℕ) (K R : Finset D.Gate) : D.WeightFn :=
  fun s => D.feed d R s*D.lowWeight K s

theorem mixed_step (n : u ∉ R) (p : u ∉ K) (d : D.Gate → ℕ) (s) :
    D.mixed d K (insert u R) s =
      (coeff (d u)).off*D.mixed d K R s +
        (coeff (d u)).on*D.mixed d (insert u K) R s := by
  simp only [mixed,feed,lowWeight,prod_insert n,prod_insert p,X_expand]
  ring

theorem reply_add (P Q F : D.WeightFn) (a b : ℕ) (g : ∀ s, F s=a*P s+b*Q s)
    (i : D.Area) (t : D.Gate) :
    D.reply i t F=Branch.mix a b (D.reply i t P) (D.reply i t Q) := by
  have h (c) : D.yieldAt i t F c = a*D.yieldAt i t P c+b*D.yieldAt i t Q c := by
    rw [yieldAt,yieldAt,yieldAt,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    split
    · exact g s
    simp
  exact Branch.ext (h false) (h true)

theorem reply_step (n : u ∉ R) (p : u ∉ K) (d : D.Gate → ℕ) (i : D.Area) (t : D.Gate) :
    D.reply i t (D.mixed d K (insert u R)) =
      Branch.mix (coeff (d u)).off (coeff (d u)).on (D.reply i t (D.mixed d K R))
        (D.reply i t (D.mixed d (insert u K) R)) :=
  D.reply_add _ _ _ _ _ (D.mixed_step n p d) i t

theorem feed_positive (d : D.Gate → ℕ) (K : Finset D.Gate) (s) : 0 < D.feed d K s :=
  prod_pos fun _ _ => X_pos ..

theorem feed_here {A : Finset D.Block} (d : D.Gate → ℕ) (w : ∀ t ∈ K, t.val ∈ A) :
    D.LocalAt A (D.feed d K) := by
  intro s g h
  exact prod_congr rfl fun t m => by rw [D.same_active.mpr (h _ (w _ m))]

end Hex.Honey.World
