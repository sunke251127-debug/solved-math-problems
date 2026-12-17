import Patterns.DimerBlock
import Patterns.GridPass

/-! A cone of elementary blocks. Polarised inequalities on its
generators pass to the entire cone by bilinearity. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def corner (p h l : ℕ) (u : Grid.Corner) : Coeffs :=
  block p l h 0 + (u.edge:ℝ) • block p l (h-1) 0 +
  (u.single:ℝ) • block p l (h-2) 1 + (u.mixed:ℝ) • block p l (h-3) 1 +
  (u.double:ℝ) • block p l 0 2

theorem corner_eq (p h l : ℕ) (hl : 1 ≤ l) (u : Grid.Corner) (t : ℕ) :
    corner p h l u t=(Grid.value h l u p t:ℝ) := by
  simp only [corner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,block_eq _ _ _ _ _ hl,
    Grid.value,Int.cast_add,Int.cast_mul]

theorem corner_extra (p h l : ℕ) (u : Grid.Corner) :
    unitPart ⊛ corner p h l u=corner p h (l+1) u := by
  simp only [corner,Length.add_right,right_scale,block_outer]

inductive Cone (p h l : ℕ) (us : List Grid.Corner) : Coeffs → Prop
  | base {u} (hu : u ∈ us) (he : 0 ≤ u.edge) (ha : 0 ≤ u.single)
      (hb : 0 ≤ u.mixed) (hc : 0 ≤ u.double) : Cone p h l us (corner p h l u)
  | add {X Y} (hx : Cone p h l us X) (hy : Cone p h l us Y) : Cone p h l us (X+Y)
  | scale {X} {z : ℝ} (hx : Cone p h l us X) (hz : 0 ≤ z) : Cone p h l us (z • X)

variable {p h l : ℕ} {us : List Grid.Corner} {X Y : Coeffs} {z : ℝ}

theorem Free.add (hx : Free l X) (hy : Free l Y) : Free l (X+Y) := by
  obtain ⟨B,hb,rfl⟩ := hx
  obtain ⟨C,hc,rfl⟩ := hy
  exact ⟨B+C,fun i => add_nonneg (hb i) (hc i),(Length.add_left _ _ _).symm⟩

theorem Free.scale (hx : Free l X) (hz : 0 ≤ z) : Free l (z • X) := by
  obtain ⟨B,hb,rfl⟩ := hx
  exact ⟨z • B,fun i => mul_nonneg hz (hb i),(scale_product _ _ _).symm⟩

theorem Free.zero (hx : Free l X) (hl : 1 ≤ l) : X 0=0 := by
  obtain ⟨B,hb,rfl⟩ := hx
  simp [convolve,(unit_kernel.factors l hl).reg.zero]

theorem Cone.free (hx : Cone p h l us X) : Free l X := by
  induction hx with
  | base hu he ha hb hc =>
    unfold corner
    apply Free.add
    · apply Free.add
      · apply Free.add
        · exact (block_free _ _ _ _).add ((block_free _ _ _ _).scale (by exact_mod_cast he))
        exact (block_free _ _ _ _).scale (by exact_mod_cast ha)
      exact (block_free _ _ _ _).scale (by exact_mod_cast hb)
    exact (block_free _ _ _ _).scale (by exact_mod_cast hc)
  | add _ _ ha hb => exact ha.add hb
  | scale _ hz ha => exact ha.scale hz

theorem Cone.extra (hx : Cone p h l us X) : Cone p h (l+1) us (unitPart ⊛ X) := by
  induction hx with
  | base hu he ha hb hc => rw [corner_extra]; exact Cone.base hu he ha hb hc
  | add _ _ ha hb => rw [Length.add_right]; exact ha.add hb
  | scale _ hz ha => rw [right_scale]; exact ha.scale hz

theorem Cone.polar (hx : Cone p h l us X) (hy : Cone p h l us Y) (B : Coeffs → Coeffs → ℝ)
    (sym : ∀ a b, B a b=B b a)
    (add : ∀ a b c, B (a+b) c=B a c+B b c)
    (sm : ∀ (r : ℝ) a b, B (r • a) b=r*B a b)
    (ok : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ B (corner p h l u) (corner p h l v)) :
    0 ≤ B X Y := by
  have one {a b : Coeffs} (ha : Cone p h l us a)
      (h0 : ∀ u ∈ us, 0 ≤ B (corner p h l u) b) : 0 ≤ B a b := by
    induction ha with
    | base hu _ _ _ _ => exact h0 _ hu
    | add _ _ ha hb => rw [add]; exact add_nonneg ha hb
    | scale _ hz ha => rw [sm]; exact mul_nonneg hz ha
  apply one hx
  intro u hu
  rw [sym]
  exact one hy (fun v hv => ok v hv u hu)

end Patterns.Weighted.Dimer
