import LowBoundary

/-! An occupied end turns the two-support comparison into a linear relation. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

def Clear (r s : ℝ) : Prop :=
  ∀ ⦃a b x y : ℕ⦄, r*(q^x-q^y)+s*(q^a-q^b)=0 → x=y ∧ a=b

theorem clear_of {l m f g : ℕ} (p : Weight r l f) (w : Weight s m g)
    (sep : ∀ i j : ℤ, -1≤i ∧ i≤1 → -1≤j ∧ j≤1 →
      -((f:ℤ)+g)≤l*i+m*j ∧ l*i+m*j≤(f:ℤ)+g → i=0 ∧ j=0) :
    Clear r s := by
  intro a b x y e
  have state (t : ℕ) : Before t x y ∧ Before t a b := by
    induction t with
    | zero => exact ⟨Before.zero _ _,Before.zero _ _⟩
    | succ t ih =>
      have z := ((ih.1.scale p).add (ih.2.scale w)).at_zero e
      push_cast at z
      have h := sep _ _ (mark_bounds t x y) (mark_bounds t a b) z
      exact ⟨ih.1.more h.1,ih.2.more h.2⟩
  have u := state (a+x+1)
  exact ⟨u.1.finish (by omega),u.2.finish (by omega)⟩

theorem clear42 : Clear (head 4 2+gap 2*q) (tail 4 2-gap 2) := by
  apply clear_of weightY42 weightZ42
  intros
  omega

theorem clear43 : Clear (head 4 3+gap 3*q) (tail 4 3-gap 3) := by
  apply clear_of weightY43 weightZ43
  intros
  omega

theorem clear63 : Clear (head 6 3+gap 3*q) (tail 6 3-gap 3) := by
  apply clear_of weightY63 weightZ63
  intros
  omega

theorem spread_turn (r s u X Z Y : ℝ) : spread r s u X Z Y = spread s r u Y Z X := by
  unfold spread
  ring

theorem spread_left (h : Clear (head s u+gap u*q) (tail s u-gap u))
    (l : a+y=b+j)
    (e : spread r s u (q^0) (q^a) (q^y) = spread r s u (q^0) (q^b) (q^j)) :
    y=j ∧ a=b := by
  have p : q^a*q^y=q^b*q^j := by rw [← pow_add,← pow_add,l]
  apply h
  simp only [spread,pow_zero] at e
  linear_combination e - tail r u * p


end
end Hex.Honey.Low
