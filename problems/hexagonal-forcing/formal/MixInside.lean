import MixCarry

/-! Three occupied sites away from both ends. Recover the unordered pairs and their common orientation. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

def Align (x a b y i c d j : ℕ) : Prop :=
  (x=i ∧ a=c ∧ b=d ∧ y=j) ∨ (x=j ∧ a=d ∧ b=c ∧ y=i)

theorem from_pairs (hx : Swap x y i j) (ha : Swap a b c d)
    (hw : Swap (x+a) (y+b) (i+c) (j+d)) : Align x a b y i c d j := by
  unfold Swap at *
  unfold Align
  omega

theorem mix_inner (h : Inner x a b y) (g : Inner i c d j)
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    Align x a b y i c d j := by
  have state (t : ℕ) : Match t x y i j ∧ Match t a b c d ∧ Match t (x+a) (y+b) (i+c) (j+d) := by
    induction t with
    | zero => exact ⟨Match.zero _ _ _ _,Match.zero _ _ _ _,Match.zero _ _ _ _⟩
    | succ t ih =>
      obtain ⟨f,p,l⟩ := ih
      have hy : -1≤hits t a b c d ∧ hits t a b c d≤1 := by
        have r := no_carry h g f p l e
        have u := no_carry g h f.flip p.flip l.flip e.symm
        rw [hits_flip t a b c d] at u
        have := hits_bounds t a b c d
        omega
      have z := no_digit _ _ _ (hits_bounds t x y i j) hy
        (hits_bounds t (x+a) (y+b) (i+c) (j+d)) (digit_mix h g f p l e)
      exact ⟨f.more z.1,p.more z.2.1,l.more z.2.2⟩
  obtain ⟨f,p,l⟩ := state (x+y+a+b+1)
  exact from_pairs (f.finish (by omega) (by omega)) (p.finish (by omega) (by omega))
    (l.finish (by omega) (by omega))

end
end Hex.Honey.Low
