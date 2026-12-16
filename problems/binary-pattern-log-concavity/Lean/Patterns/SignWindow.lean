import Patterns.ConvDifferences

/-! A discrete one-sign-change criterion. Any initial segment of the
forward differences may be positive, followed by strictly negative
differences through the degree bound. -/

namespace Patterns.Conv.Differences

/-- Test a short list of values with a triangle of successive differences.
At the first nonpositive leading difference, require strict negativity from
then on. -/
def oneTurn : ℕ → List ℤ → Bool
  | 0, _ => true
  | d+1, v =>
    if 0 < v.headD 0 then oneTurn d (List.zipWith (· - ·) v.tail v)
    else rising (d+1) (v.map (fun a => -a))

private theorem shift_values (d : ℕ) (f : ℕ → ℤ) :
    List.zipWith (· - ·) (window f (d+1)).tail (window f (d+1)) =
      window (step f) d := by
  have cons (g : ℕ → ℤ) (k : ℕ) :
      window g (k+1) = g 0 :: window (fun n => g (n+1)) k := by
    simp [window,List.range_succ_eq_map,Function.comp_def]
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have h := ih (fun i => f (i+1))
    rw [cons (fun i => f (i+1)),List.tail_cons] at h
    rw [cons f,List.tail_cons,cons (fun i => f (i+1)),List.zipWith_cons_cons,
      h,cons (step f)]
    rfl

private theorem oneTurn_cases (f : ℕ → ℤ) (d : ℕ)
    (h : oneTurn (d+1) (window f (d+1))=true) :
    (0 < f 0 ∧ oneTurn d (window (step f) d)=true) ∨
      rising (d+1) (window (fun n => -f n) (d+1))=true := by
  have hd : (window f (d+1)).headD 0=f 0 := by
    simp [window,List.range_succ_eq_map]
  rw [oneTurn,hd,shift_values] at h
  split at h
  · exact .inl ⟨by assumption,h⟩
  · exact .inr (by simpa [window,Function.comp_def] using h)

namespace Degree

private theorem forever_neg {d : ℕ} {f : ℕ → ℤ} (hf : Degree d f)
    (hs : rising (d+1) (window (fun i => -f i) (d+1))=true) (n : ℕ) :
    f n < 0 := by
  have hg : Degree d (fun i => -f i) := by simpa using hf.scale (-1)
  exact neg_pos.mp (hg.positive hs n)

private theorem step_at_nonpos {d : ℕ} {f : ℕ → ℤ} (hf : Degree d f)
    (hs : oneTurn (d+1) (window f (d+1))=true) (n : ℕ) (hn : f n ≤ 0) :
    f (n+1) ≤ f n := by
  induction d generalizing f n with
  | zero =>
    rw [Degree] at hf
    exact (hf n).le
  | succ d ih =>
    rw [Degree] at hf
    rcases oneTurn_cases f (d+1) hs with ⟨h₀,hd⟩|hneg
    · induction n with
      | zero => omega
      | succ n hi =>
        have ht : step f n ≤ 0 := by
          unfold step
          by_cases he : f n ≤ 0
          · exact sub_nonpos.mpr (hi he)
          · omega
        exact sub_nonpos.mp ((ih hf hd n ht).trans ht)
    · have hneg' := ((rising_succ _ (d+1)).mp hneg).2
      have h : step (fun n => -f n) = fun n => -step f n := by
        funext n; simp only [step]; ring
      rw [h] at hneg'
      exact sub_nonpos.mp (forever_neg hf hneg' n).le

theorem sign_switch {d : ℕ} {f : ℕ → ℤ} (hf : Degree d f)
    (hs : oneTurn (d+1) (window f (d+1))=true)
    (b : ℕ) (hb : 0 < f b) (hb' : f (b+1)<0) (n : ℕ) :
    (0 < f n ↔ n ≤ b) ∧ (f n < 0 ↔ b < n) := by
  have tail (i j : ℕ) (hi : f i ≤ 0) (hij : i ≤ j) : f j ≤ f i := by
    induction j,hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hf.step_at_nonpos hs k (ih.trans hi)).trans ih
  rcases le_or_gt n b with h|h
  · have hh : 0 < f n := by
      by_contra! hn
      exact hb.not_ge ((tail n b hn h).trans hn)
    omega
  · have hh := (tail (b+1) n hb'.le h).trans_lt hb'
    omega

end Degree
end Patterns.Conv.Differences
