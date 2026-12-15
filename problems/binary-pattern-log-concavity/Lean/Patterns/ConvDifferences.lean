import Patterns.Basic

/-! A finite-difference test for a one-way sign change. The initial
differences through order d-1 are positive. The top difference can
have either sign. Only d evaluations in the initial window are needed. -/

namespace Patterns.Conv.Differences

def step (f : ℕ → ℤ) (n : ℕ) := f (n+1) - f n

def Degree : ℕ → (ℕ → ℤ) → Prop
  | 0, f => ∀ n, f (n+1) = f n
  | d+1, f => Degree d (step f)

namespace Degree
variable {d e : ℕ} {f g : ℕ → ℤ}

theorem const (c : ℤ) (d : ℕ) : Degree d (fun _ => c) := by
  induction d generalizing c with
  | zero => simp [Degree]
  | succ d ih =>
    rw [Degree]
    have h : step (fun _ => c) = fun _ => 0 := by funext n; simp [step]
    rw [h]
    exact ih 0

theorem add (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun n => f n + g n) := by
  induction d generalizing f g with
  | zero =>
    rw [Degree] at *
    exact fun n => by rw [hf, hg]
  | succ d ih =>
    rw [Degree] at *
    have h : step (fun n => f n + g n) = fun n => step f n + step g n := by
      funext n
      simp only [step]
      ring
    rw [h]
    exact ih hf hg

theorem scale (hf : Degree d f) (c : ℤ) : Degree d (fun n => c * f n) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at *
    exact fun n => by rw [hf]
  | succ d ih =>
    rw [Degree] at *
    simpa [step, mul_sub] using ih hf

theorem shift (hf : Degree d f) (i : ℕ) : Degree d (fun n => f (n+i)) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at *
    exact fun n => by rw [show n+1+i=n+i+1 by omega, hf]
  | succ d ih =>
    rw [Degree] at *
    have h : step (fun n => f (n+i)) = fun n => step f (n+i) := by
      funext n
      simp [step, show n+1+i=n+i+1 by omega]
    rw [h]
    exact ih hf

theorem raise (hf : Degree d f) : Degree (d+1) f := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at hf
    rw [Degree]
    have h : step f = fun _ => 0 := by funext i; simp [step, hf]
    rw [h]
    exact const _ _
  | succ d ih =>
    rw [Degree] at hf ⊢
    exact ih hf

theorem mul (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun n => f n * g n) := by
  induction d generalizing e f g with
  | zero =>
    rw [Degree] at hf
    have heq (n) : f n = f 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [hf, ih]
    simpa only [zero_add, heq] using hg.scale (f 0)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      rw [Degree] at hg
      have heq (n) : g n = g 0 := by
        induction n with
        | zero => rfl
        | succ n i => rw [hg, i]
      simpa only [Nat.add_zero, heq, mul_comm (g 0)] using hf.scale (g 0)
    | succ e ie =>
      rw [Nat.add_succ, Degree]
      have eq : step (fun n => f n * g n) =
          fun n => step f n * g (n+1) + f n * step g n := by
        funext i
        simp only [step]
        ring
      rw [eq]
      have a := ih (show Degree d (step f) by rwa [Degree] at hf) (hg.shift 1)
      rw [show d+(e+1)=d+1+e by omega] at a
      apply a.add
      apply ie
      rwa [Degree] at hg

theorem sum (t : ℕ) (a : ℕ → ℕ → ℤ)
    (h : ∀ i < t, Degree d (a i)) :
    Degree d (fun n => ∑ i ∈ Finset.range t, a i n) := by
  induction t with
  | zero => simpa using const 0 d
  | succ t ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h t (by omega))

theorem choose (d : ℕ) : Degree d (fun n => (n.choose d : ℤ)) := by
  induction d with
  | zero => simp [Degree]
  | succ d ih =>
    rw [Degree]
    have h : step (fun n => (n.choose (d+1) : ℤ)) = fun n => (n.choose d : ℤ) := by
      funext i
      simp [step, Nat.choose_succ_succ]
    rwa [h]

end Degree

/-- Compute the initial signs without expanding a d-fold difference
into 2^d terms. -/
def rising : ℕ → List ℤ → Bool
  | 0, _ => true
  | _+1, [] => false
  | d+1, x::xs => decide (0 < x) && rising d (List.zipWith (· - ·) xs (x::xs))

def window (f : ℕ → ℤ) (d : ℕ) : List ℤ := (List.range d).map f

private theorem next_window (f : ℕ → ℤ) (d : ℕ) :
    List.zipWith (· - ·) (window f (d+1)).tail (window f (d+1)) =
    window (step f) d := by
  have aux (a : ℕ) (g : ℕ → ℤ) :
      List.zipWith (· - ·) (window g (a+1)).tail (window g (a+1)) =
      window (step g) a := by
    induction a generalizing g with
    | zero => rfl
    | succ a ih =>
      have cons (h : ℕ → ℤ) (i : ℕ) :
          window h (i+1) = h 0 :: window (fun n => h (n+1)) i := by
        simp [window, List.range_succ_eq_map, Function.comp_def]
      rw [cons g, List.tail_cons, cons (fun n => g (n+1)), cons (step g)]
      simp only [List.zipWith_cons_cons]
      have h := ih (fun n => g (n+1))
      rw [cons (fun n => g (n+1)), List.tail_cons] at h
      rw [h]
      rfl
  exact aux d f

theorem rising_succ (f : ℕ → ℤ) (d : ℕ) :
    rising (d+1) (window f (d+1)) = true ↔
      0 < f 0 ∧ rising d (window (step f) d) = true := by
  rw [← next_window]
  have hc : window f (d+1) = f 0 :: window (fun n => f (n+1)) d := by
    simp [window, List.range_succ_eq_map, Function.comp_def]
  simp only [hc, rising, List.tail_cons, Bool.and_eq_true, decide_eq_true_eq]

namespace Degree
variable {d : ℕ} {f : ℕ → ℤ}

theorem positive (hf : Degree d f) (hr : rising (d+1) (window f (d+1)) = true) :
    ∀ n, 0 < f n := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at hf
    intro n
    induction n with
    | zero => exact ((rising_succ f 0).mp hr).1
    | succ n ih => rwa [hf]
  | succ d ih =>
    rw [Degree] at hf
    obtain ⟨h₀,hs⟩ := (rising_succ f (d+1)).mp hr
    intro n
    induction n with
    | zero => exact h₀
    | succ n hn =>
      have h := ih hf hs n
      unfold step at h
      omega

theorem falling (hf : Degree d f) (hr : rising d (window f d) = true)
    (n : ℕ) (hn : f n ≤ 0) : f (n+1) ≤ f n := by
  induction d generalizing f n with
  | zero =>
    rw [Degree] at hf
    exact (hf n).le
  | succ d ih =>
    rw [Degree] at hf
    obtain ⟨h₀,hs⟩ := (rising_succ f d).mp hr
    induction n with
    | zero => omega
    | succ n i =>
      have h : step f n ≤ 0 := by
        unfold step
        by_cases h : f n ≤ 0
        · exact sub_nonpos.mpr (i h)
        · omega
      exact sub_nonpos.mp ((ih hf hs n h).trans h)

theorem tail (hf : Degree d f) (hr : rising d (window f d) = true)
    {n m : ℕ} (hn : f n ≤ 0) (hm : n ≤ m) : f m ≤ f n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (hf.falling hr m (ih.trans hn)).trans ih

/-- Two adjacent samples locate the unique switch on the entire half-line. -/
theorem switch (hf : Degree d f) (hr : rising d (window f d) = true)
    (b : ℕ) (hb : 0 < f b) (hb' : f (b+1) < 0) (n : ℕ) :
    (0 < f n ↔ n ≤ b) ∧ (f n < 0 ↔ b < n) := by
  rcases le_or_gt n b with h|h
  · have hp : 0 < f n := by
      by_contra! he
      exact (not_lt_of_ge (hf.tail hr he h)) (he.trans_lt hb)
    omega
  · have hm := (hf.tail hr hb'.le (show b+1 ≤ n from h)).trans_lt hb'
    omega

end Degree
end Patterns.Conv.Differences
