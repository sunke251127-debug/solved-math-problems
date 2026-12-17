import Patterns.ConvDifferences

/-! Nonnegative Newton coefficients in a rectangular window.
Both variables range over all natural numbers. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

def sample {α : Type} (f : ℕ → α) (n : ℕ) := (List.range n).map f

theorem sample_next {α : Type} (f : ℕ → α) (n : ℕ) :
    sample f (n+1)=f 0 :: sample (fun i => f (i+1)) n := by
  simp [sample,List.range_succ_eq_map,Function.comp_def]

theorem zip_sample {α β γ : Type} (g : α → β → γ) (a : ℕ → α) (b : ℕ → β) (n : ℕ) :
    List.zipWith g (sample a n) (sample b n)=sample (fun i => g (a i) (b i)) n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [sample_next,sample_next,sample_next,List.zipWith_cons_cons,ih]

def forward {α : Type} (g : α → α → α) (l : List α) := List.zipWith g l.tail l

theorem forward_sample {α : Type} (g : α → α → α) (a : ℕ → α) (n : ℕ) :
    forward g (sample a (n+1)) = sample (fun i => g (a (i+1)) (a i)) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold forward at *
    rw [sample_next a (n+1), List.tail_cons, sample_next (fun i => a (i+1)),sample_next,
      List.zipWith_cons_cons]
    specialize ih (fun i => a (i+1))
    rw [sample_next _ n, List.tail_cons] at ih
    rw [ih]

def test {α : Type} (g : α → α → α) (ok : α → Bool) : ℕ → List α → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, x::xs => ok x && test g ok n (forward g (x::xs))

theorem test_next {α : Type} (g : α → α → α) (ok : α → Bool) (n : ℕ) (a : ℕ → α) :
    test g ok (n+1) (sample a (n+1)) = true ↔
    ok (a 0) = true ∧ test g ok n (sample (fun i => g (a (i+1)) (a i)) n) = true := by
  rw [← forward_sample,sample_next,test,Bool.and_eq_true]

def line (e : ℕ) := test (fun x y : ℤ => x-y) (fun x => decide (0 ≤ x)) (e+1)

theorem line_nonneg {e : ℕ} {f : ℕ → ℤ} (hf : Degree e f)
    (h : line e (sample f (e+1)) = true) (i : ℕ) : 0 ≤ f i := by
  unfold line at h
  induction e generalizing f i with
  | zero =>
    rw [Degree] at hf
    induction i with
    | zero => exact of_decide_eq_true ((test_next _ _ _ _).mp h).1
    | succ i ih => rwa [hf]
  | succ e ih =>
    rw [Degree] at hf
    obtain ⟨h₀,h'⟩ := (test_next _ _ _ _).mp h
    induction i with
    | zero => exact of_decide_eq_true h₀
    | succ i hi =>
      have ht := ih hf h' i
      unfold step at ht
      omega

def signs (d e : ℕ) (f : ℕ → ℕ → ℤ) :=
  test (List.zipWith (fun x y : ℤ => x-y)) (line e) (d+1)
    (sample (fun i => sample (f i) (e+1)) (d+1))

def Degree₂ (d e : ℕ) (f : ℕ → ℕ → ℤ) :=
  (∀ j, Degree d (fun i => f i j)) ∧ ∀ i, Degree e (f i)

theorem signs_nonneg {d e : ℕ} {f : ℕ → ℕ → ℤ} (hf : Degree₂ d e f)
    (h : signs d e f = true) (i j : ℕ) : 0 ≤ f i j := by
  induction d generalizing f i with
  | zero =>
    have hc := hf.1 j
    rw [Degree] at hc
    induction i with
    | zero => exact line_nonneg (hf.2 0) ((test_next _ _ _ _).mp h).1 j
    | succ i ih => rwa [hc]
  | succ d ih =>
    unfold signs at h
    obtain ⟨h₀,h'⟩ := (test_next _ _ _ _).mp h
    simp only [zip_sample] at h'
    have hg : Degree₂ d e (fun x y => f (x+1) y-f x y) := by
      refine ⟨fun k => ?_,fun k => ?_⟩
      · have := hf.1 k
        rw [Degree] at this
        exact this
      · simpa only [neg_one_mul,sub_eq_add_neg] using
          (hf.2 (k+1)).add ((hf.2 k).scale (-1))
    induction i with
    | zero => exact line_nonneg (hf.2 0) h₀ j
    | succ i hi => exact hi.trans (sub_nonneg.mp (ih hg h' i))

end Patterns.Grid
