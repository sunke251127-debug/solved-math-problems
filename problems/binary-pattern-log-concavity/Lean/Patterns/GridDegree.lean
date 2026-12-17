import Patterns.GridCharts

/-! An arithmetic progression preserves a finite difference
degree bound. The test for each strip uses a square table and two lines. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

variable {d e : ℕ} {f g : ℕ → ℤ}

theorem enlarge (hf : Degree d f) (h : d ≤ e) : Degree e f := by
  induction e,h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => exact ih.raise

theorem subtract (hf : Degree d f) (hg : Degree d g) : Degree d (fun i => f i-g i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem stride (hf : Degree d (step f)) (a : ℕ) :
    Degree d (fun i => f (i+a)-f i) := by
  induction a with
  | zero => simpa using Degree.const 0 d
  | succ a ih =>
    have h := (hf.shift a).add ih
    simpa [step] using h

theorem progression (hf : Degree d f) (a b : ℕ) :
    Degree d (fun i => f (a*i+b)) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at hf ⊢
    have he (n : ℕ) : f n=f 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rwa [hf]
    simp [he]
  | succ d ih =>
    rw [Degree] at hf ⊢
    have hh : step (fun i => f (a*i+b))=fun i => f (a*i+b+a)-f (a*i+b) := by
      funext n
      simp only [step, Nat.mul_succ]
      rw [show a*n+a+b=a*n+b+a by omega]
    rw [hh]
    exact ih (stride hf a)

theorem Affine.degree {p : ℕ → ℕ} (ha : Affine p) : Degree 1 (fun i => (p i:ℤ)) := by
  obtain ⟨a,b,hh⟩ := ha
  simpa only [hh,Nat.choose_one_right] using progression (Degree.choose 1) a b

def chooseAt (p t i k : ℕ) : ℤ :=
  if i*p < t then ((t-1-i*p).choose k:ℤ) else 0

theorem Line.choose {h : ℕ} {p t : ℕ → ℕ} (hl : Line h p t) {i δ : ℕ}
    (hi : i ≤ h) (hd : δ ≤ 2) (k : ℕ) :
    Degree k (fun n => chooseAt (p n) (t n+δ) i k) := by
  rcases hl.2 i hi δ hd with he|⟨a,b,he⟩
  · simpa only [chooseAt,not_lt.mpr (he _),ite_false] using Degree.const 0 k
  have hp (n : ℕ) : chooseAt (p n) (t n+δ) i k=((a*n+b).choose k:ℤ) := by
    rw [chooseAt,he,if_pos (by omega),show i*p n+1+(a*n+b)-1-i*p n=a*n+b by omega]
  simpa only [hp] using progression (Degree.choose k) a b

def Chartwise (h d : ℕ) (F : ℕ → ℕ → ℤ) :=
  ∀ (p t : ℕ → ℕ), Line h p t → Degree d (fun i => F (p i) (t i))

def check (h d : ℕ) (F : ℕ → ℕ → ℤ) (q s : ℕ) :=
  let f := fun x y => F (width h q s x y) (time h q s x y)
  if s=0 then signs d d f else line d (sample (fun x => f x 0) (d+1))

private theorem affine_id : Affine (fun i => i) := ⟨1,0,by simp⟩

private theorem affine_const (c : ℕ) : Affine (fun _ => c) := ⟨0,c,by simp⟩

theorem Chartwise.nonneg {h : ℕ} {F : ℕ → ℕ → ℤ} (hf : Chartwise h d F)
    (ok : ∀ q ≤ h, ∀ s < count h q, check h d F q s=true)
    {p t : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t) : 0 ≤ F p t := by
  obtain ⟨q,hq,s,hs,x,y,rfl,rfl⟩ := cover h p t hp ht
  have h0 := ok q hq s hs
  let f := fun a b => F (width h q s a b) (time h q s a b)
  have hw : Degree₂ d d f :=
    ⟨fun b => hf _ _ (chart_line hs affine_id (affine_const b)),
     fun a => hf _ _ (chart_line hs (affine_const a) affine_id)⟩
  by_cases hz : s=0
  · simp only [check,if_pos hz] at h0
    exact signs_nonneg hw h0 x y
  simp only [check,if_neg hz] at h0
  have hh : h ≠ q := by intro he; rw [count,if_pos he] at hs; omega
  have ht := line_nonneg (hw.1 0) h0 x
  simpa only [f,width,time,if_neg hh,if_neg hz] using ht

end Patterns.Grid
