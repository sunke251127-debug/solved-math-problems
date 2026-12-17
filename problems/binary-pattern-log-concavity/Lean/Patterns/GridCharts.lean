import Patterns.GridSigns

/-! Partition p ≥ 3 and t ≥ 1. Every truncated binomial needed at
t, t+1 and t+2 is either identically zero or has an affine upper index
on each region. Two boundary points per strip use just one variable. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

def width (h q s x y : ℕ) :=
  if h=q then 3+y else if s=0 then 3+x+y else 3+x

def time (h q s x y : ℕ) :=
  let p := width h q s x y
  if s=0 then q*p+1+x else q*p+x+s+1

def count (h q : ℕ) := if h=q then 1 else 3

theorem cover (h p t : ℕ) (hp : 3 ≤ p) (ht : 1 ≤ t) :
    ∃ q ≤ h, ∃ s < count h q, ∃ x y,
      width h q s x y=p ∧ time h q s x y=t := by
  by_cases hh : h*p < t
  · refine ⟨h,le_rfl,0,by simp [count],t-h*p-1,p-3,?_⟩
    have he : 3+(p-3)=p := by omega
    simp only [width,time,if_true,he,true_and]
    omega
  let q := (t-1)/p
  have hq : q < h := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega)
  have hu := Nat.div_mul_le_self (t-1) p
  have hl : t-1 < (q+1)*p := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp
    (Nat.lt_succ_self q)
  change q*p ≤ t-1 at hu
  rw [Nat.add_mul,one_mul] at hl
  have hc : count h q=3 := if_neg hq.ne'
  by_cases hx : t ≤ q*p+p-2
  · refine ⟨q,hq.le,0,by omega,t-1-q*p,p-3-(t-1-q*p),?_⟩
    have hw : width h q 0 (t-1-q*p) (p-3-(t-1-q*p))=p := by
      simp only [width,if_neg hq.ne',if_true]; omega
    rw [time,hw,if_pos rfl]
    omega
  refine ⟨q,hq.le,t-(q*p+p-2),by omega,p-3,0,?_⟩
  have hs : t-(q*p+p-2) ≠ 0 := by omega
  have hw : width h q (t-(q*p+p-2)) (p-3) 0=p := by
    simp only [width,if_neg hq.ne',if_neg hs]; omega
  rw [time,hw,if_neg hs]
  omega

def Affine (f : ℕ → ℕ) := ∃ a b, ∀ n, f n=a*n+b

def Line (h : ℕ) (p t : ℕ → ℕ) :=
  Affine t ∧ ∀ i ≤ h, ∀ d ≤ 2,
    (∀ n, t n+d ≤ i*p n) ∨
    ∃ a b, ∀ n, t n+d=i*p n+1+(a*n+b)

private theorem make_line {h q : ℕ} (p v : ℕ → ℕ)
    (hp : Affine p) (hv : Affine v) (hu : ∀ n, 3 ≤ p n)
    (hk : (∀ n, v n+3 ≤ p n) ∨ q=h ∨ ∃ s ≤ 2, ∀ n, v n+3=p n+s) :
    Line h p (fun n => q*p n+1+v n) := by
  obtain ⟨a,b,hb⟩ := hp
  obtain ⟨u,w,hw⟩ := hv
  simp only [Line,Affine]
  constructor
  · exact ⟨q*a+u,q*b+1+w,fun n => by rw [hb,hw]; ring⟩
  intro i hi d hd
  by_cases h : i ≤ q
  · right
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    refine ⟨r*a+u,r*b+w+d,fun n => ?_⟩
    rw [hr,hb,hw]; ring
  have ht (n : ℕ) : q*p n+p n ≤ i*p n := by
    simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right (p n) (show q+1 ≤ i by omega)
  rcases hk with hk|hk|⟨s,hs,hk⟩
  · exact Or.inl fun n => by have := ht n; have := hk n; omega
  · omega
  by_cases hc : i=q+1 ∧ 3 ≤ s+d
  · right
    refine ⟨0,s+d-3,fun n => ?_⟩
    rw [hc.1,Nat.add_mul,one_mul,zero_mul,zero_add]
    have := hk n
    omega
  left
  intro n
  have := hk n
  have := hu n
  have := ht n
  by_cases he : i=q+1
  · omega
  have hh := Nat.mul_le_mul_right (p n) (show q+2 ≤ i by omega)
  rw [Nat.add_mul,two_mul] at hh
  omega

theorem chart_line {h q s : ℕ} (hs : s < count h q)
    {x y : ℕ → ℕ} (hx : Affine x) (hy : Affine y) :
    Line h (fun n => width h q s (x n) (y n)) (fun n => time h q s (x n) (y n)) := by
  let p (n : ℕ) := width h q s (x n) (y n)
  have hu (n : ℕ) : 3 ≤ p n := by unfold p width; split_ifs <;> omega
  have hp : Affine p := by
    obtain ⟨a,b,hb⟩ := hx
    obtain ⟨c,d,hd⟩ := hy
    by_cases hq : h=q
    · exact ⟨c,3+d,fun n => by simp only [p,width,if_pos hq,hd]; omega⟩
    by_cases hz : s=0
    · exact ⟨a+c,3+b+d,fun n => by simp only [p,width,if_neg hq,if_pos hz,hb,hd]; ring⟩
    exact ⟨a,3+b,fun n => by simp only [p,width,if_neg hq,if_neg hz,hb]; omega⟩
  by_cases hz : s=0
  · simp only [time,if_pos hz]
    apply make_line p x hp hx hu
    by_cases hq : h=q
    · exact Or.inr (Or.inl hq.symm)
    exact Or.inl fun n => by simp only [p,width,if_neg hq,if_pos hz]; omega
  have hq : h ≠ q := by intro hq; rw [count,if_pos hq] at hs; omega
  rw [count,if_neg hq] at hs
  have he (n : ℕ) : time h q s (x n) (y n)=q*p n+1+(x n+s) := by
    simp only [time,p,if_neg hz]
    omega
  simp only [he]
  refine make_line p (fun n => x n+s) hp ?_ hu (Or.inr (Or.inr ⟨s,by omega,?_⟩))
  · obtain ⟨a,b,hb⟩ := hx
    exact ⟨a,b+s,fun n => by simp only [hb]; omega⟩
  · intro n
    simp only [p,width,if_neg hq,if_neg hz]
    omega

end Patterns.Grid
