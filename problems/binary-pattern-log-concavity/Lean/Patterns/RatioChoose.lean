import Patterns.RatioLower

/-!
# The product as a ratio of binomial coefficients

Both choices of the bottom index are useful. The right-hand
version gives the displayed kernel and the left-hand version
reads the extreme terms of the three rows.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {m p t x : ℕ}

def bin (d p : ℕ) : ℝ := (d+p).choose p

theorem bin_pos (d p : ℕ) : 0 < bin d p := by
  unfold bin
  exact_mod_cast Nat.choose_pos (by omega : p ≤ d+p)

theorem bin_symm (d p : ℕ) : bin d p = bin p d := by
  rw [bin,bin,Nat.add_comm p d]
  exact_mod_cast (show (d+p).choose p = (d+p).choose d from
    Nat.choose_symm_of_eq_add (by omega))

theorem bin_next (d p : ℕ) :
    bin d (p+1) = bin d p * ((d:ℝ)+1+p) / (p+1) := by
  have he := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (d+p) p)
  push_cast at he
  rw [eq_div_iff (by positivity),bin,bin,← Nat.add_assoc]
  linarith only [he]

theorem left (d p t : ℕ) :
    block ((d:ℝ)+1) t p = bin (d+p) t / bin d t := by
  induction p with
  | zero => rw [block,Nat.add_zero,div_self (bin_pos d t).ne']
  | succ p ih =>
    have hd := bin_pos d t
    rw [block_end,ih,← Nat.add_assoc,bin_symm (d+p+1) t,bin_next,
      bin_symm t (d+p),step,Nat.cast_add]
    field_simp <;> ring

theorem right (d p t : ℕ) :
    block ((d:ℝ)+1) t p = bin (d+t) p / bin d p := by
  induction p with
  | zero => simp [block,bin]
  | succ p ih =>
    have hd := bin_pos d p
    rw [block_end,ih,bin_next,bin_next,step,Nat.cast_add]
    field_simp <;> ring

def A (p t x : ℕ) : ℝ :=
  let a : ℝ := (x-1).choose p
  let b : ℝ := (x+t-1).choose p
  (4:ℝ)*t*a*b/((x:ℝ)*(x+1)*(b-a)^2)

theorem identity {a b y v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4*v*a*b/(y*(y+1)*(b-a)^2) = 4*v/(y*(y+1)*spread (b/a)) := by
  have hs : spread (b/a) = (b-a)^2/(a*b) := by
    rw [spread]
    field_simp <;> ring
  rw [hs,← mul_div_assoc,div_div_eq_mul_div]
  ring

theorem formula (d p t : ℕ) :
    A p t (d+p+1) =
      (4:ℝ)*t/(((d:ℝ)+1+p)*((d:ℝ)+1+p+1)*spread (block ((d:ℝ)+1) t p)) := by
  unfold A
  rw [show d+p+1-1 = d+p by omega,show d+p+1+t-1 = d+t+p by omega]
  change (4:ℝ)*t*bin d p*bin (d+t) p/(((d+p+1:ℕ):ℝ)*(((d+p+1:ℕ):ℝ)+1)*(bin (d+t) p-bin d p)^2) = _
  rw [identity (bin_pos d p) (bin_pos (d+t) p),right,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    show (d:ℝ)+p+1 = d+1+p by ring]

theorem bound (hx : p < x) (hm : m ≤ p+2) (hl : 2 ≤ m*p) (ht : m ≤ t) :
    A p t x < 4/((m:ℝ)*p^2) := by
  obtain ⟨d,rfl⟩ : ∃ d, x = d+p+1 := ⟨x-p-1,by omega⟩
  rw [formula]
  exact kernel (by positivity) hm hl (by exact_mod_cast ht)

end Patterns.Weighted.Ratio
