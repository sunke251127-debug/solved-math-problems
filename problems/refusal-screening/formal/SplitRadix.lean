import Mathlib.Data.Nat.Basic

/-! A check for the guard bits in every base-2^40 digit. -/
namespace Screening.Split.Packet

def base : ℕ := 1099511627776
def half : ℕ := 549755813888

def mask (n : ℕ) : ℕ :=
  (((1 <<< (40*n))-1)/(base-1)) <<< 39

/-- The cutoff is a hint. Both the guard bits and the cutoff are tested. -/
def width (d : ℕ) : ℕ :=
  if d >>> 8240 == 0 then
    if d >>> 2480 == 0 then
      if d >>> 280 == 0 then 7 else 62
    else 206
  else if d >>> 39200 == 0 then 980
  else if d >>> 140000 == 0 then 3500 else 11800

def clear (d : ℕ) : Bool :=
  d < (1 <<< (40*width d)) && (d &&& mask (width d)) == 0

def Clean (d : ℕ) : Prop :=
  ∀ i : ℕ, d.testBit (39+40*i) = false

theorem mask_eq (n : ℕ) :
    mask (n+1) = 2^40 * mask n + 2^39 := by
  have eq : (base^(n+1)-1)/(base-1) =
      base*((base^n-1)/(base-1)) + 1 := by
    have p : 0 < base^n := Nat.pow_pos (by decide : 0 < base)
    rw [Nat.pow_succ]
    have d : base-1 ∣ base^n-1 := by
      clear p
      induction n with
      | zero => exact ⟨0,by simp⟩
      | succ n ih =>
        obtain ⟨u,v⟩ := ih
        refine ⟨u*base+1,?_⟩
        have p : 0 < base^n := Nat.pow_pos (by decide : 0 < base)
        rw [Nat.pow_succ]
        unfold base at *
        omega
    have r := Nat.mul_div_cancel' d
    unfold base at *
    omega
  unfold mask
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  change ((base^(n+1)-1)/(base-1))*2^39 = base*(((base^n-1)/(base-1))*2^39)+2^39
  rw [eq,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]

theorem mask_hit {i n : ℕ} (h : i < n) : (mask n).testBit (39+40*i) = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_eq,Nat.testBit_two_pow_mul_add _ (by decide : 2^39 < (2:ℕ)^40)]
      rw [if_pos (by decide)]
      rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_eq,Nat.testBit_two_pow_mul_add _ (by decide : 2^39 < (2:ℕ)^40),
        if_neg (by omega),show 39+40*(i+1)-40 = 39+40*i by omega]
      exact ih (by omega)

theorem clear_clean {d : ℕ} (h : clear d = true) : Clean d := by
  intro i
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,Nat.one_shiftLeft] at h
  by_cases b : i < width d
  · have x := congrArg (fun a : ℕ => a.testBit (39+40*i)) (eq_of_beq h.2)
    simpa only [Nat.testBit_and,mask_hit b,Bool.and_true,Nat.zero_testBit] using x
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))

theorem Clean.step {d : ℕ} (h : Clean d) : Clean (d/base) := by
  intro i
  change (d/2^40).testBit (39+40*i) = false
  rw [Nat.testBit_div_two_pow,show 39+40*i+40=39+40*(i+1) by omega]
  exact h (i+1)

theorem Clean.low {d : ℕ} (h : Clean d) : d%base < half := by
  apply Nat.lt_of_not_ge
  intro b
  have r := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (show 2^39 ≤ d%2^40 from b)
    (show d%2^40 < 2^(39+1) from Nat.mod_lt _ (by decide : 0 < (2:ℕ)^40))
  have a : d.testBit 39 = false := h 0
  simp only [Nat.testBit_mod_two_pow,a,Bool.and_false] at r
  contradiction


def dropLow : List ℕ → List ℕ
  | [] => []
  | 0::l => dropLow l
  | (i+1)::l => i :: dropLow l

def code (l : List ℕ) : ℕ := (l.map fun a => base^a).sum

theorem drop_count (l : List ℕ) (i : ℕ) :
    (dropLow l).count i = l.count (i+1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [dropLow,List.count_cons,ih]

theorem drop_le (l : List ℕ) : (dropLow l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    cases a <;> simp only [dropLow,List.length_cons] <;> omega

theorem code_split (l : List ℕ) :
    code l = base*code (dropLow l)+l.count 0 := by
  induction l with
  | nil => simp [code,dropLow]
  | cons a l ih =>
    cases a with
    | zero =>
      simp only [code,List.map_cons,List.sum_cons,Nat.pow_zero,dropLow,
        List.count_cons_self] at *
      omega
    | succ a =>
      simp only [code,List.map_cons,List.sum_cons,Nat.pow_succ,dropLow,
        List.count_cons_of_ne (Nat.succ_ne_zero _),Nat.mul_add] at *
      unfold base at *
      omega

theorem code_dom {l r : List ℕ} {d : ℕ} (bl : l.length < half)
    (br : r.length < half) (eq : code l = code r + d) (hd : Clean d) :
    ∀ i : ℕ, r.count i ≤ l.count i := by
  intro i
  induction i generalizing l r d
  all_goals
    have h0 := hd.low
    have l0 : l.count 0 ≤ l.length := List.count_le_length
    have r0 : r.count 0 ≤ r.length := List.count_le_length
    rw [code_split l,code_split r] at eq
    have e := Nat.div_add_mod d base
    have key : l.count 0 = r.count 0 + d%base ∧
        code (dropLow l) = code (dropLow r) + d/base := by
      unfold base half at *
      omega
    first
    | exact Nat.le.intro key.1.symm
    | skip
  rename_i i ih
  rw [← drop_count,← drop_count]
  exact ih (Nat.lt_of_le_of_lt (drop_le _) bl) (Nat.lt_of_le_of_lt (drop_le _) br) key.2 hd.step

end Screening.Split.Packet
