import PulseBoth

/-! Encoding finite charge words as sparse integer profiles. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {L W : List ℕ}

def amount : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | _ => 7

def feeAt (W : List ℕ) (i : ℕ) := W[i]?.getD 0
def code (W : List ℕ) (i : ℕ) := amount (feeAt W i)

theorem amount_data (d : ℕ) : letter (amount d) ∧ 0≤amount d ∧ amount d≤4*(d:ℤ) := by
  match d with
  | 0 | 1 | 2 => unfold letter; decide
  | m+3 =>
    rw [show amount (m+3)=7 from rfl]
    unfold letter
    omega

theorem amount_inj (a : i≤3) (b : j≤3) (e : amount i=amount j) : i=j := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;>
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;>
    first | rfl | contradiction

@[simp] theorem fee_head (d : ℕ) (L : List ℕ) : feeAt (d::L) 0=d := rfl

@[simp] theorem fee_tail (d : ℕ) (L : List ℕ) (i : ℕ) :
    feeAt (d::L) (i+1)=feeAt L i := rfl

@[simp] theorem code_head (d : ℕ) (L : List ℕ) : code (d::L) 0=amount d := rfl

@[simp] theorem code_tail (d : ℕ) (L : List ℕ) (i : ℕ) :
    code (d::L) (i+1)=code L i := rfl

theorem fee_total (W : List ℕ) : ∑ i ∈ range W.length, feeAt W i=W.sum := by
  induction W with
  | nil => simp
  | cons d W ih => rw [List.length_cons,sum_range_succ'];simp [ih,add_comm]

theorem fee_bound (W : List ℕ) (i : ℕ) : feeAt W i≤W.sum := by
  by_cases x : i<W.length
  · rw [← fee_total]
    exact single_le_sum (f:=feeAt W) (fun _ _ => Nat.zero_le _) (mem_range.mpr x)
  simp [feeAt,List.getElem?_eq_none (by omega : W.length≤i)]

theorem code_sparse (x : W.length=n+1) (b : W.sum≤3) : Sparse n (code W) where
  letters i _ := (amount_data (feeAt W i)).1
  pos i _ := (amount_data (feeAt W i)).2.1
  total := by
    rw [stock,sites,← x]
    have e := sum_le_sum (s:=range W.length) (fun i _ => (amount_data (feeAt W i)).2.2)
    rw [← mul_sum,← Nat.cast_sum,fee_total] at e
    exact e.trans (by omega)

theorem code_rev (x : W.length=n+1) (p : i≤n) :
    code W.reverse i=code W (n-i) := by
  unfold code feeAt
  rw [List.getElem?_reverse (by omega),x,Nat.add_sub_cancel]

theorem code_ext (x : W.length=n+1) (y : L.length=n+1) (u : W.sum≤3) (v : L.sum≤3)
    (h : ∀ i, i≤n → code W i=code L i) : W=L := by
  apply List.ext_getElem?
  intro i
  by_cases p : i≤n
  · have a := amount_inj ((fee_bound W i).trans u) ((fee_bound L i).trans v) (h _ p)
    unfold feeAt at a
    simp only [List.getElem?_eq_getElem (show i<W.length by omega),
      List.getElem?_eq_getElem (show i<L.length by omega),Option.getD_some] at a ⊢
    rw [a]
  rw [List.getElem?_eq_none (by omega : W.length≤i),List.getElem?_eq_none (by omega : L.length≤i)]

theorem code_recover (x : W.length=n+1) (y : L.length=n+1) (u : W.sum≤3) (v : L.sum≤3)
    (p : lowScore n (code W)=lowScore n (code L)) (q : highScore n (code W)=highScore n (code L)) :
    W=L ∨ W=L.reverse := by
  rcases reconstruct (code_sparse x u) (code_sparse y v) p q with e|e
  · exact Or.inl (code_ext x y u v e)
  exact Or.inr (code_ext x (by simpa using y) u (by simpa using v)
    fun i t => (e i t).trans (code_rev y t).symm)

end Hex.Honey.Radial