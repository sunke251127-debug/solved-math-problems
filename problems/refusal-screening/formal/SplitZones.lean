import SplitLayout

/-! The row parameters and nonnegativity of their residual quadratic. -/
namespace Screening.Split.Packet

def Legal (x d m : ℕ) : Row → Prop
  | .flat => True
  | .first => x=1 ∧ d=1 ∧ m=0
  | .full => 2 ≤ x ∧ d+2 ≤ 2*x
  | .third => x=2 ∧ d=3 ∧ m=1
  | .fourth => x=2 ∧ d=4 ∧ m=1
  | .large | .wide => d+4 ≤ 2*x

variable {b : Band} {l d m x : ℕ} {q : ℚ}

theorem Layout.rule (h : Layout b l d)
    (ml : 4*m ≤ d+2) (mu : d ≤ 4*m+1) (q : ℚ) :
    Legal x d m (actual b x q l) := by
  unfold actual
  split
  · rename_i hl
    have g := h.large (show l<x by exact_mod_cast hl)
    split <;> unfold Legal <;> omega
  rename_i hl
  cases b <;> simp only [Layout] at h <;> simp only [bandLo,bandMid,middle,rat] <;>
    norm_num <;> split_ifs <;> simp only [Legal] <;> norm_cast at * <;> omega

theorem Layout.rule_extra (h : Layout b l d)
    (ml : 4*m ≤ d+2) (mu : d ≤ 4*m+1) {k : Row} (a : Permitted b x q l k) :
    Legal x d m k := by
  rcases a with rfl|⟨g,_,rfl⟩
  · exact h.rule ml mu q
  have hx : l<x := by exact_mod_cast g
  unfold Legal
  have e := h.large hx
  omega

def Ranges (t x d m : ℚ) (k : Row) : Prop :=
  let q := t-1
  let r := den rat k x
  let z := tax rat k x q d t
  0 < r ∧ 0 ≤ z ∧ z ≤ 24*t*r ∧ z*x = z*r ∧
  0 ≤ loss rat x d t (exactEta d m t) z ∧
  24*q ≤ fee rat k z q ∧ 48*q-fee rat k z q ≤ z

theorem large_tax {x d t : ℚ} (ht : 4 ≤ t) (hx : d+4 ≤ 2*x) :
    24*(t-1) ≤ tax rat .large x (t-1) d t := by
  unfold tax rat
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ t by linarith)]

theorem large_loss {x d t m : ℚ} (ht : 4 ≤ t) (xd : d+4 ≤ 2*x)
    (hd : 0 ≤ d) (p : 0 ≤ exactEta d m t) :
    0 ≤ loss rat x d t (exactEta d m t) (tax rat .large x (t-1) d t) := by
  have xt : 0 ≤ x := by linarith
  have c := large_tax ht xd
  have a := mul_nonneg (show 0 ≤ tax rat .large x (t-1) d t by linarith) xt
  have e : 0 ≤ t := by linarith
  unfold loss tax rat at *
  push_cast at *
  linarith only [p,a,xt,e,mul_nonneg xt e,mul_nonneg hd e,show (0:ℚ) ≤ 24 by decide]

theorem Ranges.build {t : ℚ} {k : Row} (ht : 4 ≤ t) (r : Legal x d m k)
    (p : 0 ≤ exactEta d m t)
    (p0 : 0 ≤ loss rat x d t (exactEta d m t) 0) :
    Ranges t x d m k := by
  have dp : 0 ≤ (d:ℚ) := Nat.cast_nonneg d
  have xp : 0 ≤ (x:ℚ) := Nat.cast_nonneg x
  have tp : 0 ≤ t := by linarith
  cases k with
  | flat =>
    simp only [Ranges,tax,fee,den,rat] at *
    norm_num at *
    exact ⟨by linarith,p0,by linarith⟩
  | first | third | fourth =>
    obtain ⟨rfl,rfl,rfl⟩ := r
    norm_num [Ranges,tax,fee,den,rat,loss,exactEta]
    all_goals repeat' first | apply And.intro | linarith
  | full =>
    obtain ⟨a,c⟩ := r
    have u : 2 ≤ (x:ℚ) := by exact_mod_cast a
    have v : (d:ℚ)+2 ≤ 2*x := by exact_mod_cast c
    have i := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (x:ℚ)-1 by linarith)
    have j := mul_nonneg (mul_nonneg tp xp) (sub_nonneg.mpr v)
    simp only [Ranges,tax,fee,den,rat,loss]
    push_cast
    refine ⟨by linarith,by linarith,by linarith,by trivial,?_,le_rfl,by linarith⟩
    linarith only [i,j,u,p]
  | large | wide =>
    have a : (d:ℚ)+4 ≤ 2*x := by exact_mod_cast (show d+4 ≤ 2*x from r)
    have i := large_tax ht a
    have j := large_loss ht a dp p
    have u := mul_nonneg (show 0 ≤ (x:ℚ)+1 by linarith)
      (sub_nonneg.mpr i)
    have v := mul_nonneg dp tp
    simp only [Ranges,tax,fee,den,rat,loss] at i j u ⊢
    push_cast at i j u ⊢
    all_goals exact ⟨by linarith,by linarith,by linarith,by trivial,by linarith,le_rfl,by linarith⟩

end Screening.Split.Packet
