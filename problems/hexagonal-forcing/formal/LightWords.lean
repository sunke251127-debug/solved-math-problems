import WordMass

/-! Every nonempty support with total mass at most three has at most
three positive letters. Between them we record lengths of zero runs. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {W L : List ℕ} {x y a b r d e : ℕ}

def run (n : ℕ) := List.replicate n (0:ℕ)
def solo (x d y : ℕ) := run x ++ d::run y
def duo (x d a e y : ℕ) := run x ++ d::solo a e y
def trio (x a b y : ℕ) := run x ++ 1::duo a 1 b 1 y

theorem run_rev (n : ℕ) : (run n).reverse=run n := by simp [run]
theorem run_len (n : ℕ) : (run n).length=n := by simp [run]
theorem run_sum (n : ℕ) : (run n).sum=0 := by simp [run]

theorem solo_rev : (solo x d y).reverse=solo y d x := by simp [solo,run_rev]
theorem duo_rev : (duo x d a e y).reverse=duo y e a d x := by
  simp [duo,solo,run_rev,List.append_assoc]
theorem trio_rev : (trio x a b y).reverse=trio y b a x := by
  simp [trio,duo,solo,run_rev,List.append_assoc]

theorem first (h : 0<W.sum) : ∃ x d L, 0<d ∧ W=run x ++ d::L := by
  induction W with
  | nil => simp at h
  | cons d W ih =>
    by_cases z : d=0
    · subst d
      obtain ⟨x,b,L,p,rfl⟩ := ih (by simpa using h)
      exact ⟨x+1,b,L,p,by simp only [run,List.replicate_succ,List.cons_append]⟩
    exact ⟨0,d,W,Nat.pos_of_ne_zero z,rfl⟩

theorem no_letters (h : W.sum=0) : W=run W.length := by
  induction W with
  | nil => rfl
  | cons d W ih =>
    rw [List.sum_cons] at h
    rw [List.length_cons,run,List.replicate_succ,show d=0 by omega]
    exact congrArg (0::·) (ih (by omega))

theorem solo_one (h : W.sum=1) : ∃ x y, W=solo x 1 y := by
  obtain ⟨x,d,L,p,rfl⟩ := first (W:=W) (by omega)
  rw [List.sum_append,run_sum,List.sum_cons] at h
  exact ⟨x,L.length,by rw [solo,show d=1 by omega,← no_letters (W:=L) (by omega)]⟩

theorem two_cases (h : W.sum=2) :
    (∃ x y, W=solo x 2 y) ∨ ∃ x a y, W=duo x 1 a 1 y := by
  obtain ⟨x,d,L,p,rfl⟩ := first (W:=W) (by omega)
  rw [List.sum_append,run_sum,List.sum_cons] at h
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · obtain ⟨a,y,rfl⟩ := solo_one (W:=L) (by omega)
    exact .inr ⟨x,a,y,rfl⟩
  exact .inl ⟨x,L.length,by rw [solo,← no_letters (W:=L) (by omega)]⟩

theorem three_cases (h : W.sum=3) :
    (∃ x y, W=solo x 3 y) ∨ (∃ x a y, W=duo x 2 a 1 y ∨ W=(duo x 2 a 1 y).reverse) ∨
    ∃ x a b y, W=trio x a b y := by
  obtain ⟨x,d,L,p,rfl⟩ := first (W:=W) (by omega)
  rw [List.sum_append,run_sum,List.sum_cons] at h
  rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
  · rcases two_cases (W:=L) (by omega) with ⟨a,y,rfl⟩|⟨a,b,y,rfl⟩
    · exact .inr (.inl ⟨y,a,x,.inr duo_rev.symm⟩)
    exact .inr (.inr ⟨x,a,b,y,rfl⟩)
  · obtain ⟨a,y,rfl⟩ := solo_one (W:=L) (by omega)
    exact .inr (.inl ⟨x,a,y,.inl rfl⟩)
  exact .inl ⟨x,L.length,by rw [solo,← no_letters (W:=L) (by omega)]⟩

end
end Hex.Honey.Low
