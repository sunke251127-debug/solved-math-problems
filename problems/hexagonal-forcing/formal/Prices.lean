import Geometry

/-! Exact solution set of the three numerical filters, before any geometric tests.
a,b,c,d count the positive-defect types 2,4,5,7 and u,v,w count 8,10,12. -/
namespace Hex
def Priced (n r f s a b c d u v w : ℕ) : Prop :=
  f+s+a+b+c+d+u+v+w=2*n+1+2*a+2*b+c+d ∧
  3*f+5*s+a+3*b+4*c+6*d+7*u+9*v+11*w+1=2*(4*n+3+r) ∧
  2*a+3*b+2*c+3*d+u+2*v+3*w ≤ r

def Options (n r f s a b c d u v w : ℕ) : Prop :=
  match r with
  | 0 =>
    (f=n ∧ s=n+1 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0)
  | 1 =>
    (f+1=n ∧ s=n+2 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=0 ∧ w=0)
  | 2 =>
    (f+2=n ∧ s=n+3 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=1 ∧ w=0) ∨
    (f+1=n ∧ s=n+1 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s+1=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=2 ∧ v=0 ∧ w=0) ∨
    (f=n+1 ∧ s=n+1 ∧ a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n+1 ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0)
  | 3 =>
    (f+3=n ∧ s=n+4 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=1) ∨
    (f+1=n ∧ s=n+1 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=1 ∧ w=0) ∨
    (f+2=n ∧ s=n+2 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s+1=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=1 ∧ w=0) ∨
    (f+1=n ∧ s=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=2 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s+2=n ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=3 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n+2 ∧ a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n+1 ∧ s=n ∧ a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=0 ∧ w=0) ∨
    (f=n+1 ∧ s=n+1 ∧ a=0 ∧ b=1 ∧ c=0 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f+1=n ∧ s=n+2 ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=0 ∧ u=0 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=0 ∧ u=1 ∧ v=0 ∧ w=0) ∨
    (f=n ∧ s=n+1 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ u=0 ∧ v=0 ∧ w=0)
  | _ => False

set_option maxHeartbeats 2000000 in
theorem priced_0 (n f s a b c d u v w : ℕ) :
    Priced n 0 f s a b c d u v w ↔ Options n 0 f s a b c d u v w := by
  unfold Priced
  rw [Options]
  constructor
  · rintro ⟨hx,hy,hz⟩
    omega
  · intro h
    omega

set_option maxHeartbeats 2000000 in
theorem priced_1 (n f s a b c d u v w : ℕ) :
    Priced n 1 f s a b c d u v w ↔ Options n 1 f s a b c d u v w := by
  unfold Priced
  rw [Options]
  constructor
  · rintro ⟨hx,hy,hz⟩
    have : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ v=0 ∧ w=0 := by omega
    have hh : u=0 ∨ u=1 := by omega
    rcases hh with rfl|rfl
    · left; omega
    · right; omega
  · intro h
    omega

set_option maxHeartbeats 2000000 in
theorem priced_2 (n f s a b c d u v w : ℕ) :
    Priced n 2 f s a b c d u v w ↔ Options n 2 f s a b c d u v w := by
  unfold Priced
  rw [Options]
  constructor
  · rintro ⟨hx,hy,hz⟩
    have hh : a=0 ∨ a=1 := by omega
    rcases hh with rfl|rfl
    · have hh : c=0 ∨ c=1 := by omega
      rcases hh with rfl|rfl
      · have hh : v=0 ∨ v=1 := by omega
        rcases hh with rfl|rfl
        · have hh : u=0 ∨ u=1 ∨ u=2 := by omega
          rcases hh with rfl|rfl|rfl
          · left; omega
          · right; right; left; omega
          · right; right; right; left; omega
        · right; left; omega
      · right; right; right; right; right; omega
    · right; right; right; right; left; omega
  · intro h
    omega

set_option maxHeartbeats 2000000 in
theorem priced_3 (n f s a b c d u v w : ℕ) :
    Priced n 3 f s a b c d u v w ↔ Options n 3 f s a b c d u v w := by
  unfold Priced
  rw [Options]
  constructor
  · rintro ⟨hx,hy,hz⟩
    have hh : b=0 ∨ b=1 := by omega
    rcases hh with rfl|rfl
    · have hh : d=0 ∨ d=1 := by omega
      rcases hh with rfl|rfl
      · have hh : w=0 ∨ w=1 := by omega
        rcases hh with rfl|rfl
        · have hh : a=0 ∨ a=1 := by omega
          rcases hh with rfl|rfl
          · have hh : c=0 ∨ c=1 := by omega
            rcases hh with rfl|rfl
            · have hh : v=0 ∨ v=1 := by omega
              rcases hh with rfl|rfl
              · have hh : u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by omega
                rcases hh with rfl|rfl|rfl|rfl
                · left; omega
                · right; right; right; left; omega
                · right; right; right; right; right; left; omega
                · right; right; right; right; right; right; left; omega
              · have hh : u=0 ∨ u=1 := by omega
                rcases hh with rfl|rfl
                · right; right; left; omega
                · right; right; right; right; left; omega
            · have hh : u=0 ∨ u=1 := by omega
              rcases hh with rfl|rfl
              · right; right; right; right; right; right; right; right; right; right; left; omega
              · right; right; right; right; right; right; right; right; right; right; right; left; omega
          · have hh : u=0 ∨ u=1 := by omega
            rcases hh with rfl|rfl
            · right; right; right; right; right; right; right; left; omega
            · right; right; right; right; right; right; right; right; left; omega
        · right; left; omega
      · right; right; right; right; right; right; right; right; right; right; right; right; omega
    · right; right; right; right; right; right; right; right; right; left; omega
  · intro h
    omega

theorem prices_exact {n r f s a b c d u v w : ℕ} (hr : r < 4) :
    Priced n r f s a b c d u v w ↔ Options n r f s a b c d u v w := by
  have t : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · exact priced_0 ..
  · exact priced_1 ..
  · exact priced_2 ..
  · exact priced_3 ..
end Hex
