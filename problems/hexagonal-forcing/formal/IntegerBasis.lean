import LawCounts

/-! Integral endpoint decomposition for the tree messages.
The transfer D=BM is 16I+32E, where E²=12E+6I.
All coefficients are in the natural numbers. -/
namespace Hex.Honey.Branch

structure Vec where
  off : ℕ
  on : ℕ

def Vec.get (v : Vec) (b : Bool) := if b then v.on else v.off
def Vec.sum (v : Vec) := v.off+v.on

def e : Vec := ⟨1,1⟩
def E (v : Vec) : Vec := ⟨12*v.off+2*v.on,3*v.off⟩
def M (v : Vec) : Vec := ⟨48*v.off+8*v.on,8*v.off⟩
def H (v : Vec) : Vec := ⟨8*v.off+2*v.on,2*v.off⟩
def step (v : Vec) := H (M v)
def mix (a b : ℕ) (x y : Vec) : Vec := ⟨a*x.off+b*y.off,a*x.on+b*y.on⟩

theorem ext {x y : Vec} (h : x.off=y.off) (g : x.on=y.on) : x=y := by
  cases x
  cases y
  simp_all

theorem step_eq (v : Vec) : step v=⟨400*v.off+64*v.on,96*v.off+16*v.on⟩ := by
  apply ext <;> simp only [step,H,M] <;> ring

theorem step_decomp (v : Vec) : step v=mix 16 32 v (E v) := by
  apply ext <;> simp only [step_eq,E,mix] <;> ring

theorem E_square (v : Vec) : E (E v)=mix 6 12 v (E v) := by
  apply ext <;> simp only [E,mix] <;> ring

theorem commute (v : Vec) : step (E v)=E (step v) := by
  apply ext <;> simp only [step_eq,E] <;> ring

def X : ℕ → Vec
  | 0 => e
  | n+1 => step (X n)

def Z : ℕ → ℕ → Vec
  | 0,n => X n
  | k+1,n => E (Z k n)

def Y (k n : ℕ) := M (Z k n)

def coeff : ℕ → Vec
  | 0 => ⟨1,0⟩
  | n+1 => ⟨16*(coeff n).off+192*(coeff n).on,32*(coeff n).off+400*(coeff n).on⟩

theorem coeff_pos (n : ℕ) : 0<(coeff n).off ∧ (0<n → 0<(coeff n).on) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [coeff]
    omega

theorem Z_step (k n : ℕ) : Z k (n+1)=step (Z k n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Z,ih,show Z (k+1) n=E (Z k n) from rfl,commute]

theorem expand (k n d : ℕ) : Z k (n+d)=
    mix (coeff d).off (coeff d).on (Z k n) (Z (k+1) n) := by
  induction d with
  | zero => apply ext <;> simp [coeff,mix]
  | succ d ih =>
    rw [← Nat.add_assoc,Z_step,ih,show Z (k+1) n=E (Z k n) from rfl]
    apply ext <;> simp only [step_eq,mix,coeff,E] <;> ring

theorem Y_expand (k n d : ℕ) : Y k (n+d)=
    mix (coeff d).off (coeff d).on (Y k n) (Y (k+1) n) := by
  rw [Y,expand,Y,Y]
  apply ext <;> simp only [M,mix] <;> ring

theorem X_expand (d : ℕ) (b : Bool) :
    (X d).get b=(coeff d).off+(coeff d).on*(E e).get b := by
  have h : X d=mix (coeff d).off (coeff d).on e (E e) := by
    simpa only [zero_add] using expand 0 0 d
  rw [h]
  cases b <;> simp [Vec.get,mix,e]

theorem X_pos (n : ℕ) (b : Bool) : 0 < (X n).get b := by
  rw [X_expand]
  exact Nat.add_pos_left (coeff_pos n).1 _

theorem total (n : ℕ) : (Y 0 n).sum=Charge.total n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    have t : (Y 0 (n+2)).sum+256*(Y 0 n).sum=416*(Y 0 (n+1)).sum := by
      simp only [Y,Z,X,step_eq,M,Vec.sum]
      ring
    have := Charge.next_total n
    omega

end Hex.Honey.Branch
