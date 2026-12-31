import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bivariate interpolation. Terms of degree d are ordered by increasing
exponent i of X. Low X Y d i is the span of the terms earlier than (d,i),
viewed as functions on the whole point index type. No rank oracle is used. -/
namespace Screening.Plane
open Finset
variable {α : Type} {X Y : α → ℚ} {d i a j : ℕ} {f g : α → ℚ}

def term (X Y : α → ℚ) (d i : ℕ) (z : α) := X z ^ i * Y z ^ (d-i)

def Before (a j d i : ℕ) := a < d ∨ (a=d ∧ j<i)

inductive Low (X Y : α → ℚ) (d i : ℕ) : (α → ℚ) → Prop where
  | zero : Low X Y d i (fun _ => 0)
  | one {a j : ℕ} : j ≤ a → Before a j d i → Low X Y d i (term X Y a j)
  | add {u v : α → ℚ} : Low X Y d i u → Low X Y d i v →
      Low X Y d i (fun z => u z + v z)
  | scale {u : α → ℚ} (c : ℚ) : Low X Y d i u → Low X Y d i (fun z => c * u z)

theorem Low.extend (h : Low X Y d i f)
    (l : ∀ u v : ℕ, v ≤ u → Before u v d i → Before u v a j) : Low X Y a j f := by
  induction h with
  | zero => exact .zero
  | one w b => exact .one w (l _ _ w b)
  | add _ _ p q => exact .add p q
  | scale c _ p => exact .scale c p

theorem Low.widen (h : Low X Y d i f) (w : d<a ∨ (d=a ∧ i≤j)) : Low X Y a j f := by
  apply h.extend
  intro u v _ b
  unfold Before at *
  omega

theorem prodX (X Y : α → ℚ) (d i : ℕ) :
    (fun z => X z * term X Y d i z) = term X Y (d+1) (i+1) := by
  funext z
  simp only [term, Nat.add_sub_add_right, pow_succ]
  ring

theorem prodY (X Y : α → ℚ) (l : i≤d) :
    (fun z => Y z * term X Y d i z) = term X Y (d+1) i := by
  funext z
  have v : d+1-i=d-i+1 := by omega
  simp only [term,v,pow_succ]
  ring

theorem Low.mulX (h : Low X Y d i f) :
    Low X Y (d+1) (i+1) (fun z => X z * f z) := by
  induction h with
  | zero => simpa only [mul_zero] using (Low.zero (X:=X) (Y:=Y) (d:=d+1) (i:=i+1))
  | @one u v w b =>
    rw [prodX]
    exact .one (by omega) (by unfold Before at *; omega)
  | add _ _ p q =>
    simpa only [mul_add] using (Low.add p q)
  | @scale u c _ p =>
    have h : (fun z => X z * (c * u z)) = (fun z => c * (X z * u z)) :=
      funext fun _ => mul_left_comm _ _ _
    rw [h]
    exact .scale c p

theorem Low.mulY (h : Low X Y d i f) :
    Low X Y (d+1) i (fun z => Y z * f z) := by
  induction h with
  | zero => simpa only [mul_zero] using (Low.zero (X:=X) (Y:=Y) (d:=d+1) (i:=i))
  | @one u v w b =>
    rw [prodY X Y w]
    exact .one (by omega) (by unfold Before at *; omega)
  | add _ _ p q =>
    simpa only [mul_add] using (Low.add p q)
  | @scale u c _ p =>
    have h : (fun z => Y z * (c * u z)) = (fun z => c * (Y z * u z)) :=
      funext fun _ => mul_left_comm _ _ _
    rw [h]
    exact .scale c p

theorem Low.split (h : Low X Y d (i+1) f) :
    ∃ q : ℚ, ∃ g, Low X Y d i g ∧ ∀ z, f z = q * term X Y d i z + g z := by
  induction h with
  | zero => exact ⟨0,_,.zero,by simp⟩
  | @one u v w b =>
    by_cases h : u=d ∧ v=i
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨1,_,.zero,by simp⟩
    · exact ⟨0,_,.one w (by unfold Before at *;omega),by simp⟩
  | add _ _ p q =>
    obtain ⟨a,l,al,h₁⟩ := p
    obtain ⟨b,r,br,h₂⟩ := q
    refine ⟨a+b,_,.add al br,?_⟩
    intro z
    dsimp only
    rw [h₁,h₂]
    ring
  | scale c _ p =>
    obtain ⟨a,l,al,h₁⟩ := p
    refine ⟨c*a,_,.scale c al,?_⟩
    intro z
    dsimp only
    rw [h₁]
    ring

theorem Low.start (h : Low X Y 0 0 f) : ∀ z, f z = 0 := by
  induction h with
  | zero => exact fun _ => rfl
  | one _ b => unfold Before at b;omega
  | add _ _ p q => intro z;simp [p,q]
  | scale _ _ p => intro z;simp [p]

variable {E F : Finset α}

def Dep (X Y : α → ℚ) (E : Finset α) (d i : ℕ) : Prop :=
  ∃ f : α → ℚ, Low X Y d i f ∧ ∀ z ∈ E, term X Y d i z = f z

theorem Dep.down (h : Dep X Y F d i) (s : E ⊆ F) : Dep X Y E d i := by
  obtain ⟨f,l,p⟩ := h
  exact ⟨f,l,fun z m => p z (s m)⟩

theorem Dep.mulX (h : Dep X Y E d i) : Dep X Y E (d+1) (i+1) := by
  obtain ⟨f,l,p⟩ := h
  refine ⟨_,l.mulX,?_⟩
  rw [← prodX]
  exact fun z m => congrArg (fun q => X z * q) (p z m)

theorem Dep.mulY (h : Dep X Y E d i) (w : i≤d) : Dep X Y E (d+1) i := by
  obtain ⟨f,l,p⟩ := h
  refine ⟨_,l.mulY,?_⟩
  rw [← prodY X Y w]
  exact fun z m => congrArg (fun q => Y z * q) (p z m)


/-- A separating polynomial forces a new marked monomial. -/
theorem newMark {b : ℕ} {x : α} (sub : E ⊆ F) (xe : x ∈ F)
    (lo : Low X Y b (b+1) f) (z : ∀ u ∈ E, f u = 0) (nz : f x ≠ 0) :
    ∃ d ≤ b, ∃ i ≤ d, Dep X Y E d i ∧ ¬Dep X Y F d i := by
  classical
  by_contra bad
  have go : ∀ d ≤ b, ∀ i ≤ d, Dep X Y E d i → Dep X Y F d i := by
    intro d h i l r
    by_contra n
    exact bad ⟨d,h,i,l,r,n⟩
  let Pass := fun d i => ∀ g, Low X Y d i g → (∀ u ∈ E, g u = 0) → g x = 0
  have row (n : ℕ) (hn : n ≤ b) (start : Pass n 0) : ∀ j ≤ n+1, Pass n j := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ j ih =>
      intro cap g l gz
      obtain ⟨q,w,lw,eq⟩ := l.split
      by_cases ne : q=0
      · subst q
        simp only [zero_mul,zero_add] at eq
        rw [eq]
        exact ih (by omega) _ lw (fun u m => (eq u).symm.trans (gz u m))
      have dep : Dep X Y E n j := by
        refine ⟨_,lw.scale (-(q⁻¹)),?_⟩
        intro u m
        have u0 := (eq u).symm.trans (gz u m)
        have t : q * term X Y n j u = -w u := by linarith
        apply mul_left_cancel₀ ne
        rw [t]
        field_simp
      obtain ⟨v,lv,ev⟩ := go _ hn j (by omega) dep
      have qv := ih (by omega) _ (Low.add (lv.scale q) lw) (by
        intro u m
        rw [← ev u (sub m)]
        exact (eq u).symm.trans (gz u m))
      rw [eq,ev x xe]
      exact qv
  have pass : ∀ n ≤ b, ∀ j ≤ n+1, Pass n j := by
    intro n
    induction n with
    | zero => exact fun h => row 0 h (fun _ l _ => l.start _)
    | succ n ih =>
      intro hn
      apply row _ hn
      intro g l gz
      have low : Low X Y n (n+1) g := by
        apply l.extend
        intro u v h bl
        unfold Before at *
        omega
      exact ih (by omega) _ le_rfl _ low gz
  exact nz (pass b le_rfl _ le_rfl _ lo z)

end Screening.Plane
