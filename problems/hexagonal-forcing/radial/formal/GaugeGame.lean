import GaugeRecover

/-! Adaptive questions against known erasures and arbitrary incorrect replies. A positive credit is the number of further mismatches needed to eliminate the table. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {A : Finset (Multiset ℕ)} {F' : Multiset ℕ → ℕ} {H : ℕ → Multiset ℕ}

def Alone (A : Finset (Multiset ℕ)) (c : Multiset ℕ → ℕ) :=
  ∀ T ∈ A, ∀ U ∈ A, 0<c T → 0<c U → T=U

def vote (c : Multiset ℕ → ℕ) (m v : ℕ) (T : Multiset ℕ) :=
  if query m T=v then c T else c T-1

def Search (A : Finset (Multiset ℕ)) : ℕ → (Multiset ℕ → ℕ) → ℕ → Prop
  | 0,c,_ => Alone A c
  | b+1,c,r => Alone A c ∨ ∃ m, (0<r → Search A b c (r-1)) ∧
      ∀ v, Search A b (vote c m v) r

theorem one_search (l : Alone A F') (b r : ℕ) : Search A b F' r := by
  cases b with
  | zero => exact l
  | succ b => exact .inl l

theorem vote_same (c : Multiset ℕ → ℕ) (T : Multiset ℕ) (m : ℕ) :
    vote c m (query m T) T=c T := if_pos rfl

theorem vote_lower (c : Multiset ℕ → ℕ) (m v : ℕ) (T : Multiset ℕ) :
    c T≤vote c m v T + 1 := by
  rw [vote]
  split <;> omega

theorem vote_upper (c : Multiset ℕ → ℕ) (m v : ℕ) (T : Multiset ℕ) :
    vote c m v T≤c T := by
  rw [vote]
  split <;> omega

theorem pair_depth (a : T ∈ A) (u : U ∈ A) (h : T≠U)
    (p : Search A b F' r) (l : 0<F' T) (t : 0<F' U) :
    F' T+F' U+r≤b+1 := by
  induction b generalizing F' r with
  | zero => exact (h (p _ a _ u l t)).elim
  | succ b ih =>
    rcases p with p|⟨m,q,w⟩
    · exact (h (p _ a _ u l t)).elim
    by_cases g : 0<r
    · have := ih (q g) l t
      omega
    by_cases v : 1<F' T
    · have A := vote_lower F' m (query m U) T
      have B := vote_same F' U m
      have := ih (w (query m U)) (by omega) (by omega)
      omega
    by_cases z : 1<F' U
    · have A := vote_lower F' m (query m T) U
      have B := vote_same F' T m
      have := ih (w (query m T)) (by omega) (by omega)
      omega
    omega

end Forests
end Hex.Honey
