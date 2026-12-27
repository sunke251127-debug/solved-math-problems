import CentralTest

/-! Separation between the finite clip tables and the arbitrary tree.
The tables are independent of the index n. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


structure HeavyTable (i : D.Area) : Prop where
  eight2 : (D.figures i).q=8 → D.target i=2 → 10≤(D.cold i).card
  eight3 : (D.figures i).q=8 → D.target i=3 → 35≤(D.cold i).card
  ten4 : (D.figures i).q=10 → D.target i=4 → 70≤(D.cold i).card
  ten5 : (D.figures i).q=10 → D.target i=5 → D.Peak i 2 ∨ D.Beyond i 2
  twelve : (D.figures i).q=12 → D.target i=6 → D.Peak i 4 ∨ D.Beyond i 4

def HeavyTables : Prop :=
  ∀ {D : World} {k} {i : D.Area}, 3≤k → Optimal D.A k →
    (D.figures i).D=0 → D.HeavyTable i

structure CentralNode (i : D.Area) : Prop where
  even : (D.zeroPorts i).card%2=0
  tests : ∀ K ⊆ D.joint i, D.Central i K

theorem zero_count (hk : 3≤k) (a : Optimal D.A k)
    (m : ∀ t ∈ D.joint i, 0≤D.valence i t) :
    ((D.zeroPorts i).card:ℤ)=D.demand i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have w (t) (b : t ∈ D.joint i) : D.debit i t=if D.valence i t=0 then 1 else 0 := by
    have v := D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)
    have := m t b
    unfold debit at *
    split <;> omega
  have e := D.shared_debit hk l z i
  rw [sum_congr rfl w,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  exact e

theorem six_cold (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures i).q=6)
    (f : (D.figures i).D=0) : 13≤(D.cold i).card := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have y := D.reserve_six hk a (D.separated (by omega) l) q f _ (Subset.refl _)
  have e (t) : 13≤floorSix t := by
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | _+6 => exact Nat.le_refl _
  exact (e _).trans y

private theorem cases (q d c : ℕ) (e : q=4 ∨ q=6 ∨ q=8 ∨ q=10 ∨ q=12)
    (s : c+q=2*d+6) (h : 2≤d) (f : d≤3) (m : c≤q) :
    (q=6 ∧ d=2 ∧ c=4) ∨ (q=6 ∧ d=3 ∧ c=6) ∨ (q=8 ∧ d=2 ∧ c=2) ∨
    (q=8 ∧ d=3 ∧ c=4) ∨ (q=10 ∧ d=2 ∧ c=0) ∨ (q=10 ∧ d=3 ∧ c=2) ∨
    (q=12 ∧ d=3 ∧ c=0) := by
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rcases (show d=2 ∨ d=3 by omega) with rfl|rfl <;>
    simp <;> omega

theorem central_node (hk : 3≤k) (a : Optimal D.A k)
    (g : 2≤D.gap i) (f : (D.figures i).D=0)
    (m : ∀ t ∈ D.joint i, 0≤D.valence i t) (T : D.HeavyTable i) : D.CentralNode i := by
  have w := D.zero_count hk a m
  rw [demand,f] at w
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  have l : (D.zeroPorts i).card≤(D.figures i).q :=
    (card_le_card (D.zero_sub i)).trans (card_le_card (filter_subset ..))
  have h := D.fee_rest hk a i
  have t := D.fee_cast hk a i
  have e := cases (D.figures i).q (D.fee i) (D.zeroPorts i).card
    (by omega) (by omega) (by omega) (by omega) l
  clear b
  have u := t
  rw [gap,f] at u
  refine ⟨by omega,fun K sub => ?_⟩
  rcases e with ⟨q,d,z⟩|⟨q,d,z⟩|⟨q,d,z⟩|⟨q,d,z⟩|⟨q,d,z⟩|⟨q,d,z⟩|⟨q,d,z⟩
  · exact D.nonpeak sub z (a:=4) (by rw [d];decide) (D.six_cold hk a q f) (by decide)
  · exact D.nonpeak sub z (a:=8) (by rw [d];decide) (D.six_cold hk a q f) (by decide)
  · exact D.nonpeak sub z (a:=4) (by rw [d];decide) (T.eight3 q (by omega)) (by decide)
  · exact D.nonpeak sub z (a:=8) (by rw [d];decide) (T.eight2 q (by omega)) (by decide)
  · exact D.at_peak (by decide) (T.ten5 q (by omega)) z (by rw [d];decide) sub
  · exact D.nonpeak sub z (a:=8) (by rw [d];decide) (T.ten4 q (by omega)) (by decide)
  exact D.at_peak (by decide) (T.twelve q (by omega)) z (by rw [d];decide) sub

end Hex.Honey.World
