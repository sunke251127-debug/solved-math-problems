import MeadowWorld
import TrellisErrors

/-! For distinct probes one unknown error costs the same distance as two known erasures. A whole profile, rather than a single representative of that profile, is the object to identify. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Meadow
open Panels Pollen Grow Grow.Saddle.Gauge
open Grow.Saddle.Gauge.Trellis (PossibleWord ambiguity differing)
variable {D E : World} {S : Finset ℕ} {n r e : ℕ}

def tolerates (r e : ℕ) (S : Finset ℕ) :=
  ∀ D E : World, Optimal D.A 10 → Optimal E.A 10 → ∀ Z w, (Z : Finset ℕ).card≤r →
    PossibleWord S (readout [] D.A) Z w e → PossibleWord S (readout [] E.A) Z w e →
    D.forkSizes=E.forkSizes

def gap (n : ℕ) (S : Finset ℕ) :=
  ∀ D E : World, Optimal D.A 10 → Optimal E.A 10 → D.forkSizes≠E.forkSizes →
    n<(differing S (readout [] D.A) (readout [] E.A)).card

theorem distance : tolerates r e S ↔ gap (r+2*e) S := by
  constructor
  · intro a D E x y h
    by_contra! m
    obtain ⟨Z,w,b,p,q⟩ := (ambiguity (S:=S) (r:=r) (s:=e)
      (readout [] D.A) (readout [] E.A)).mpr m
    exact h (a D E x y Z w b p q)
  intro a D E x y Z w b p q
  by_contra h
  exact Nat.not_le.mpr (a D E x y h) ((ambiguity (r:=r)
    (readout [] D.A) (readout [] E.A)).mp ⟨Z,w,b,p,q⟩)

theorem clear : gap 0 S ↔ recovers S := by
  constructor
  · intro h D E x y u
    by_contra r
    obtain ⟨i,m⟩ := Finset.card_pos.mp (h _ _ x y r)
    obtain ⟨b,a⟩ := mem_filter.mp m
    exact a (u i b)
  intro h D E x y r
  apply Finset.card_pos.mpr
  by_contra q
  exact r (h D E x y (fun i b => Classical.byContradiction
    (fun a => q ⟨i,mem_filter.mpr ⟨b,a⟩⟩)))

theorem after_erase (S : Finset ℕ) (i : ℕ) (f g : Signal) :
    differing (S.erase i) f g=(differing S f g).erase i := by
  ext
  simp [differing,and_assoc]

theorem step : gap (n+1) S ↔ Spare (gap n) S := by
  constructor
  · intro h i D E x y t
    have r := h _ _ x y t
    rw [after_erase]
    by_cases a : i ∈ differing S (readout [] D.A) (readout [] E.A)
    · have := card_erase_add_one a
      omega
    rw [erase_eq_of_notMem a]
    omega
  intro h D E x y t
  have q := h 0 D E x y t
  rw [after_erase] at q
  obtain ⟨i,a⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) q)
  have b := mem_of_mem_erase a
  have w := h i D E x y t
  rw [after_erase] at w
  have := card_erase_add_one b
  omega

theorem one : gap 1 S ↔ Spare recovers S :=
  step.trans (forall_congr' fun _ => clear)

theorem two : gap 2 S ↔ Spare (Spare recovers) S :=
  step.trans (forall_congr' fun _ => one)

theorem three : gap 3 S ↔ Spare (Spare (Spare recovers)) S :=
  step.trans (forall_congr' fun _ => two)

end Books.Sections.Policy.Meadow
end Hex.Honey
