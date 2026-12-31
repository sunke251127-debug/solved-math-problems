import StepPair
import BottomSmall

/-! A finite witness of the unique nearest pair for each short exceptional length. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}
open Low
variable {x y u v d : ℕ}

def shortValues (n r : ℕ) := (words (n+1) r).image (series (0:ℕ))

theorem Family.short_values (h : Family k n r) : bottoms k=↑(shortValues n r) := by
  ext v
  rw [mem_coe,shortValues,mem_image]
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨W,t,p⟩ := h.member a
    exact ⟨W,t,by rw [p,word_bottom]⟩
  rintro ⟨W,t,rfl⟩
  rw [← word_bottom k]
  exact h.bottom_member t

def TestPair (s : Finset ℕ) (d x y : ℕ) :=
  x ∈ s ∧ y ∈ s ∧ x<y ∧ y-x=d ∧
    ∀ u ∈ s, ∀ v ∈ s, u<v → u=x ∧ v=y ∨ d<v-u

def ReportPair (k d x y : ℕ) :=
  IsLeast (bottomSteps k) d ∧ bottomPairs k d={(x,y)}

theorem test_pair {s : Finset ℕ} (h : bottoms k=↑s) (w : TestPair s d x y) :
    ReportPair k d x y := by
  obtain ⟨a,b,p,c,t⟩ := w
  have z : (x,y) ∈ bottomPairs k d := ⟨by rw [h];exact a,by rw [h];exact b,p,c⟩
  refine ⟨⟨⟨(x,y),z⟩,?_⟩,?_⟩
  · rintro f ⟨⟨u,v⟩,m,n,l,rfl⟩
    rw [h] at m n
    rcases t u m v n l with ⟨rfl,rfl⟩|g
    · exact le_of_eq c.symm
    exact g.le
  ext ⟨u,v⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨m,n,l,t₁⟩
    rw [h] at m n
    rcases t u m v n l with ⟨rfl,rfl⟩|g
    · rfl
    exact (g.ne t₁.symm).elim
  rintro u
  rw [u]
  exact z

theorem ReportPair.number (h : ReportPair k d x y) :
    IsLeast (bottomSteps k) d ∧ (bottomPairs k d).ncard=1 :=
  ⟨h.1,by rw [h.2,Set.ncard_singleton]⟩

theorem short_four : ReportPair 4 34 30 64 := by
  apply test_pair (s:={30,64})
  · simp [bottom_four]
  unfold TestPair
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem short_tests :
    TestPair (shortValues 1 2) 72 2208 2280 ∧
    TestPair (shortValues 1 3) 216 4480 4696 ∧
    TestPair (shortValues 2 1) 224 37888 38112 ∧
    TestPair (shortValues 2 2) 480 80576 81056 ∧
    TestPair (shortValues 2 3) 448 165504 165952 := by
  rw [show shortValues 1 2={2208,2280} by decide +kernel,
    show shortValues 1 3={4480,4696} by decide +kernel,
    show shortValues 2 1={37888,38112} by decide +kernel,
    show shortValues 2 2={77824,78496,80576,81056} by decide +kernel,
    show shortValues 2 3={157696,159264,165504,165952,166944,171360} by decide +kernel]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold TestPair <;> decide +kernel

theorem short_cases (g : CompleteLaw) :
    ReportPair 9 72 2208 2280 ∧
    ReportPair 10 216 4480 4696 ∧
    ReportPair 12 224 37888 38112 ∧
    ReportPair 13 480 80576 81056 ∧
    ReportPair 14 448 165504 165952 := by
  obtain ⟨a,b,c,d,e⟩ := short_tests
  exact ⟨test_pair (g 9 (by decide)).short_values a,
    test_pair (g 10 (by decide)).short_values b,test_pair (g 12 (by decide)).short_values c,
    test_pair (g 13 (by decide)).short_values d,test_pair (g 14 (by decide)).short_values e⟩

end Hex.Honey.Radial
