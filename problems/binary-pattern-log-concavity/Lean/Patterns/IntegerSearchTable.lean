import Patterns.IntegerSearchColumn
import Patterns.LastShiftList

/-!
# A finite search table at any nonnegative weight

The pattern bound B may come from an activity cap or a uniform bound.
Within each column the current activity determines the integer lengths.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LastShift LongPattern Set
open scoped Classical

def atLength (c : Center) (n : ℕ) := resize c (max 1 n) (le_max_left _ _)

def rows (c : Center) (z : ℝ) : Finset Center :=
  (picks_finite c z).toFinset.image (atLength c)

def table (P K J B : ℕ) (z : ℝ) : Finset Center :=
  (column_count P K J B).1.toFinset.biUnion fun c => rows c z

def search (P K J : ℕ) (U z : ℝ) : Finset Center :=
  table P K J (bound J U) z

def perColumn (J B : ℕ) := max (1+(J+2)*B) (2*J+2) + 2*(4*(J+1)-2)

def comparisons (J B : ℕ) := 4*B^2*J*perColumn J B

variable {P K J B n : ℕ} {c d : Center} {z y U : ℝ}

theorem table_member (hc : c ∈ columns P K J B)
    (hn : 1 ≤ n) (hi : n ∈ picks c z) :
    resize c n hn ∈ table P K J B z := by
  have he : resize c n hn = atLength c n := by
    simp only [atLength,resize,max_eq_right hn]
  rw [table,Finset.mem_biUnion]
  exact ⟨c,(column_count P K J B).1.mem_toFinset.mpr hc,Finset.mem_image.mpr
    ⟨n,(picks_finite c z).mem_toFinset.mpr hi,he.symm⟩⟩

theorem included (hc : c ∈ columns P K J (bound J U))
    (hn : 1 ≤ n) (hi : n ∈ picks c z) :
    resize c n hn ∈ search P K J U z := table_member hc hn hi

theorem includes (hc : c.fits P K) (hk : c.k ≤ J) (hp : c.p < bound J U)
    (hn : c.n ∈ picks c z) : c ∈ search P K J U z :=
  included (c:=resize c 1 le_rfl) ⟨hc,hk,hp,rfl⟩ c.hn hn

theorem table_scope (hc : c ∈ table P K J B z) :
    c.fits P K ∧ c.k ≤ J ∧ c.p < B := by
  obtain ⟨d,hd,h⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨hf,hi,hp,_⟩ := (column_count P K J B).1.mem_toFinset.mp hd
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨hf,hi,hp⟩

theorem in_scope (hc : c ∈ search P K J U z) :
    c.fits P K ∧ c.k ≤ J ∧ c.p < bound J U := table_scope hc

theorem rows_count (hi : c.k ≤ J) (hp : c.p < B) (z : ℝ) :
    (rows c z).card ≤ perColumn J B := by
  refine Finset.card_image_le.trans ?_
  rw [← ncard_eq_toFinset_card _ (picks_finite c z)]
  refine (picks_count c z).trans (Nat.add_le_add ?_ ?_)
  · apply (start_bound c).trans
    have := Nat.mul_le_mul (Nat.add_le_add_right hi 2) hp.le
    omega
  have hd : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  omega

theorem table_count (P K J B : ℕ) (z : ℝ) :
    (table P K J B z).card ≤ comparisons J B := by
  obtain ⟨hf,hb⟩ := column_count P K J B
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c ∈ hf.toFinset, perColumn J B := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨_,hi,hp,_⟩ := hf.mem_toFinset.mp hc
      exact rows_count hi hp _
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((ncard_eq_toFinset_card _ hf).symm.le.trans hb)

theorem search_count (P K J : ℕ) (U z : ℝ) :
    (search P K J U z).card ≤ comparisons J (bound J U) :=
  table_count P K J (bound J U) z

theorem preserve (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hy : y ≤ reference P K z) (hl : y ∈ lowerBounds (scores P K J z)) :
    attaining P K J z y ⊆ ↑(search P K J U z) := by
  rintro c ⟨hc,hi,hb,he⟩
  exact includes hc hi (below hp hk hz hu hc hi hb (he.le.trans hy))
    (picked hp hk hc hz hy (column_lower hi hc hl) ⟨c.hn,hb,he⟩)

theorem improve (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hc : c.fits P K) (hi : c.k ≤ J) (hb : 0 < c.row z c.k) (he : c.gap z ≤ reference P K z)
    (hx : c ∉ search P K J U z) :
    ∃ d ∈ search P K J U z, d.p = c.p ∧ d.k = c.k ∧
      0 < d.row z d.k ∧ d.gap z < c.gap z := by
  have hl := below hp hk hz hu hc hi hb he
  have hn : c.n ∉ picks c z := fun h => hx (includes hc hi hl h)
  obtain ⟨m,hm,hm',hs,hg⟩ := replace hp hk hc hz c.hn hb he hn
  exact ⟨resize c m hm',included (c:=resize c 1 le_rfl) ⟨hc,hi,hl,rfl⟩ hm' hm,
    rfl,rfl,hs,hg⟩

end Patterns.Weighted.IntegerSearch
