import SplitArena
import SplitScale

/-! Convert the extra-event probability for the actual arena into the
lower bound with q replaced by the common degree cap t+s. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}

theorem two_factors {a b u v : ℚ} (za : 0 ≤ Z) (pa : 0 < a) (pb : 0 < b)
    (x : a ≤ u) (y : b ≤ v) :
    Z/(2*u*v) ≤ Z/(2*a*b) :=
  div_le_div_of_nonneg_left za (by positivity)
    (mul_le_mul (by linarith) y pb.le (by linarith))

theorem price_order (rs : R ⊆ A) (xa : x ∈ A) (ya : y ∈ A) (xy : x ≠ y)
    (touch : x ∈ R ∨ y ∈ R) (rc : R.card+1=t)
    (ac : A.card+1 ≤ t+b+l+(t+s)) (hz : 0 ≤ Z) :
    (if x ∈ R then priceI t s b l Z else priceX t s b l Z) ≤
      Z * (rate R x * (rate (step R x) y / size (step R x) (A.erase x)) / size R A) := by
  have a : 0 < size R A := size_pos R ⟨x,xa⟩
  have b' : 0 < size (step R x) (A.erase x) :=
    size_pos _ ⟨y,mem_erase.mpr ⟨xy.symm,ya⟩⟩
  have ca : (A.card:ℚ)+1 ≤ (t:ℚ)+b+l+(t+s) := by exact_mod_cast ac
  have cr : (R.card:ℚ)+1 = t := by exact_mod_cast rc
  have lim : size R A ≤ ((t:ℚ)-1)/2+b+l+(t+s) := by
    rw [size_formula rs]
    linarith
  have identity : Z*(rate R x * (rate (step R x) y / size (step R x) (A.erase x)) /
      size R A) = Z/(2*size R A*size (step R x) (A.erase x)) := by
    have h : rate R x * rate (step R x) y = 1/2 := by
      by_cases p : x ∈ R
      · simp [rate,step,p]
      · simp [rate,step,p,touch.resolve_left p]
    rw [← mul_div_assoc (rate R x),h]
    field_simp
  rw [identity]
  split
  · rename_i p
    apply two_factors hz a b' lim
    rw [step,if_pos p,size_formula (empty_subset _),erase_card xa,card_empty]
    push_cast
    linarith
  · rename_i p
    apply two_factors hz a b' lim
    rw [step,if_neg p,size_formula (smaller rs p),erase_card xa]
    linarith

theorem arena_price [Fintype α] (c : PairCover E T) (w : Tests E C)
    (em : e ∈ E) (eq : e = {x,y}) (m : j ∈ leaders E T C e x)
    (lim : (nbr E j).card ≤ T.card+s)
    (sz : (patch C e).card = T.card+b) (sl : (T \ patch C e).card=l) (hz : 0 ≤ Z) :
    (if x ∈ T then priceI T.card s b l Z else priceX T.card s b l Z) ≤
      Z * avg (T.erase j) (univ.erase j) (fun o => signal E C e (some x) j (front j o)) := by
  obtain ⟨jt,n,_,jc⟩ := member_leader m
  have sub := arena_edge w em jc T
  have cover : x ∈ T.erase j ∨ y ∈ T.erase j := by
    obtain ⟨a,am,ae⟩ := (c _ em).2
    have nn : a ≠ j := fun z => disjoint_left.mp (w.avoid _ em) ae (z ▸ jc)
    rw [eq,mem_insert,mem_singleton] at ae
    rcases ae with rfl|rfl
    · exact Or.inl (mem_erase.mpr ⟨nn,am⟩)
    · exact Or.inr (mem_erase.mpr ⟨nn,am⟩)
  have h := arena_length jt e C E
  rw [sz,sl] at h
  have a := price_order (s:=s) (b:=b) (l:=l) (arena_cover E T C e j)
    (sub (by rw [eq];simp)) (sub (by rw [eq];simp))
    (show x ≠ y from distinct c (eq ▸ em)) cover (card_erase_add_one jt)
    (h.trans (Nat.add_le_add_left lim _)) hz
  have r : x ∈ T.erase j ↔ x ∈ T :=
    ⟨fun h => (mem_erase.mp h).2,fun h => mem_erase.mpr ⟨n.symm,h⟩⟩
  simp only [r] at a
  exact a.trans (mul_le_mul_of_nonneg_left (arena_bound c w em eq m) hz)

end Screening.Split.Ordering
