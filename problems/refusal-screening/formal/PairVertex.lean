import PairWeight
namespace Screening.Pairs
open Finset Equiv

theorem identityChoice {s t : ℕ} (a : 0 < s) (b : 0 < t) :
    s * (s-1).choose (t-1) = s.choose t * t := by
  have t0 := Nat.add_one_mul_choose_eq (s-1) (t-1)
  rw [show (s-1)+1=s by omega,show (t-1)+1=t by omega] at t0
  exact t0

variable {k n H h : ℕ}
variable {α : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {v : α} {e : Finset α}

theorem Sys.fee (s : Sys F C k n) (em : e ∈ F) (r : Major k n H) (hk : 2 ≤ k)
    (he : wid C e ≤ h) :
    k * Fintype.card (Perm α) ≤ (h-1).choose (k-1) * payment C n H e := by
  have b := s.widthLow em
  let a := (goods e (e ∪ C e)).card
  have e1 : wid C e * a ≤ payment C n H e := Nat.le_sub_of_add_le (s.charge em r)
  calc
    _ = k * ((wid C e).choose k * a) := by rw [← s.sizeCost em]
    _ = ((wid C e).choose k * k) * a := by ac_rfl
    _ = (wid C e-1).choose (k-1) * (wid C e * a) := by
        rw [← identityChoice (show 0 < wid C e by omega) (by omega : 0 < k)];ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) e1

theorem rootBound {h k b d P M : ℕ} (hk : 2 ≤ k) (kh : k ≤ h)
    (a : (h-1-b).choose (k-1) ≤ d)
    (f : d*M ≤ (h-1).choose (k-1)*P) :
    (h-1)*M ≤ (h-1)*P + (k-1)*b*M := by
  let V := (h-1).choose (k-1)
  let X := (h-1-1).choose (k-2)
  have q := shrink b (h-1) (k-2)
  rw [show k-2+1=k-1 by omega] at q
  have B : V ≤ d + b*X := q.trans (Nat.add_le_add_right a _)
  have t : (h-1)*X = V * (k-1) := by
    have eq := identityChoice (s:=h-1) (t:=k-1) (by omega) (by omega)
    rw [show k-1-1 = k-2 by omega] at eq
    exact eq
  have vp : 0 < V := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ vp
  calc
    _ ≤ (d+b*X)*((h-1)*M) := Nat.mul_le_mul_right _ B
    _ = (h-1)*(d*M) + (h-1)*X*(b*M) := by rw [add_mul];congr 1 <;> ac_rfl
    _ ≤ (h-1)*(V*P) + V*(k-1)*(b*M) := by
        rw [t]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ f) _
    _ = _ := by rw [mul_add V];congr 1 <;> ac_rfl

theorem Sys.point (s : Sys F C k n) (r : Major k n H) (hk : 2 ≤ k)
    (en : 4*k ≤ n) (nn : 16 ≤ n) (vm : v ∈ F.biUnion id) :
    n * (k * Fintype.card (Perm α)) ≤ n * (∑ f ∈ link F v, payment C n H f) +
      16*(k-1)*(atPoint F C v).card * (k * Fintype.card (Perm α)) := by
  classical
  let M := k * Fintype.card (Perm α)
  let b := (atPoint F C v).card
  let I := link F v
  let P := ∑ f ∈ I, payment C n H f
  have non : I.Nonempty := by
    obtain ⟨i,im,vi⟩ := mem_biUnion.mp vm
    exact ⟨i,mem_filter.mpr ⟨im,vi⟩⟩
  obtain ⟨g,gI,maxi⟩ := I.exists_max_image (wid C) non
  obtain ⟨gm,vg⟩ := mem_filter.mp gI
  let h := wid C g
  have kh : k ≤ h := s.widthLow gm
  by_cases sm : 8*h ≤ n
  · have paid : M ≤ P := (s.smallPay gm r en (by omega) sm).trans
      (single_le_sum (f:=payment C n H) (fun _ _ => Nat.zero_le _) gI)
    exact (Nat.mul_le_mul_left n paid).trans (Nat.le_add_right ..)
  have lo : n ≤ 16*(h-1) := by omega
  have t : I.card*M ≤ (h-1).choose (k-1)*P := by
    calc
      _ = ∑ _ ∈ I, M := by simp
      _ ≤ ∑ f ∈ I, (h-1).choose (k-1)*payment C n H f :=
          sum_le_sum fun f fm => s.fee (mem_filter.mp fm).1 r hk (maxi f fm)
      _ = _ := (Finset.mul_sum ..).symm
  have sr : Sys F C (k-1+1) n := by rw [show k-1+1=k by omega]; exact s
  have deg : (h-1-b).choose (k-1) ≤ I.card := sr.linkCount gm vg
  have rb := rootBound hk kh deg t
  change n*M ≤ n*P + 16*(k-1)*b*M
  apply Nat.le_of_mul_le_mul_left _ (show 0<h-1 by omega)
  calc
    _ = n*((h-1)*M) := by ac_rfl
    _ ≤ n*((h-1)*P+(k-1)*b*M) := Nat.mul_le_mul_left _ rb
    _ ≤ n*((h-1)*P)+(16*(h-1))*((k-1)*b*M) := by
        rw [mul_add n];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) _
    _ = _ := by rw [mul_add (h-1)]; congr 1 <;> ac_rfl

end Screening.Pairs
