import TightMask

/-! On this strip dilation by one hexagonal cell is exactly the union of the bit mask with six shifts. This avoids constructing a second list of 308 cells per arm. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def margin (p : Pt) := -15≤p.1 ∧ p.1<31 ∧ -23≤p.2

def expand (k : ℕ) :=
  k ||| ((k <<< 1) ||| ((k <<< 48) ||| ((k <<< 47) |||
  ((k >>> 1) ||| ((k >>> 48) ||| (k >>> 47))))))

theorem expand_union (a b : ℕ) : expand (a ||| b)=expand a ||| expand b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [expand,Nat.shiftLeft_or_distrib,Nat.shiftRight_or_distrib,Nat.testBit_or]
  ac_rfl

theorem shift_up {i j n : ℕ} (w : j=i+n) : (2:ℕ)^i <<< n=2^j := by
  rw [w,Nat.shiftLeft_eq,pow_add]

theorem shift_down {i j n : ℕ} (w : i=j+n) : (2:ℕ)^i >>> n=2^j := by
  rw [w,Nat.shiftRight_eq_div_pow,pow_add,Nat.mul_div_cancel _ (by positivity)]

theorem adjusted (q : Pt) (m : margin q) : expand (2^field q)=paint (stencil q) := by
  unfold margin at m
  have a : field (q+dir 0)=field q+1 := by
    change (q.1+1+24).toNat+48*(q.2+0+24).toNat=_
    unfold field; omega
  have b : field (q+dir 1)=field q+48 := by
    change (q.1+0+24).toNat+48*(q.2+1+24).toNat=_
    unfold field; omega
  have c : field (q+dir 2)=field q+47 := by
    change (q.1+(-1)+24).toNat+48*(q.2+1+24).toNat=_
    unfold field; omega
  have d : field q=field (q+dir 3)+1 := by
    change _=(q.1+(-1)+24).toNat+48*(q.2+0+24).toNat+1
    unfold field; omega
  have e : field q=field (q+dir 4)+48 := by
    change _=(q.1+0+24).toNat+48*(q.2+(-1)+24).toNat+48
    unfold field; omega
  have f : field q=field (q+dir 5)+47 := by
    change _=(q.1+1+24).toNat+48*(q.2+(-1)+24).toNat+47
    unfold field; omega
  simp only [expand,stencil,paint,shift_up a,shift_up b,shift_up c,shift_down d,
    shift_down e,shift_down f,Nat.or_zero]

theorem halo_eq (D : List Pt) (h : ∀ p ∈ D, margin p) :
    expand (paint D)=paint (D.flatMap stencil) := by
  induction D with
  | nil => decide
  | cons q D ih =>
    have a := ih (fun _ i => h _ (List.mem_cons_of_mem _ i))
    rw [paint,expand_union,adjusted q (h _ (List.mem_cons_self ..)),a]
    simp only [List.flatMap_cons,stencil,List.cons_append,List.nil_append,paint,Nat.or_zero,
      Nat.or_assoc]

theorem margin_halo (h : margin q) (w : p ∈ stencil q) : inStrip p := by
  unfold margin at h
  have step : ∀ i : I, -1≤(dir i).1 ∧ (dir i).1≤1 ∧ -1≤(dir i).2 ∧ (dir i).2≤1 := by decide
  rcases stencil_adj w with rfl|z
  · unfold inStrip; omega
  obtain ⟨i,rfl⟩ := z.symm
  have := step i
  unfold inStrip
  simp only [Prod.fst_add,Prod.snd_add]
  omega

end Saddle
end Grow
end Hex.Honey
