import Nine.Packets
import Nine.Triple
import Init.Data.Vector.OfFn

namespace Nine

/-- The executable part of a certificate row consists of the two input masks
and a predicate for each packet. Each positive result constructs a partition. -/
structure CheckedRow (m : Nat) where
  ma : Nat
  mb : Nat
  first : Triple → Bool
  second : Triple → Bool
  third : Triple → Bool
  first_sound : ∀ t, first t = true → Partition (bags m ma mb).1 t.vals
  second_sound : ∀ t, second t = true → Partition (bags m ma mb).2.1 t.vals
  third_sound : ∀ t, third t = true → Partition (bags m ma mb).2.2 t.vals

private def cut (n start width : Nat) : Nat :=
  (n >>> start) &&& ((1 <<< width)-1)

private theorem cut_sound {n start width i : Nat} (h : (cut n start width).testBit i = true) :
    n.testBit (start+i) = true := by
  simp only [cut,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
  exact h.1

/-- Store only the x-coordinates 78..148 and y-coordinates 0..148.
The larger intermediate slab is cut just once per packet. -/
private def cacheRows (ws : List Nat) : Vector Nat 71 :=
  let stride := ws.sum + 1
  let slab := cut (packetBits ws) (78*stride) (71*stride)
  Vector.ofFn fun i : Fin 71 => cut slab (i.val*stride) 149

private def lookup (total : Nat) (rows : Vector Nat 71) (t : Triple) : Bool :=
  if hi : t.x-78 < 71 then
    (t.total == total) && (78 ≤ t.x) && ((rows[t.x-78]'hi).testBit t.y)
  else false

private theorem lookup_sound (ws : List Nat) (t : Triple)
    (h : lookup ws.sum (cacheRows ws) t = true) : Partition ws t.vals := by
  by_cases hi : t.x-78 < 71
  · simp only [lookup,dif_pos hi,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨ht,hlo⟩,hit⟩ := h
    simp only [cacheRows,Vector.getElem_ofFn] at hit
    have raw := cut_sound (cut_sound hit)
    have idx : 78*(ws.sum+1) + ((t.x-78)*(ws.sum+1) + t.y) =
        t.x*(ws.sum+1)+t.y := by
      rw [← Nat.add_assoc,← Nat.add_mul]
      rw [show 78+(t.x-78) = t.x by omega]
    rw [idx] at raw
    exact packet_sound ws t.x t.y t.z ht raw
  · simp [lookup,hi] at h

private def prepareBag (ws : List Nat) :
    { p : Triple → Bool // ∀ t, p t = true → Partition ws t.vals } :=
  ⟨lookup ws.sum (cacheRows ws), lookup_sound ws⟩

def prepareRow (m ma mb : Nat) : CheckedRow m :=
  let bs := bags m ma mb
  let a := prepareBag bs.1
  let b := prepareBag bs.2.1
  let c := prepareBag bs.2.2
  ⟨ma,mb,a.val,b.val,c.val,a.property,b.property,c.property⟩

end Nine
