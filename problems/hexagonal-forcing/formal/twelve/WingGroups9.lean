import PlateGroup
import Marks53B
import Marks53C
import Marks44B
import Marks44C

/-! The four geometric families at order 9. -/
namespace Hex.Honey.Grow
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

def group53 := Case53B.family++Case53C.family
def codes53 := Marks53B.keys++Marks53C.keys

theorem group53_ok : PlateGroup 9 107520 234 addJ10 addJ6 group53 codes53 :=
  plate_group Marks53B.test Marks53C.test Case53B.volume Case53C.volume
    (by decide +kernel) Case53B.cover Case53C.cover

theorem group53_sizes : Case53B.family.length=139 ∧ Case53C.family.length=95 ∧
    group53.length=234 := by
  have len1 := congrArg List.length Marks53B.test.key
  have len2 := congrArg List.length Marks53C.test.key
  rw [List.length_map] at len1 len2
  rw [group53,List.length_append,len1,len2]
  decide +kernel

def group44 := Case44B.family++Case44C.family
def codes44 := Marks44B.keys++Marks44C.keys

theorem group44_ok : PlateGroup 9 107520 130 addJ8 addJ8 group44 codes44 :=
  plate_group Marks44B.test Marks44C.test Case44B.volume Case44C.volume
    (by decide +kernel) Case44B.cover Case44C.cover

theorem group44_sizes : Case44B.family.length=77 ∧ Case44C.family.length=53 ∧
    group44.length=130 := by
  have len1 := congrArg List.length Marks44B.test.key
  have len2 := congrArg List.length Marks44C.test.key
  rw [List.length_map] at len1 len2
  rw [group44,List.length_append,len1,len2]
  decide +kernel

def wingSet9 := group53++group44

theorem unique9 : (codes53++codes44).Nodup := by
  apply sparse_keys 16
  decide +kernel

end Hex.Honey.Grow
