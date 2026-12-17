import Patterns.TiltGap

/-! The winner may be strictly beyond both limiting candidates.
All four orientations at length 100 and cutoff 48, tested in the kernel. -/

namespace Patterns.Weighted.FiniteRow

set_option maxHeartbeats 2600000 in
private theorem cert_up10 : wins (score 100 1000 1000 2 0) 56 48 19=true := by
  decide +kernel

theorem jump_up10 (w : Family) (hp : w.a+w.b=1) (hb : w.base=true) (hu : w.start=false)
    (hz : w.z=1/1000) : Down.Winner w 100 48 56 := by
  exact winner w hp 100 1000 1000 2 0 48 56 19 (by decide) (by decide)
    (by norm_num [hz]) (by norm_num [Family.pathLaw, Family.offset, hb, hu, hz])
    (by simp [Family.offset, Family.model, hb, hu]) (by simp [Family.model, hb, hu])
    (by decide) (by decide) (by decide) (by decide) cert_up10

set_option maxHeartbeats 2600000 in
private theorem cert_down01 : wins (score 100 1000 1000 1 0) 56 48 19=true := by
  decide +kernel

theorem jump_down01 (w : Family) (hp : w.a+w.b=1) (hb : w.base=false) (hu : w.start=true)
    (hz : w.z=1/1000) : Down.Winner w 100 48 56 := by
  exact winner w hp 100 1000 1000 1 0 48 56 19 (by decide) (by decide)
    (by norm_num [hz]) (by norm_num [Family.pathLaw, Family.offset, hb, hu, hz])
    (by simp [Family.offset, Family.model, hb, hu]) (by simp [Family.model, hb, hu])
    (by decide) (by decide) (by decide) (by decide) cert_down01

set_option maxHeartbeats 2600000 in
private theorem cert_up01 : wins (score 100 1000 1 0 0) 57 48 19=true := by
  decide +kernel

theorem jump_up01 (w : Family) (hp : w.a+w.b=1) (hb : w.base=false) (hu : w.start=false)
    (hz : w.z=1/1000) : Down.Winner w 100 48 57 := by
  exact winner w hp 100 1000 1 0 0 48 57 19 (by decide) (by decide)
    (by norm_num [hz]) (by norm_num [Family.pathLaw, Family.offset, hb, hu, hz])
    (by simp [Family.offset, Family.model, hb, hu]) (by simp [Family.model, hb, hu])
    (by decide) (by decide) (by decide) (by decide) cert_up01

set_option maxHeartbeats 2600000 in
private theorem cert_down10 : wins (score 100 1000 1 0 1) 56 48 19=true := by
  decide +kernel

theorem jump_down10 (w : Family) (hp : w.a+w.b=1) (hb : w.base=true) (hu : w.start=true)
    (hz : w.z=1/1000) : Down.Winner w 100 48 56 := by
  exact winner w hp 100 1000 1 0 1 48 56 19 (by decide) (by decide)
    (by norm_num [hz]) (by norm_num [Family.pathLaw, Family.offset, hb, hu, hz])
    (by simp [Family.offset, Family.model, hb, hu]) (by simp [Family.model, hb, hu])
    (by decide) (by decide) (by decide) (by decide) cert_down10

end Patterns.Weighted.FiniteRow
