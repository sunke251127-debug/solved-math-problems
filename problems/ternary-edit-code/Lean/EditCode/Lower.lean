import EditCode.Model

namespace EditCode

/- These are the ordinary base-three integers for the strings listed in
   local_seed35.txt and prefix35.txt, in order. Leading zeroes are restored
   by `digits`, which always produces six trits. -/
def publishedWitness : List Word :=
  [13, 44, 59, 72, 82, 96, 130, 146, 165, 188, 198, 223, 252, 274,
   303, 332, 345, 351, 365, 403, 421, 456, 461, 471, 488, 511, 525,
   550, 610, 614, 624, 662, 666, 683, 724]

def searchWitness : List Word :=
  [14, 34, 36, 57, 80, 101, 125, 129, 136, 162, 187, 194, 229, 251,
   265, 312, 327, 340, 353, 392, 396, 416, 444, 458, 466, 510, 536,
   542, 576, 607, 627, 652, 694, 719, 723]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem publishedWitness_valid : ValidCode publishedWitness :=
  (validCode_iff_checked _).2 (by decide +kernel)
theorem searchWitness_valid : ValidCode searchWitness :=
  (validCode_iff_checked _).2 (by decide +kernel)

theorem lowerBound : ∃ c : List Word, ValidCode c ∧ c.length = 35 :=
  ⟨publishedWitness, publishedWitness_valid, rfl⟩

end EditCode
