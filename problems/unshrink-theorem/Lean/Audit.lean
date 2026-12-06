import Nine

#check Nine.partition_nine
#check Nine.threshold_iff
#check Nine.path_threshold_iff
#check Nine.legal_threshold_iff
#check Nine.unshrink_theorem
#print axioms Nine.checkLayer_sound
#print axioms Nine.universal_of_core
#print axioms Nine.not_partition_77
#print axioms Nine.verified_cores
#print axioms Nine.partition_nine
#print axioms Nine.threshold_iff
#print axioms Nine.burnsIn_iff_rounds
#print axioms Nine.path_threshold_iff
#print axioms Nine.legallyBurnableBy_iff
#print axioms Nine.legal_threshold_iff
#print axioms Nine.unshrink_theorem

-- The smallest nonempty layer cannot pass with all of its rows removed.
example : Nine.checkLayer 27 "" = false := by native_decide
