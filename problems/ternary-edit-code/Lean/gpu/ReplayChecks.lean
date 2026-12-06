import EditCode.GPUReplay

namespace GPUReplay.Validation

open EditCode.GPU

/-- J058 has no four-word catalogue entry whose least middle word is 49.
    Picking a candidate in cell 1 therefore leaves cell 0 empty. -/
theorem accepts_and_rejects :
    check 58 1 0 1 ⟨#[9]⟩ = true ∧
    check 58 1 0 1 ⟨#[]⟩ = false ∧
    check 58 1 0 1 ⟨#[9,9]⟩ = false ∧
    check 58 1 0 1 ⟨#[10]⟩ = false ∧
    check 57 0 0 19356 ⟨#[]⟩ = false ∧
    ¬ (limit 58 0 ≤ 0) := by native_decide

end GPUReplay.Validation
