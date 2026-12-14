module
public import P.M96904

@[expose] public section

namespace w439130.w859866
open Polynomial

private theorem w706412 {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem w943448 : w952626 := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, w706412 hl hcop, hsq⟩

end w439130.w859866
