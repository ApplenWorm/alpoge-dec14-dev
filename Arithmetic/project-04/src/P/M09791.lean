import P.M33989
import P.M91111
set_option autoImplicit false

namespace w258468.w046367.W
open w258468.W (w488775 E)
theorem w274692 {b c : ℕ → ℕ} {p q σ : ℕ} (w246440 : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : w488775 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  w488775.mul (w488775.mono w246440 (by omega)) (w488775.pow (w488775.v639272 (w488775.v987712 (cc _) (w488775.v639272 (w488775.add w246440 w488775.v570375)))) w488775.v570375)
theorem v748064 (cmp : w258468.W.w720146) (rel : w258468.W.w243048) (w853816 : w258468.w273120) (w608327 : w258468.w563189) : w258468.W.w538605 := by
  obtain ⟨b, w246440, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => w488775.mono (w274692 (w246440 σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => w078525.w175322 w853816 w608327 le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end w258468.w046367.W
