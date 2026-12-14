import P.M82975
import P.M76942

noncomputable section

open MvPolynomial NumberField Module

namespace w341306

theorem w687561 : w689779 → w207321 := fun st n d r d3 => by
  obtain ⟨S, s1, s2, w624511⟩ := w784715.v738330 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : w276638 n d → F), finrank ℚ F = r → 0 < N →
    w085875 N (w596710 y) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 → w987038 c N (w596710 y)) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 r⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun K _ _ e N F w314287 hF g => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : w276638 n d → K, w596710 y = F := ⟨_, w784715.v489398 hF⟩
  obtain ⟨q, m, a, a'⟩ := w624511 K y
  obtain ⟨L, _, _, _, γ, l, z⟩ := hc q m K N y e w314287 g a a'
  have le := b ⟨q, m, rfl⟩
  have t : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 w314287) (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w := mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg
  exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => ⟨(z α).1.imp fun _ h => ⟨h.1, h.2.1.trans w, h.2.2⟩, fun ι => ((z α).2 ι).trans w⟩⟩

end w341306
