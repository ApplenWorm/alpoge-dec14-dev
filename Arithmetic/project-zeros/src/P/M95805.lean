module

public import P.M48366
public import P.M35778
public import P.M18009
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

theorem w442503 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, w841544 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.w514595 sc Q a) → Nonempty (w.w514595 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.w514595 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : w551197 w sc q' (fun m μ => min (a m μ) θ), w464626 ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.w514595 sc Q₂ a) → Nonempty (w.w514595 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ w046715 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), w464626 w046715) →
    Nonempty (w.w514595 sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.w514595 sc q a) (J' : w.w514595 sc q fun m μ => a m μ - θ),
    w623087 (w145985 θ J.tow223076.tow889322) J'.tow223076.tow889322 (v670591 sc 4) := by
  obtain ⟨c, hc⟩ := w976988
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ w869645 w112085 w812727 w495434 hcell Q₂ _ hQ₂ w435889 w852500 w675204 w400296 w417601 w630142 J J'
  have w679150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w857782 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.w487912])
    have w071167 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right w190203.le w857782) hQ
    exact le_trans (Real.log_le_log w190203 w071167) w869645
  obtain ⟨ζ, w664954, hζ⟩ := w985539 hT w679150 J
  obtain ⟨w791017, w582485, w446229⟩ := w985539 hT w679150 J'
  obtain ⟨w473444⟩ := w630142
  obtain ⟨w154145, -, w543378⟩ := w985539 hT w679150 w473444
  have h := hc hT hθ hdvd hq hQ w869645 w112085 w812727 w495434 hcell hQ₂ w435889 w852500 w675204 w400296 w417601 hζ w543378 w446229
  rw [w664954, w582485] at h
  exact h

end w920300.w648824
