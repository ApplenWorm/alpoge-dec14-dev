module
public import P.M01398
public import P.M35681

@[expose] public section

namespace w387988

open w351061 NumberField Real Module

noncomputable def w004028 (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈w085345 d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def w319745 : Prop :=
  w830090 → w731494 → ∀ A : ℕ → ℕ,
    (∀ d, w588642 d (1 / 100) (A d)) →
    w716228 (w004028 A) ∧ w856922 (w004028 A 1 1)

theorem w376257 {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : w588642 (finrank ℚ F) ε A) :
    w897408 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem w818445 : w319745 := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      w182528 W → p.Prime → w004028 A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → w728100 W p := by
    intro F _ _ W p hΔ w624850 hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have w739633 : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp w739633 hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (w376257 (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (w624850 σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ w624850 hp hB hD => key F W p hΔ w624850 hp hB hD, ?_⟩
  intro W p hΔ w624850 hp hB
  refine key ℚ W p hΔ w624850 hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end w387988
