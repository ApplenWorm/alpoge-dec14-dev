module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma w261678 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : w737083 v W) (h : v.valuation F W.Δ = 1) : w029572 v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [w601363, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma w609285 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ w601363 v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [w601363, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma w248899 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : w737083 v W) :
    {n : ℕ | ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [w609285 hΔ]
  omega

theorem w504860 : w620230 := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [v405730, w261678 hint h]
  by_cases hm : w029572 v W = 0
  · simp [v405730, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, w870431⟩ : w029572 v W ∈
      {n : ℕ | ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1)} :=
    Nat.sInf_mem (w248899 hΔ hint)
  have hc₄ : ¬ w601363 v (C • W).c₄ 1 := by
    intro w157548
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have w695307 : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [w601363, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at w157548
    rw [variableChange_Δ, w609285 (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) w695307, WithZero.log_pow] at w870431
    have hle : w029572 v W ≤ w029572 v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [w609285 hΔ]
        simp only [nsmul_eq_mul] at w157548 w870431
        omega⟩
    omega
  have hex : ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) ∧ ¬ w601363 v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, w870431, hc₄⟩
  simp [v405730, hm, hex]

end w387988.w593100
