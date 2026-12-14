module
public import P.M17432
public import P.M44405

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem w791913 (w282145 : w101740) {K : Type} [Field K] [NumberField K]
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * w484341 (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ w484341 (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, w698702 q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases w961547 : p < 1000
  · exact Or.inl (w002515 _ _ h p hd hD hh hp2 w961547)
  replace w961547 := not_lt.mp w961547
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases w534919 w282145 x hx h hh hsum p with
    w386718 | ⟨l, q, hl, w356582, w159769, w225285, w894817, w516914, hunit⟩
  · rw [← hcast] at w386718
    left
    apply w948392 _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at w894817
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply w948392 _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨w961547, l, q, hl, w356582, w159769, w225285, w894817, h3, w516914, hunit⟩

end w387988
