module
public import P.M58766

@[expose] public section

namespace w387988.w007212

open w387988.w304991 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w106115 (A B : ℤ) : (w923474 A B).c₄ = -48 * A := by
  simp [w923474, c₄, b₂, b₄]
  ring

private lemma w853354 (A B : ℤ) : (w923474 A B).c₆ = -864 * B := by
  simp [w923474, c₆, b₂, b₄, b₆]
  ring

private lemma w941141 (A B : ℤ) : (w923474 A B).Δ = -16 * w160820 A B := by
  simp [w923474, w160820, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma w621264 (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma w301177 {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma w684113 {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma w533872 {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma w025515 {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : w990196 W ((w923474 A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * w160820 A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, w106115] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, w853354] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, w941141] at h
    simpa using h.symm

private lemma w790754 (w914813 : w537325) (hp : 5 ≤ p) {A B : ℤ}
    (w418967 : w448887 p A B) (hD : w160820 A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : w594332} (hW : w990196 W ((w923474 A B).baseChange ℚ_[p]))
    (hκ : w727919 W κ) : w059455 p A B + κ.w514445 = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, w857313, hΔ⟩ := w025515 hW
  have w826227 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have w734048 : ‖(48 : ℚ_[p])‖ = 1 := by simpa using w621264 hp 4 1
  have w398260 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using w621264 hp 5 3
  have w381908 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using w621264 hp 4 0
  have w320309 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, w734048]
  have w347635 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [w857313, w398260]
  have w875529 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(w160820 A B : ℚ_[p])‖ := by simp [hΔ, w381908]
  obtain ⟨-, h₀, h₁, h₂⟩ := w914813 p hp W κ w826227 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := w301177 hlt
    refine absurd ⟨w684113 ?_, w684113 ?_⟩ (w914813 p hp W κ w826227 hκ).1
    · rw [w320309]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [w875529]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have w874692 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ w160820 A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, w875529, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have w535543 : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, w320309, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [w059455, h₅, ↓reduceIte]
    split_ifs with w238492 w626069
    · exact h₂ (w874692.2 w238492) (w535543.2 w626069)
    · exact h₁ (w874692.2 w238492) (mt w535543.1 w626069)
    · exact (zero_add _).trans (h₀ (mt w874692.1 w238492))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      w301177 (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (w418967 ⟨w533872 (hbound (PadicInt.norm_le_one W.c₄) w320309),
      w533872 (hbound (PadicInt.norm_le_one W.c₆) w347635)⟩).elim

theorem w807796 : w316207 := by
  intro w637603 w914813 p hp w729210 A B w418967 hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : w594332} :=
    w790754 (W := W) (κ := κ) w914813 w729210 w418967 hD
  have hE : ((w923474 A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, w941141]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := w637603 p _ hE
  have hmem : w059455 p A B ∈ w125112 ((w923474 A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [w943603, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end w387988.w007212
