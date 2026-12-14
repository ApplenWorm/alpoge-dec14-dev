module
public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain MvPolynomial

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem w748121 (h₀ : w025282) (h₁ : w772838)
    (h₂ : w590311) (h₃ : w815007) (h₄ : w433135) (m : w219925 L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.w229363).Finite)
    (w107972 : ∀ w, m.w229363 w ≠ ⊤ ∧ m.w229363 w ≠ ⊥) (hreg : m.v703907) :
    (m.smul c hc).w309385 = m.w309385 := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((w316878 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.w229363 w = ((m.w229363 w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (w107972 w).1 (w107972 w).2).symm
  have hF' : ∀ w, (m.smul c hc).w229363 w = (((m.w229363 w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have w560115 : (Function.support fun w => (m.w229363 w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have w980172 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have w488086 : (m.smul c hc).v703907 := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have w861466 : (Function.support (m.smul c hc).w229363).Finite := by
    refine (w560115.union w980172).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have w483853 : ∀ w, (m.smul c hc).w229363 w ≠ ⊤ ∧ (m.smul c hc).w229363 w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).w229363 w).toReal = (m.w229363 w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have w075085 : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).w484065 s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.w484065 s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.w484065 s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ w488086 w861466 w483853, h₀ g L K m hreg hfin w107972, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib w560115 w980172, hsa, Finset.sum_congr rfl fun s _ => w075085 s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end w219925

theorem w863189 (h : w101391) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
      w099430 L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold w099430
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem w926476 (h₅ : w185952) (h₆ : w896480)
    (h₇ : w288396) (h₈ : w079208) (m m' : w219925 L K g)
    (w789555 : m.w379608 m') : m.w309385 = m'.w309385 := by
  have hfin : ∀ w, m.w229363 w = m'.w229363 w := by
    intro w
    unfold w219925.w229363 w219925.w588572
    simp only [h₅ g L K m m' w789555]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', w633072⟩ := h₆ g L K m m'
  have hn : n.w379608 n' := by
    have e₁ : m.v489398 = n.v489398 := by simp only [w219925.v489398, hf, hx]
    have e₂ : m'.v489398 = n'.v489398 := by simp only [w219925.v489398, hf', hx']
    unfold w219925.w379608
    rw [← e₁, ← e₂]
    exact w789555
  have w075085 : ∀ s, m.w484065 s = m'.w484065 s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' w633072 hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold w309385 w219925.w548492
  simp only [hfin, w075085]

end w219925

theorem w355435 (h₁ : w581263) (h₂ : w470412)
    (h₃ : w539907) (h₄ : w744743)
    (h₅ : w139841) : w962904 :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem w084990 (hP : w101391) (hR : w962904) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
        w046480 i (w667951 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
          w099430 L i τ M F ρ ∧ ∃ m : w219925 L (w508860 hM ρ) g, m.v703907 := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := w863189 hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end w219925

theorem w902240 (h₁ : w195410) (h₂ : w632990) :
    w389665 :=
  h₂ h₁

end w439130.w611278
