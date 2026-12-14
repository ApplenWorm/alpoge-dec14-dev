module
public import P.M48503
public import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
open NumberField Module MvPolynomial IsDedekindDomain

private lemma w368828 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).le_iff_le

private lemma w332655 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w n ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one _ _ n

private lemma w815677 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {R : ℕ} (hR : 0 < R)
    (hw : w R < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w R) := by
  have hx : (R : 𝓞 F) ≠ 0 := by exact_mod_cast hR.ne'
  have key := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  have hcast : ((R : 𝓞 F) : F) = (R : F) := by simp
  rw [hcast] at key
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
    by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm _).le
  have hm : multiplicity w.maximalIdeal.asIdeal (Ideal.span {(R : 𝓞 F)}) ≠ 0 := by
    intro hm
    rw [hm, pow_zero, mul_one] at key
    exact hw.ne key
  rw [← Real.log_inv, ← eq_inv_of_mul_eq_one_right key]
  exact Real.log_le_log (by linarith) (le_self_pow₀ hN hm)

private lemma w245201 {F : Type} [Field F] [NumberField F] {R : ℕ} (hR : 0 < R)
    (hB : (Function.mulSupport fun w : FinitePlace F => w R).Finite) :
    ∑ w ∈ hB.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ finrank ℚ F * Real.log R := by
  have hR' : (R : F) ≠ 0 := by exact_mod_cast hR.ne'
  have hpos : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.mpr hR'
  have hlt : ∀ w ∈ hB.toFinset, w (R : F) < 1 := fun w hw =>
    lt_of_le_of_ne (w332655 w R) (by simpa using hw)
  calc _ ≤ ∑ w ∈ hB.toFinset, -Real.log (w R) :=
        Finset.sum_le_sum fun w hw => w815677 w hR (hlt w hw)
    _ = -Real.log (∏ w ∈ hB.toFinset, w R) := by
        rw [Real.log_prod (fun w _ => (hpos w).ne'), Finset.sum_neg_distrib]
    _ = -Real.log (∏ᶠ w : FinitePlace F, w R) := by rw [finprod_eq_prod _ hB]
    _ = finrank ℚ F * Real.log R := by
        rw [FinitePlace.prod_eq_inv_abs_norm hR', ← map_natCast (algebraMap ℚ F) R, Algebra.norm_algebraMap]
        push_cast
        rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
        ring

theorem w455671 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (w884877 : z o ≠ 0) (R : ℕ) (hR : 0 < R) :
    ∃ T : Finset (FinitePlace F), (∀ v ∉ T, v R = 1 ∧ w142145 ω.Λ v fun l => z l / z o) ∧
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ω.w166049 z + finrank ℚ F * Real.log R := by
  classical
  have hR' : (R : F) ≠ 0 := by exact_mod_cast hR.ne'
  have hB : (Function.mulSupport fun w : FinitePlace F => w R).Finite := FinitePlace.hasFiniteMulSupport hR'
  have hA : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ →
      ∃ j, w.maximalIdeal.valuation F (z o') < w.maximalIdeal.valuation F (z j)}.Finite := by
    refine (Set.finite_iUnion fun j => (show {w : FinitePlace F | z j ≠ 0 ∧ w (z j) ≠ 1}.Finite from ?_)).subset ?_
    · by_cases hj : z j = 0
      · simp [hj]
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => hw.2
    · intro w hw
      obtain ⟨j, hj⟩ := hw o ho
      have hlt : w (z o) < w (z j) := by
        rw [lt_iff_not_ge, w368828, not_le]
        exact hj
      have hpos : 0 < w (z o) := FinitePlace.pos_iff.mpr w884877
      have w004750 : z j ≠ 0 := FinitePlace.pos_iff.mp (hpos.trans hlt)
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      by_cases h1 : w (z o) = 1
      · exact ⟨j, w004750, (h1 ▸ hlt).ne'⟩
      · exact ⟨o, w884877, h1⟩
  refine ⟨hA.toFinset ∪ hB.toFinset, fun w hw => ?_, ?_⟩
  · simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Function.mem_mulSupport, not_or,
      not_not] at hw
    obtain ⟨w056385, hwB⟩ := hw
    refine ⟨hwB, ?_⟩
    simp only [not_forall, not_exists, not_lt] at w056385
    obtain ⟨o', ho', hle⟩ := w056385
    have hle' : ∀ j, w (z j) ≤ w (z o') := fun j => (w368828 w _ _).mpr (hle j)
    have w566698 : z o' ≠ 0 := by
      intro h
      have := hle' o
      rw [h, map_zero] at this
      exact (FinitePlace.pos_iff.mpr w884877).not_ge this
    refine ⟨o', ho', div_ne_zero w566698 w884877, fun l => ?_⟩
    rw [map_div₀, map_div₀]
    exact div_le_div_of_nonneg_right (hle' l) (apply_nonneg w _)
  · have hsum : ∑ w ∈ hA.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = ω.w166049 z := by
      rw [w473788.w166049, ← finsum_mem_eq_finite_toFinset_sum _ hA]
      exact finsum_mem_eq_of_bijOn (fun w => w.maximalIdeal)
        ⟨fun w hw => hw, FinitePlace.maximalIdeal_injective.injOn,
          fun v w573381 => ⟨FinitePlace.mk v, by simp only [Set.mem_setOf_eq, FinitePlace.maximalIdeal_mk]; exact w573381,
            FinitePlace.maximalIdeal_mk v⟩⟩ fun w _ => rfl
    have hnn := Finset.sum_nonneg (s := hA.toFinset ∩ hB.toFinset)
      (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      fun _ _ => Real.log_natCast_nonneg _
    have hui := Finset.sum_union_inter (s₁ := hA.toFinset) (s₂ := hB.toFinset)
      (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    have hBs := w245201 hR hB
    linarith

end w387988.w430892.w842550
