import P.M49747

noncomputable section

open NumberField
open scoped LaurentSeries

namespace w439130.w705092.w738162
open w541206 w541206.v476208

theorem w243681 : w382279 := by
  intro w345046 w214339 F E _ _ _ _ g m A v w ι μ η hg hm w473837 w573381 hdisc w618899 hint
  obtain ⟨Ψ, J, y, z, w989930, hchain, w107972, w286148⟩ := w345046 F E g A w.1 ι μ hg w473837 hdisc
  obtain ⟨B, O, hB, w868228, hnorm, w197245, w463900⟩ := w214339 E w
  obtain ⟨-, -, -, -, w072924, w925840, hint'⟩ := w286148
  have w310462 : y ∈ B := (hB y).2 ⟨1, w072924⟩
  have w552476 : z ∈ B := (hB z).2 ⟨1, w925840⟩
  have w237824 : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using w310462)
  have w018459 : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact w310462
    · exact w552476)
  have w662278 : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, w237824 hc, hc0, w018459 hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion w237824).toRingHom (RingHom.id _) rfl hi
  have w800569 : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := w989930 ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have w179758 : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have w494166 : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, w800569, ← w573381 a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, w179758]
      split_ifs
      · exact le_rfl
      · simp
    rw [w868228 _ hCB]
    constructor
    · intro h
      simpa [w179758] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, w179758]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) w494166
  have w254854 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, w989930]
      exact Subfield.subset_closure (w662278 _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have w966650 : Ψ q * J ∈ O := by
    have h := w463900 (Ψ u) (w254854 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have w315855 : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, w989930]
      exact w197245 _ (w662278 _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, w989930]
      exact B.mul_mem (w662278 a) hx
  have w982678 : Ψ η * J ^ m ∈ B := w315855 η w618899.2
  have w445687 : Ψ η * J ^ m ∈ O := by
    by_cases w190203 : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [w190203, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have w008990 : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w190203)
      have w157548 : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 w008990)).2 hle
      rw [ValuationSubring.mem_comap] at w157548
      have w148388 : Ψ q ≠ 0 := (map_ne_zero Ψ).2 w190203
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem w157548 (pow_mem w966650 m)
  have hW := (w868228 _ w982678).1 w445687 0
  rw [(w107972 m η w618899.1).2] at hW
  exact hW

end w439130.w705092.w738162
