module

public import P.M78359

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def w881019 :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma w118879 (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (w881019 w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [w881019, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma w763258 {f : LaurentSeries K}
    (hf : f ∈ (w881019 w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma w983497 {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (w881019 w g)⁻¹ ∈ (w881019 w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma w675744 (w911673 : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, w911673] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma w388986 (j₀ : ℤ) (w911673 : w.valuation K (6 : K) = 1) :
    (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (w881019 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = w881019 w X := by
    simp [w881019, HahnSeries.ofPowerSeries_X]
  have hc := w675744 w w911673
  by_cases hj : j₀ = 1728
  · have hΔ : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        w881019 w (1259712 * (1 - X ^ 2)) := by
      simp only [w362772, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine w983497 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        w881019 w (1259712 * (X ^ 3 - 1)) := by
      simp only [w362772, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine w983497 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma w586350 (j₀ : ℤ) :
    (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (w881019 w).range ∧
    (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (w881019 w).range ∧
    (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (w881019 w).range ∧
    (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (w881019 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (w881019 w).range :=
    ⟨X, by simp [w881019, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (w881019 w).range := by
    unfold w362772; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (w881019 w).range := by
    unfold w362772; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold w362772; split_ifs <;> rfl
  have h₂ : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold w362772; split_ifs <;> rfl
  have h₃ : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold w362772; split_ifs <;> rfl
  have hb₂ :
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (w881019 w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have w207071 :
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (w881019 w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have w788767 :
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (w881019 w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, w207071, w788767⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) w207071)

end Integral

theorem w853603 : w492624 := by
  classical
  intro K _ _ w j₀ p T _ _ w911673 hx
  have w619349 := w388986 w j₀ w911673
  obtain ⟨hc₄, hb₂, w207071, w788767⟩ := w586350 w j₀
  generalize w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (w881019 w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact w118879 w y hyw
  apply w763258
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (w881019 w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) w207071
  have hP : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0) ∈ (w881019 w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold w526547
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) w207071) this)) w788767
  rw [w213862, w546650, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem w619349 _))) w619349

end w387988
