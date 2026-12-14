module
public import P.M44073

public section

namespace w387988

open IsDedekindDomain NumberField WithZero WeierstrassCurve

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem w431697 (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private theorem w654913 {a b : F} (ha : v.valuation F a ≤ 1)
    (hb : v.valuation F b ≤ 1) : v.valuation F (-16 * (4 * a ^ 3 + 27 * b ^ 2)) ≤ 1 := by
  have hn (n : ℕ) : (n : F) ∈ (v.valuation F).integer :=
    (Valuation.mem_integer_iff _ _).2 (w431697 v n)
  have w306891 : (16 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 16
  have h4 : (4 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 4
  have w353514 : (27 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 27
  have ha' : a ∈ (v.valuation F).integer := (Valuation.mem_integer_iff _ _).2 ha
  have hb' : b ∈ (v.valuation F).integer := (Valuation.mem_integer_iff _ _).2 hb
  exact (Valuation.mem_integer_iff _ _).1 <| Subring.mul_mem _ (Subring.neg_mem _ w306891)
    (Subring.add_mem _ (Subring.mul_mem _ h4 (Subring.pow_mem _ ha' 3))
      (Subring.mul_mem _ w353514 (Subring.pow_mem _ hb' 2)))

private theorem w355936 {ρ c : F} {t : ℕ}
    (hρ : v.valuation F ρ = exp (-(t : ℤ))) {n : ℕ}
    (hc : v.valuation F c ≤ exp (-((n * t : ℕ) : ℤ))) (k : ℕ) :
    v.valuation F (k * c / ρ ^ n) ≤ 1 := by
  rw [div_eq_mul_inv, map_mul, map_mul, map_inv₀, map_pow, hρ, ← exp_nsmul, inv_exp]
  calc v.valuation F k * v.valuation F c * exp (-(n • -(t : ℤ)))
      ≤ 1 * exp (-((n * t : ℕ) : ℤ)) * exp (-(n • -(t : ℤ))) :=
        mul_le_mul' (mul_le_mul' (w431697 v k) hc) le_rfl
    _ = 1 := by rw [one_mul, ← exp_add, exp_eq_one]; push_cast; simp

theorem w806936 : w524914 := by
  intro F _ _ v W W' hΔ hW' w159613 t h4 w911673
  by_contra w608075
  obtain ⟨⟨C, rfl⟩, -⟩ := hW'
  set m := w029572 v W
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have w452736 : π ≠ 0 := by rintro rfl; simp only [map_zero] at hπ; exact exp_ne_zero hπ.symm
  obtain ⟨ρ, w782590⟩ : ∃ ρ : F, ρ = π ^ t := ⟨_, rfl⟩
  have w401770 : ρ ≠ 0 := w782590 ▸ pow_ne_zero _ w452736
  have hρ : v.valuation F ρ = exp (-(t : ℤ)) := by
    rw [w782590, map_pow, hπ, ← exp_nsmul]; congr 1; simp
  have w264636 : (6 : F) ≠ 0 := by norm_num
  have hμ : ρ / 6 ≠ 0 := div_ne_zero w401770 w264636
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := (C • W).exists_variableChange_isShortNF
  let D : VariableChange F := ⟨Units.mk0 (ρ / 6) hμ * C₀.u⁻¹, 0, 0, 0⟩
  have hu : ((D.u⁻¹ : Fˣ) : F) * ((C₀.u⁻¹ : Fˣ) : F) = 6 / ρ := by
    simp only [D, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0]
    field_simp
  have hS : (D • C₀ • C • W).IsShortNF := by
    constructor <;> simp [D, variableChange_a₁, variableChange_a₂, variableChange_a₃]
  have w148024 : (D • C₀ • C • W).c₄ = (6 / ρ) ^ 4 * (C • W).c₄ := by
    rw [variableChange_c₄, variableChange_c₄, ← mul_assoc, ← mul_pow, hu]
  have w833170 : (D • C₀ • C • W).c₆ = (6 / ρ) ^ 6 * (C • W).c₆ := by
    rw [variableChange_c₆, variableChange_c₆, ← mul_assoc, ← mul_pow, hu]
  have w234851 : (D • C₀ • C • W).Δ = (6 / ρ) ^ 12 * (C • W).Δ := by
    rw [variableChange_Δ, variableChange_Δ, ← mul_assoc, ← mul_pow, hu]
  have ha4 : (D • C₀ • C • W).a₄ = -(27 * (C • W).c₄ / ρ ^ 4) := by
    have e := (D • C₀ • C • W).c₄_of_isShortNF
    rw [w148024, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ w401770)] at e
    rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff (pow_ne_zero _ w401770)]
    linear_combination (1 / 48 : F) * e
  have w601993 : (D • C₀ • C • W).a₆ = -(54 * (C • W).c₆ / ρ ^ 6) := by
    have e := (D • C₀ • C • W).c₆_of_isShortNF
    rw [w833170, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ w401770)] at e
    rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff (pow_ne_zero _ w401770)]
    linear_combination (1 / 864 : F) * e
  have w085552 : v.valuation F (D • C₀ • C • W).a₄ ≤ 1 := by
    rw [ha4, Valuation.map_neg]
    exact_mod_cast w355936 v hρ (n := 4) h4 27
  have w626395 : v.valuation F (D • C₀ • C • W).a₆ ≤ 1 := by
    rw [w601993, Valuation.map_neg]
    exact_mod_cast w355936 v hρ (n := 6) w911673 54
  have w121828 : w116968 v W (D • C₀ • C • W) := by
    refine ⟨⟨D * C₀ * C, by rw [mul_smul, mul_smul]⟩, ?_⟩
    simp only [w737083, w601363, CharP.cast_eq_zero, neg_zero, exp_zero]
    exact ⟨by simp, by simp, by simp, w085552, w626395⟩
  have hle (k : ℕ) (hk : ¬ w601363 v (D • C₀ • C • W).Δ (k + 1)) : m ≤ k :=
    Nat.sInf_le ⟨_, w121828, hk⟩
  have hint : v.valuation F (D • C₀ • C • W).Δ ≤ 1 := by
    rw [(D • C₀ • C • W).Δ_of_isShortNF]
    exact w654913 v w085552 w626395
  have w870431 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have w684780 : v.valuation F (C • W).Δ = exp (log (v.valuation F (C • W).Δ)) :=
    (exp_log ((Valuation.ne_zero_iff _).2 w870431)).symm
  have w851861 : v.valuation F 6 = exp (log (v.valuation F 6)) :=
    (exp_log ((Valuation.ne_zero_iff _).2 w264636)).symm
  set L := log (v.valuation F (C • W).Δ)
  set e := log (v.valuation F (6 : F))
  have w107972 : v.valuation F (D • C₀ • C • W).Δ = exp (12 • (e - -(t : ℤ)) + L) := by
    rw [w234851, map_mul, map_pow, map_div₀, hρ, w851861, w684780, ← exp_sub, ← exp_nsmul,
      ← exp_add]
  unfold w601363 at w159613 w608075 hle
  rw [w684780, exp_le_exp] at w159613
  rw [w851861, exp_le_exp] at w608075
  rw [w107972, ← exp_zero, exp_le_exp] at hint
  rw [nsmul_eq_mul] at hint
  have h12 : 12 ≤ m := by push_cast at hint; omega
  have := hle (m - 12) (by
    rw [w107972, exp_le_exp, nsmul_eq_mul]; push_cast [h12]; omega)
  omega

end w387988

end
