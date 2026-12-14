module
public import P.M38663

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module Height

theorem w000465 (h₁ : w832918) (h₂ : w887094)
    (h₃ : w458889) (h₄ : w932106) (h₅ : w316339)
    (h₆ : w821834) : w633139 := by
  intro D d
  choose C₆ w664067 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', w734074, hfin, w237745, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have w788602 : K ≤ L' := hKL.trans w734074
  obtain ⟨T, hT, w555678⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion w788602).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' w788602 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have w541066 : 0 < finrank ℚ K := Module.finrank_pos
  have w750715 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ w541066
    exact h1.trans (w237745.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw w713276 hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, w713276⟩
    have w651042 : v ∉ S := fun w573381 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ w573381, rfl⟩)
    have w674706 : v ∉ T := fun w573381 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ w573381, rfl⟩)
    have w889214 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => w674706 (hT v h)
    exact h₃ K L' w788602 hstab v (hfix v (hS v w651042 w889214))
  have key := w664067 (finrank ℚ K) K L' rfl w750715 ((S ∪ T).image (·.asIdeal)) hunr
  have w222481 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have w211822 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion w734074).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast w541066
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w222481.trans w211822) (by positivity)
  have w683248 : w235342 K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [w235342]
    field_simp
    ring
  linarith

theorem w070811 (hT : w566884) (hA : w179351)
    (hB : w633139) : w276027 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, w137398⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have w376869 : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM w376869 d
  obtain ⟨w450218, hCB⟩ := hB D d
  choose w825489 w364377 using w137398 M hM h1
  refine ⟨D, (8 * g + ε) * w450218 + ∑ k ∈ Finset.range (D + 1), |w825489 k|, ?_⟩
  intro K _ X S σ U t u hK hX w926297 w354342
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, w114902, hfac, w660186⟩ := hD K X S σ U t u hK hX w926297 w354342
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, w114902, hfac, ?_⟩
  have hθ := w364377 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK w114902 S w660186
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w313712 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w839977 : w825489 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |w825489 k| := by
    have a : w825489 (finrank ℚ L) / finrank ℚ L ≤ |w825489 (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |w825489 (finrank ℚ L)| / finrank ℚ L ≤ |w825489 (finrank ℚ L)| := div_le_self (abs_nonneg _) w313712
    have c : |w825489 (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |w825489 k| :=
      Finset.single_le_sum (f := fun k => |w825489 k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le w114902))
    linarith
  have w112245 : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have w425588 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + w825489 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc w112245
  nlinarith

theorem w435856 (hT : w566884) (hA : w179351)
    (h₁ : w832918) (h₂ : w887094) (h₃ : w458889)
    (h₄ : w932106) (h₅ : w316339) (h₆ : w821834) :
    w276027 :=
  w070811 hT hA (w000465 h₁ h₂ h₃ h₄ h₅ h₆)

end w439130.w611278
