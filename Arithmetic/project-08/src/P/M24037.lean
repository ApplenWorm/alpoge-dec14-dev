module
public import P.M95529

@[expose] public section

noncomputable section
namespace w387988.w897473.w861345
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem w297782.v119009
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (w159613 : w297782 k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + w725331 k t (ω l) ≤ D := by
  classical
  have w846707 := w950542 ht
  have hω := w159613.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => w725331 k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, w725331 k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, w357003⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have w180663 : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [w357003]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have w696391 : D < M := lt_of_lt_of_le hcon (hM l w180663)
  obtain ⟨l1, w763696, w800208⟩ := exists_mem_eq_sup T ⟨l, w180663⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have w102504 : l1 ∈ S := mem_filter.2 ⟨w763696, (w357003.trans w800208).symm⟩
  obtain ⟨w702372, w427329, w733834⟩ := S.exists_max_image d ⟨l1, w102504⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine w521881 w846707 (hω.integral l) ?_
    rw [hdl]
    by_cases w604852 : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l w604852
      have w795422 : r l = (c l).eraseLead := by
        simp only [r, w604852, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [w795422]
        omega
      · exact absurd (w795422.trans h0) hr0
    · have hrc : r l = c l := by simp [r, w604852]
      by_cases w005232 : c l = 0
      · exact absurd (hrc.trans w005232) hr0
      have w965919 : l ∈ T := mem_filter.2 ⟨mem_univ l, w005232⟩
      have w713276 : (c l).natDegree + d l ≠ M := fun he => w604852 (mem_filter.2 ⟨w965919, he⟩)
      have := hM l w965919
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases w604852 : l ∈ S
    · simp only [r, w604852, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, w604852]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := w282722 h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have w112245 : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [w112245]
    exact h1.sub h2
  have w262404 : lc w702372 ≠ 0 := leadingCoeff_ne_zero.2 (hS w702372 w427329).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc w702372) * X ^ (d w702372 - d l) else 0
  let e : K := algebraMap k K 1 * ω w702372 + ∑ l ∈ univ.erase w702372, aeval t (q l) * ω l
  have w399353 : w600341 k t (Function.update ω w702372 e) := hω.v667196 w702372 one_ne_zero q
  have w701594 : d w702372 ≤ M := by
    have := (hS w702372 w427329).2
    omega
  have hM1 : 1 ≤ M := by omega
  have w963282 : algebraMap k K (lc w702372) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 w262404
  have he : e * (algebraMap k K (lc w702372) * t ^ (M - d w702372)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ w702372)]
    simp only [w427329, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases w604852 : l ∈ S
      · have hle : d l ≤ d w702372 := w733834 l w604852
        simp only [q, w604852, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d w702372 - d l) + (M - d w702372) by omega, pow_add]
        field_simp
      · simp [q, w604852]
  have w036682 : e * t * t⁻¹ ^ d w702372 = algebraMap k K (lc w702372)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d w702372 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d w702372 = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ w846707, one_pow]
    have w462571 : t * t⁻¹ ^ d w702372 = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d w702372 = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d w702372 := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d w702372 * t⁻¹ ^ d w702372) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, w462571]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d w702372) := by
    rw [w036682]
    exact (w716145 (Subalgebra.algebraMap_mem _ _)).mul hg
  have w703266 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using w399353.integral w702372
  have he0 : e ≠ 0 := by
    simpa using (w399353.v548843 hcard).ne_zero w702372
  rcases Nat.eq_zero_or_pos (d w702372) with h0 | hpos
  · apply he0
    refine w201417 hK ht w703266 ?_
    simpa [h0] using hint
  · have hle : w725331 k t e ≤ d w702372 - 1 := by
      apply w590650
      obtain ⟨j, hj⟩ : ∃ j, d w702372 = j + 1 := ⟨d w702372 - 1, by omega⟩
      have w977828 : e * t * t⁻¹ ^ d w702372 = e * t⁻¹ ^ (d w702372 - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← w977828]
      exact hint
    have hsum := w159613.2 _ w399353
    simp only [hdl] at hsum
    have w500772 : ∑ l, w725331 k t (Function.update ω w702372 e l) + d w702372 =
        ∑ l, d l + w725331 k t e := by
      rw [← add_sum_erase _ _ (mem_univ w702372), ← add_sum_erase _ _ (mem_univ w702372)]
      have w220781 : ∑ x ∈ univ.erase w702372, w725331 k t (Function.update ω w702372 e x) =
          ∑ x ∈ univ.erase w702372, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [w220781, Function.update_self]
      omega
    omega

end w387988.w897473.w861345
