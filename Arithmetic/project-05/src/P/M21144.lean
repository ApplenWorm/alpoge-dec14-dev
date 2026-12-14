import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959

namespace w096725
variable {F : Type} [Field F]

theorem w486902 (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((w009707 G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [w009707, eval_eq']
  simp [Fin.prod_univ_two]

theorem w144783 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem w797177 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := w144783 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := w144783 hG hm
      have h2 := w144783 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem w803720 {c : 𝓞 F} {B : ℝ} (h : w168457 c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [w168457, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem w664502 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, w168457 (G.coeff i) ≤ B) :
    house ((w009707 G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have w755455 : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have w167360 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have w220495 : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← w096725.w144783 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (w803720 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) w755455 _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) w167360 _)
  rw [w486902]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ w220495) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast w797177 hG

theorem w064905 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (w168457 x) (w168457 y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end w096725

open w096725 in
theorem w235436 : w096725 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have w619423 : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((w009707 G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le w619423 (w664502 x y hG hB)
  have w463900 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at w463900
  have w780477 : (q : ℝ) * Real.log M ≤ q * max (w168457 x) (w168457 y) :=
    mul_le_mul_of_nonneg_left (w064905 x y) (Nat.cast_nonneg q)
  have w573381 : w168457 (w009707 G x y) = Real.log (max 1 (house ((w009707 G x y : 𝓞 F) : F))) := rfl
  linarith
end w439130.w000119
