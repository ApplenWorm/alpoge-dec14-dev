import P.M45830
import P.M17239
import P.M33800

noncomputable section
namespace w439130.w660845
open NumberField Polynomial w357961
open D (w040448)
open v896959 (w168457)

section
variable {F : Type} [Field F] [NumberField F]

theorem w287862 (hS : w087107) (hR : w210951) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {w452882 : (𝓞 F)[X][X]}
    (hG : v088177 a N w452882) {Λ : ℝ} (hΛ : w488775 w452882 Λ) (w218144 : (N : ℝ) ≤ Λ) (w713276 : w225675 (up w452882) (derivative (up w452882)) ≠ 0)
    {t : F} (ht : (w225675 (up w452882) (derivative (up w452882))).eval t = 0) :
    w351061.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + v929462 a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans w218144
  have w428092 : (w225675 w452882 (derivative w452882)).map (algebraMap (𝓞 F) F) = w225675 (up w452882) (derivative (up w452882)) := by
    rw [derivative_map]
    exact D.w662468 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative w452882).coeff i = w452882.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : w488775 (derivative w452882) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.w137405 ((w452882.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.w713205 (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold w168457 at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := w452882) (by rw [hG.deg]; omega)]
      simp [w168457, house, h0]
  obtain ⟨w795580, w240261⟩ := hS a N F w452882 (derivative w452882) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => w713276 (by rw [← w428092, h, Polynomial.map_zero])) w795580 w240261 (by rw [w428092]; exact ht)

end

theorem w028157 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (w110546 : 1 ≤ d) :
    v929462 a N 1 ≤ v929462 a N d ∧ 0 ≤ v929462 a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ v929462 a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ v929462 a N d ∧ 120 * (d : ℝ) ≤ v929462 a N d ∧ (N : ℝ) ≤ v929462 a N d ∧
      (w169090 a N : ℝ) + 1 ≤ v929462 a N d ^ 2 ∧ v929462 a N d ≤ (w040448 (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ v929462 a N d := by
  obtain ⟨-, k₂, -, k₄, w405401, -, w465851, w451063⟩ := w186925 ha hN w110546
  have hBc : v929462 a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold v929462; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : v929462 a N 1 ≤ v929462 a N d := by
    unfold v929462; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ v929462 a N 1 := by unfold v929462; positivity
  have w536209 : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ v929462 a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold v929462
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have w109975 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ v929462 a N d := by
    refine le_trans ?_ hB1
    unfold v929462
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have w259668 : 120 * (d : ℝ) ≤ v929462 a N d := by rw [hBc]; exact_mod_cast w451063
  have hBN : (N : ℝ) ≤ v929462 a N d := by rw [hBc]; exact_mod_cast w465851
  have w482950 : (w169090 a N : ℝ) + 1 ≤ v929462 a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have w421561 : v929462 a N d ≤ (w040448 (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have w522160 : 20 * ((max a d : ℕ) : ℝ) ≤ v929462 a N d := by rw [hBc]; exact_mod_cast w405401
  exact ⟨hB1, hB0, w536209, w109975, w259668, hBN, w482950, w421561, w522160⟩

end w439130.w660845
