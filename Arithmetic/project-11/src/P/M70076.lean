import P.M66903
import P.M53384
import P.M09220
import P.M01971
import P.M63063
import P.M85033
import P.M01614
import P.M00305

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K]

private def w913974 {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((w458789 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def w223528 {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (w387038 K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (w650267 (2 * δ * m * (M.g.natDegree - j)) (w913974 M A n j))

section w817985
variable {δ m n : ℕ} {Λ L : ℝ} (M : v827334 K δ Λ) (A : (𝓞 K)[X][X])

private theorem w814554 (i : ℕ) :
    (w223528 M A m n).coeff i = if i ≤ M.g.natDegree then
      w650267 (2 * δ * m * (M.g.natDegree - i)) (w913974 M A n i) else 0 := by
  simp [w223528, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem w824310 : w913974 M A n M.g.natDegree = 1 := by
  have h := (w509529 M.g A M.monic).coeff_natDegree
  rw [w389784] at h
  simp [w913974, h]

private theorem w977967 (hA : v686540 A m L) (j : ℕ) :
    (w913974 M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (w382206 M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem w726701 (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem w857749 (hA : v686540 A m L) :
    w042895 (2 * δ * m) M.g.natDegree (w223528 M A m n) := by
  have w133564 : (w223528 M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [w814554, w824310, w650267, h1]
  have hle : (w223528 M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [w814554, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle w133564,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [w133564]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [w814554, hi, ↓reduceIte]
  refine w566088 ((w977967 M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem w680335 {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : v080867 φ t y M.g = 0)
    (hd : v080867 φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((w458789 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (w223528 M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (v080867 φ t y A / v080867 φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have w378460 : v080867 φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [v080867, eval₂_map]
  have hc : ∀ j, ((w458789 M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      v080867 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (w913974 M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← w378460]
    rfl
  have hch := w718270 M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, w389784] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [w223528, eval₂_finsetSum]
  simp only [eval₂_monomial, w831372]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have w525050 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : v080867 φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      v080867 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (v080867 φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel w525050]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem w574652 {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have w146387 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m +
        24 * δ + 15 := by positivity
    linarith
  have w922309 : δ + 1 ≤ X := by rw [hX]; linarith
  have w555566 : 0 ≤ X ^ 3 := by positivity
  have w284504 : 4 ≤ X ^ 2 := by nlinarith
  have w888333 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have w394813 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have w416294 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem w256202 (M : v827334 K δ Λ) (A : (𝓞 K)[X][X]) (hA : v686540 A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((w458789 M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    v152075 (w223528 M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have w692944 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have w777573 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at w777573
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (w777573.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have w122429 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have w220495 : ∀ j k, w351061.ht ((w913974 M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (w558944 (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => w850189 M A hA j k) (fun k => (w777573.2 k).trans hℓ) k).trans ?_
    have hp : (((w458789 M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (w382206 M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (w726701 M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) w692944)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast w777573.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have w159769 : Real.log ((((w458789 M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((w458789 M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have w493342 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have w881253 : 0 ≤ Real.log ((((w458789 M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((w458789 M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := w857749 (n := n) M A hA
  have hsub : (w223528 M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : v152075 (w223528 M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (w913974 M A n j).support, w351061.ht ((w913974 M A n j).coeff k) := by
    rw [v152075, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [v088786]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [w814554, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        w082326]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            w220495 j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((w913974 M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (w977967 M A hA j).trans (w726701 M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := w574652 (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end w817985

theorem w146727 : w154517 := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => w653402 M i C y A n hgen hint j
  have hd : v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have w713276 : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, w713276, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [v080867] using h
  refine ⟨w223528 M A m n, hgen.2.2 ▸ w857749 M A hA, w256202 M A hA hnm hdvd,
    w680335 M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : v080867 (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have w777573 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at w777573
    refine w566735 M.ne_zero w777573.2 ?_
    simpa [v080867, eval_map] using hz
  · exact Or.inr ⟨_, w680335 M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end w403962.w578840
