import P.M31947
import P.M25649

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

private theorem w324144 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w602543 (K : Type) [Field K] [NumberField K] : 1 ≤ w697787 K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold w697787
  nlinarith

private theorem w797177 {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ w097175 ∈ G.support, ∀ k, w097175 k ≤ δ := fun w097175 hmo k =>
    ((Finsupp.le_degree k w097175).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun w097175 => (w097175 0, w097175 1)) (fun w097175 hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle w097175 hmo 0), Nat.lt_succ_of_le (hle w097175 hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def w124723 {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : w845435.v827334 K δ Λ) : w845435.v827334 K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, w845435.v686540 (K := K) P n Λ → w845435.v686540 P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem w199688 : w700668 := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := w823639 K _ G.support fun w097175 => G.coeff w097175
  set L := ∑ w097175 ∈ G.support, w351061.ht (G.coeff w097175) + 2 * w697787 K with w842274
  have w152520 : 0 ≤ H := (w324144 _).trans (hH 0)
  have hfE := w602543 K
  have hS : ∑ w097175 ∈ G.support, w351061.ht (G.coeff w097175) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ w097175 ∈ G.support, w351061.ht (G.coeff w097175) ≤ ∑ w992438 ∈ G.support, H := Finset.sum_le_sum fun w097175 _ => hH w097175
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast w797177 G hδ
  have hS0 : 0 ≤ ∑ w097175 ∈ G.support, w351061.ht (G.coeff w097175) := Finset.sum_nonneg fun w097175 _ => w324144 _
  have hL : 0 ≤ L := by rw [w842274]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ w097175 ∈ G.support, MvPolynomial.monomial w097175 (y w097175)
  have hcoeff : ∀ w097175, G₀.coeff w097175 = if w097175 ∈ G.support then y w097175 else 0 := fun w097175 => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have w428092 : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext w097175
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy w097175 hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have w030808 : ∀ w097175, Real.log (max 1 (house ((G₀.coeff w097175 : 𝓞 K) : K))) ≤ L := fun w097175 => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy w097175 hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, w216390, hg, w675291, w557215⟩ :=
    w845435.w761325 δ K i G H hδ hG hH G₀ m hm w428092 L hL w030808
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + w697787 K) := by
    have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + w697787 K := by linarith
    have w831488 : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + w697787 K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * w697787 K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * w697787 K := by nlinarith
      rw [w842274]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have w306891 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + w697787 K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + w697787 K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + w697787 K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + w697787 K) := by ring
  push_cast at hsize
  have w728969 : (w124723 hsize M).w597018 i C y' := hgen
  exact ⟨w124723 hsize M, Ω, ‹_›, ‹_›, C, y', g, w728969, w216390, hg, w675291, w557215⟩

end w439130.w906888
