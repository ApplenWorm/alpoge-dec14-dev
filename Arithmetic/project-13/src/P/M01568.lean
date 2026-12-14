import P.M85888
import P.M11848

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959

namespace w315140
variable {F : Type} [Field F] [NumberField F]

theorem w968726 (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem v594145 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem w337984 : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem w630491 (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem w350795 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem w120012 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine v594145 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (w968726 _ φ) (w968726 _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold w168457
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem w880773 (x y : 𝓞 F) : w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine v594145 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (w968726 _ φ) (w968726 _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (w168457 x) (w168457 y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc w168457 (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (w168457 x) (w168457 y) + 1 := by linarith

theorem w223511 (x : 𝓞 F) : w168457 (-x) = w168457 x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold w168457
  rw [this]

theorem w147645 (x y : 𝓞 F) (hy : y ≠ 0) :
    w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y := by
  classical
  have w479786 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := w350795 y
  have hN1 := w630491 y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have w220781 : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (w968726 (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              w337984]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (w968726 _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' w220781 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ w479786)) (v594145 _ hB key)
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc w168457 x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub w110546,
            Nat.cast_one]
        rfl

theorem w561784 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ w370835 x ∧ w370835 x ≤ finrank ℚ F * w168457 x := by
  have h1 := w630491 x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (w047811 x)⟩
  unfold w370835 v023688
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem w758231 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : w370835 (x * y) =
    w370835 x + w370835 y := by
  have h1 := w630491 x hx
  have h2 := w630491 y hy
  unfold w370835
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem w337652 (n : ℤ) : w168457 (n : 𝓞 F) = v023688 n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    v594145 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have w713276 : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, w337984]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := w713276
  have w112245 : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := w968726 (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold w168457 v023688
  rw [le_antisymm hle' w112245]

theorem w652062 (n : ℤ) : w370835 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold w370835
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end w315140

theorem w220073 : w287648 := by
  intro F _ _ x y
  exact ⟨w315140.w120012 x y, w315140.w880773 x y, w315140.w223511 x,
      w779849 x,
    fun hy => w315140.w147645 x y hy, fun hx => w315140.w561784 x hx,
    fun hx hy => w315140.w758231 x y hx hy,
    fun n => ⟨w315140.w337652 n, w315140.w652062 n⟩⟩

end w439130.F
