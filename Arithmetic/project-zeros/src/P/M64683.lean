module

public import P.M68495
public import P.M33863

@[expose] public section

noncomputable section

namespace w920300.v307400.w970219

open w883580 w920300.v307400

theorem w029133 (ω : v052466) {k : ℕ} (ν : Fin k → ℤ) (w544014 : Function.Injective ν) {H : ℝ} (w119855 : 1 ≤ H)
    (w198784 : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (w944985 : (|s| : ℝ) ≤ H) (w109850 : ∀ u, s ≠ ν u) (v : ℤ)
    (w573381 : v = 0 ∨ v = 1) (w275676 : ∀ u, ν u ≠ v) (w401429 : s ≠ v) :
    ω.w953472 (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((w605670.v259673 ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((w605670.v259673 ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have w823810 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.w077387
  have w399346 : Function.Injective (w605670.v259673 ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [w605670.w063441, w605670.w539595] at hab
        exact absurd hab.symm (w275676 b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [w605670.w063441, w605670.w539595] at hab
        exact absurd hab (w275676 a)
      | cast b =>
        simp only [w605670.w539595] at hab
        rw [w544014 hab]
  have hs : ∀ u : Fin (k + 1), s ≠ w605670.v259673 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w605670.w063441]; exact w401429
    | cast u => rw [w605670.w539595]; exact w109850 u
  have hsN : s ∉ Finset.univ.image (w605670.v259673 ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have w055025 : ∀ x ∈ Finset.univ.image (w605670.v259673 ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [w605670.w063441]
      rcases w573381 with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [w605670.w539595]; exact w198784 u
  have hcard : (((Finset.univ.image (w605670.v259673 ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (w605670.v259673 ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (w605670.v259673 ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine v052466.w953472.mono ω (w301520 ω w119855 w055025 hsN w944985)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard w823810) hΛ.le)
    fun P _ hP => ⟨fun a b hab => w399346 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem w367014 {T σ' lo w669737 S a P X : ℝ} (hT : 100 ≤ T) (w732630 : 0 ≤ σ') (w971163 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : w669737 ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (w555566 : σ' * T * T ^ 4 ≤ X ^ 3)
    (w535010 : 0 ≤ w669737) (w740289 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * w669737 * (σ' * S + lo * a) ≤ P := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w747348 := mul_le_mul_of_nonneg_left hS w732630
  have w583709 := mul_le_mul_of_nonneg_left ha w971163
  have w462446 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have w574061 : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have w727708 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have w911673 := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [w747348, w583709, w462446, h5, w574061, w727708, w911673]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * w669737)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * w669737 ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (w740289 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have w033666 : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have w727708 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have w911673 := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [w033666, w727708, h5, w911673, w555566]

end w920300.v307400.w970219
