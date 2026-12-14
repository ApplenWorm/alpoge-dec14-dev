import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888

variable {F : Type} [Field F] [NumberField F]

private theorem w310208 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra w713276
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero w713276)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w061491 {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (w573381 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have w619250 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [w619250]
  rw [w310208 hG, w310208 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) w573381 h1.symm

private theorem w987430 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    w168457 x ≤ Real.log B := by
  unfold w168457
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem w684593 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : w168457 x ≤ H := by
  unfold w168457
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem w505802 (hB : w668278) (hC : w495716) (hSC : w439130.w000119.w834516)
    (hSA : w439130.w000119.w574053) (hSK : w439130.w000119.w907107) (hV : w439130.w000119.w096725)
    (hR : w439130.w000119.w107227) (hTS : w439130.w000119.w676265)
    (w569163 : w439130.w000119.w056333) : w613604 := by
  intro F _ _ q G H a b hG hH hcoeff hb w573381 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, w225198, hnorm⟩ := hB F a b hb
  set h := w351061.ht ((a : F) / b)
  set μ := w640820 F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have w736210 : G ≠ 0 := by rintro rfl; simp at w573381
  have w714569 : 0 < μ := by linarith
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w196687 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have w262360 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have w767044 : 0 ≤ h := by linarith
  have w837082 : Real.log (3 * μ * Real.exp h) = w422681 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp w767044]
  have w959183 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul w714569.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (w225198 w).1
  obtain ⟨j, hj, w462811, hwx⟩ := hSC F q G w736210 hG a₁ b₁ _ w959183
  obtain ⟨-, w663438, w510521, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have w107972 : eval ![a₁ + j * b₁, b₁] (w051846 j G) = eval ![a₁, b₁] G := w663438 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := w061491 hG hb₁ hab w573381
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have w477261 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have w627974 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w064821 : ∀ i, w168457 (G.coeff i) ≤ H := fun i => w684593 hH (hcoeff i)
  have w740289 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → w168457 c ≤ h + w422681 F :=
    fun c hc => (w987430 hB1 hc).trans w837082.le |>.trans (by linarith)
  have ha₁ : w168457 a₁ ≤ h + w422681 F := w740289 a₁ fun w => (le_max_left _ _).trans (w225198 w).2
  have w673288 : w168457 b₁ ≤ h + w422681 F := w740289 b₁ fun w => (le_max_right _ _).trans (w225198 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, w673288, ?_, ?_, ?_, ?_⟩
  · show w439130.w000119.w009707 (w439130.w000119.w381272 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [w510521]
    exact w462811
  · rw [w107972]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (w225198 w).2
      have w287275 := (le_max_right _ _).trans (w225198 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (w987430 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), w837082]
    linarith [Real.log_le_log (by positivity) w627974]
  · rw [w477261]; exact hnorm
  · rw [w107972]
    refine (hV F q G H a₁ b₁ hG hH w064821).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ w673288]
  · have w062432 := hR F q (w439130.w000119.w381272 (j : 𝓞 F) G) _ _ hb₁
      (show w439130.w000119.w009707 _ _ _ ≠ 0 by rw [w663438]; exact hv₁)
    rw [w569163, hTS F q G a b a₁ b₁ hG hb hb₁ hab, w477261] at w062432
    rw [div_le_iff₀ w372449]
    have : w426654 q G a b = w439130.w000119.w708932 q G a b := rfl
    rw [this]
    exact w062432.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH w064821 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left w627974 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end w439130.w906888.w042895.v999155
