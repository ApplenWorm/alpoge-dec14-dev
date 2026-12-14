import P.M02744
import P.M96529
import P.M80863
import P.M27034

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem v818345.w643928.w375911 {W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}
    (hT : T.w643928 Ω W κ) (h : w421579 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : w529675 (Fin g) M) :
    ∃ a : w529675 (Fin g) M, ‖w385834 Ω (v749107 a)‖ = ‖κ‖ * ‖w385834 W (v749107 b)‖ := by
  have h1 : v154270 2 (v749107 b - v422919 2 T.w755921) (v749107 b) := v154270.symm ⟨T.w755921, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := w109969.1 ((h1.w955924 h₂ hM).trans (by simpa using w642523 0 b))
  obtain ⟨l', hl'⟩ := T.w014816 l
  have h2 : v154270 M (T.map.symm (v749107 b - v422919 2 T.w755921)) 0 :=
    w109969.2 ⟨l', by rw [hl, v422919, v422919, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.w828406 hM
  obtain ⟨η, hη, -, e⟩ := ha.w083027 w814561
  have e' := congrArg norm (e Ω h none)
  rw [w722466 h.1, w722466 h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, v159054, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    w649072, one_mul]

private theorem w563622 (h : w421579 Ω) (i : Fin g) : ((w452761 i Ω).map im).map ofReal =
    w744849 i Ω * ((Ω.map im).map ofReal * (w744849 i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (w744849 i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    w148294 i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (w744849 i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := w842939 h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [w452761, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem w012088 (h : w421579 Ω) (i : Fin g) :
    ((w452761 i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (w563622 h i)
  rw [det_mul, det_mul, det_conjTranspose, w728943, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem w506175 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem v155653.v084641 {W : Matrix (Fin g) (Fin g) ℂ} (s : v155653 Ω W) (h : w421579 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : w529675 (Fin g) M) : ∃ a : w529675 (Fin g) M,
      ‖w385834 W (v749107 b)‖ ^ 4 * (W.map im).det = ‖w385834 Ω (v749107 a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := w866868 hS
    obtain ⟨a, ha⟩ := (hT Ω h).w375911 h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := w756514 hU
    obtain ⟨a, ha⟩ := (hT Ω h).w375911 h hM h₂ b
    exact ⟨a, by rw [ha, w506175 hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (w432085 h i).w375911 h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, w012088 h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem v354052.w069311 (h : v354052 Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.w499241.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.v834982 (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : w463381 Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem w412437 (hM : w493923 g ≤ M) (h₂ : Even M) (h : w137641 Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖w667951 M Ω c‖) ^ 4 * (Ω.map im).det := by
  have w646646 : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := w453894 (Ω := Ω) h
  have key : w421579 Ω → ∃ a : w529675 (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖w385834 Ω (v749107 a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.w801792 hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.w069311 (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.w499241 k)
      obtain ⟨a, ha⟩ := s.v084641 k w646646 h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have w138843 : ‖w855666 a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (w864774 a) (mul_ne_zero two_ne_zero (pow_ne_zero _ w646646))
  have hle : ‖w385834 Ω (v749107 a)‖ ≤ ⨆ c, ‖w667951 M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [w360781 h.1, norm_mul, w138843, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end w595962
