import P.M93332
import P.M17608
import P.M06135
import P.M10022
import P.M45247

set_option autoImplicit false

noncomputable section
namespace w056784.G
open MvPolynomial NumberField w810138 w299695 w299695.G w228282.w642562.K
open w439130.V.w618655 (v992012)

theorem w463296 (p1 : w250134.w047994) {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D B Z s : ℕ} (h : w250134.w418758 P D B)
    (w512847 : Fintype.card σ ≤ Z) (h1 : D ≤ s) (h2 : (D + 1) ^ Z * B ≤ 2 ^ s) : v992012 s P := by
  classical
  obtain ⟨d, c⟩ := p1 σ P D B h
  have k : P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).card :=
    Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)).trans d)))
      fun _ _ _ _ e => DFunLike.coe_injective e
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at k
  refine ⟨d.trans h1, (Finset.sum_le_card_nsmul _ _ B fun m _ => ?_).trans ((Nat.mul_le_mul_right B
    (k.trans (Nat.pow_le_pow_right D.succ_pos w512847))).trans h2)⟩
  have : |P.coeff m| ≤ B := by exact_mod_cast c m
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem w140361 (p1 : w250134.w047994) {E₀ G : ℕ → ℕ} (h : w439130.v819083.w842224 E₀)
    (hG : ∀ Z, w524132 Z → E₀ (4 * Z) * (3 * (E₀ (4 * Z)).factorial) ≤ G Z) : H.w776904 G := by
  intro σ ν _ _ _ _ ρ Z w512847 hc hρ F _ _ x v hT hI A B A1 w971503
  classical
  have w583709 := hG Z w512847
  have w752523 : 65536 ≤ Z := w512847
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * Z := ⟨_, rfl⟩
  rw [← hg] at w583709
  have w747348 : E₀ g ≤ G Z := (Nat.le_mul_of_pos_right _ (by positivity)).trans w583709
  have w942729 : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, w250134.w418758 P 1 (2 : ℕ) → v992012 g P := fun P hP => w463296 p1 hP hc (by omega) (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega))
  have g2 : ∀ l, v992012 g (X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => w942729 _ fun t r h1 h2 => by
    rw [aeval_X, pow_one]; push_cast; linarith [h2 l]
  have w731638 : ∀ l, v992012 g (1 + X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => w942729 _ fun t r h1 h2 => by
    rw [map_add, map_one, aeval_X, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; push_cast; linarith [h2 l]
  have w969539 : v992012 g (1 : MvPolynomial (σ ⊕ ν) ℤ) := w942729 _ fun t r h1 h2 => by
    rw [map_one, norm_one, pow_one]; push_cast; linarith
  have w586492 : Z * Z + Z ≤ 2 ^ 2 ^ g := by
    have h1 := v032406 w512847
    have h2 := Z.lt_two_pow_self
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (le_trans (by omega) g.lt_two_pow_self.le)
    rw [pow_succ] at h3
    omega
  have g1 : ∀ i, v992012 (2 ^ 2 ^ g) (ρ i) := fun i => w463296 p1 (D := Z) (B := 2 ^ Z) (by exact_mod_cast hρ i) hc
    ((Nat.le_add_left _ _).trans w586492) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self Z)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos w586492))
  have w393090 : (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) ≤ (∑ l, Height.logHeight₁ (x l)) / Z := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)
      (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega : Z ≤ g + 1))
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
    g1 ?_ F x v (fun k => w338389 (x k.1) k.2) (fun s k => v s k.1 * v460242 (x k.1) k.2) hT ?_ ?_).elim
    (fun ⟨H, a, b, c⟩ => (a (hI H ((N.w952414 b).mono w747348 (pow_le_pow_right₀ one_le_two w747348)) c)).elim) fun a =>
      (a A B A1 w971503).trans (add_le_add w393090 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l, w969539⟩
    · exact ⟨w731638 l, w969539⟩
    · change v992012 g (if _ then _ else _) ∧ v992012 g (if _ then _ else _)
      split_ifs
      exacts [⟨w969539, w969539⟩, ⟨w731638 l, g2 l⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [w338389]
    · simp [w338389]
    · by_cases z : x l = 0
      · simp [w338389, z]
      · simp [w338389, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [v460242, -pderiv_X] using (w475303 x (v s) l 1).symm
    · simpa [v460242, -pderiv_X] using (w475303 x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [v460242, z]
      · refine Eq.trans ?_ ((w475303 x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [v460242, z]; field_simp
        · simp [w338389, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have w702372 : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E₀ g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E₀ g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E₀ g).factorial by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w583709) (by linarith))
    push_cast
    rw [w439130.w906888.v088870, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem w874915 (p1 : w250134.w047994) : H.w776904 (w731930 40) :=
  w140361 p1 (w439130.v819083.w947448 w439130.w906888.w487073.w638647 _ w439130.v819083.w293031) fun Z w512847 => by
    have e : ∀ x, w351061.w719260 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 40 Z _) w512847
    beta_reduce
    rw [e]
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

end w056784.G
