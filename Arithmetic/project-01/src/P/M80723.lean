import P.M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace w901613.w885523
open MvPolynomial hiding funext
open IntermediateField Matrix w955610
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem w038918 {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem w187348 {n : ℕ} (h : v838904 (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (w093081 : w ∈ w142759 X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (w874362 F * w * (w874362 F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ w142759 X ∧
      w.map (bind₁ F) = B + c • (w874362 F * w * (w874362 F)ᵀ) := by
  have w917220 : ∀ i j, (w874362 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, w093081.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [w093081.2 i j l]
    rw [map_add, w378918 (isHomogeneous_X k i), w378918 (isHomogeneous_X k l), w378918 (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (w536605 c _ _ _ i j)
    rw [w536605, Matrix.map_apply, of_apply, ← h.v926915, e1, map_add, w038918 (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact w378918 ((w917220 i a).mul (w917220 j b)) _ 2
omit [IsAlgClosed k] in
theorem w597767 [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (w132972 : ∀ i j, (w i j).IsHomogeneous 2) (w093081 : w ∈ w142759 X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = w814908 X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have w456038 : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (w132972 i j).pderiv), Matrix.ext fun j l => ?_⟩
  have w475049 : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (w132972 j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have w303567 : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, w093081.2 i j l]
  rw [w475049, w456038 l fun i => w i j, w456038 j fun i => w i l] at w303567
  have w824431 : w l j = -w j l := w093081.1 j l
  rw [w042358, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination w303567 - w824431
theorem w489343 [Nontrivial ι] {n : ℕ} (h : v838904 (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (w814908 X η).map (bind₁ F) = w814908 F (B + w874362 F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (w874362 F *ᵥ η) i = bind₁ F (η i) := by
  have w917220 : ∀ i j, (w874362 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (w874362 F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, w042358, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, w842588⟩ := exists_pair_ne ι
  have c := h.w073250 (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 w842588))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have w552813 : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((w874362 F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => w874362 F i l * η l) _ fun l _ => (w917220 i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := w378918 (h.hom i) r 0
  rw [← hr, w038918 w552813, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have w085608 : F i ≠ 0 := by
    have := h.v164908 (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have w731638 : G l = C (ρ * n) * F l := mul_left_cancel₀ w085608 (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at w731638
  rw [mulVec_sub, mulVec_smul, w032105 h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at w731638 ⊢
  linear_combination w731638
theorem v838904.v185148 [Nontrivial ι] (h : v838904 d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (w093081 : w ∈ w142759 X) (e : w.map (bind₁ F) = w814908 F B + (d : k)⁻¹ • (w874362 F * w * (w874362 F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (w874362 F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, w132972, w093081, e⟩ := w187348 h _ w _ w093081 (fun i j => by
    rw [mul_two, w042358]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := w597767 w w132972 w093081
  exact w489343 h B η hB h1 (e.trans (w645443 n.succ_ne_zero (w032105 h.hom) B η))

end
end w901613.w885523
