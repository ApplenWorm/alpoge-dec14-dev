import P.M80147
import P.M77753

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial w945279

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem w612037 : 0 ≤ w836812 F := by
  unfold w836812
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem w643381 : 2 ≤ w640820 F := by
  unfold w640820
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w612037 F)
  have w469865 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem w116965 : 1 ≤ w740804 F := by
  unfold w740804
  have w911673 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * w640820 F) :=
    Real.log_le_log (by norm_num) (by linarith [w643381 F])
  linarith [w612037 F]

private theorem w435370 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ w423536 F := by
  unfold w423536
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have w376869 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right w376869 (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem w687665 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem w280718 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem w941433 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (w740804 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have w713276 : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (w836812 F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold w836812
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, w766263⟩ := w913053 F _ (fun _ => Real.exp (w836812 F)) w713276
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := w643381 F
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w612037 F)
  have w800715 : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (w766263 w).1
    have h2 : 1 ≤ w640820 F * Real.exp (w836812 F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := w800715 (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine w280718 fun w => (w766263 w).2.trans (le_of_eq ?_)
    unfold w740804
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine w280718 fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (w800715 w)

end Field

section w948154

private theorem w073951 (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem w414379 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have w262360 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have w640264 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have w731842 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) w731842 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have w376869 : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have w560937 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have w239882 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have w301526 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have w864378 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right w640264 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [w376869, w560937]
  have w660186 : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha w262360, mul_nonneg (sq_nonneg (a : ℝ)) w262360, w262360])
    have w694113 : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have w033666 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have w574061 := mul_le_mul_of_nonneg_right w640264 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, w694113, w033666, w574061]
  have w857782 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul w660186 (mul_le_mul_of_nonneg_left w239882 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha w262360, mul_nonneg (sq_nonneg (a : ℝ)) w262360, w262360]
  have w148147 : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul w301526
        (mul_le_mul_of_nonneg_left w239882 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set w725258 := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with w714182
  have w284839 : 0 ≤ w725258 := by positivity
  have w196670 : D * w725258 + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have w303042 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha w262360, mul_nonneg (sq_nonneg (a : ℝ)) w262360, w262360])))
    calc D * w725258 ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD w148147 w284839 (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← w303042]; ring
  have w944431 : N * (Real.exp r * ((D * w725258 + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * w725258 + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul w196670 (mul_le_mul_of_nonneg_left w864378 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ w857782 w944431
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha w262360, mul_nonneg (sq_nonneg (a : ℝ)) w262360, w262360]

end w948154

theorem w141795 : w887806 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P w560890 hle
  classical
  obtain ⟨w122429, w302672, hΛ⟩ := hP.size
  have hs := hP.w671160
  have w463900 : 0 ≤ Real.log (w423536 F) := by unfold w423536; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w495113 : w740804 F ≤ Λ := by linarith
  have w453616 : 1 ≤ Λ := (w116965 F).trans w495113
  have w393323 : (r : ℝ) ≤ Λ := by linarith [w116965 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (w435370 F).trans ?_
    calc w423536 F = Real.exp (Real.log (w423536 F)) :=
          (Real.exp_log (by unfold w423536; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [w116965 F])
  obtain ⟨δ, w348522, w190414, w797538, w345261⟩ := w941433 F
  have w335227 : house (δ : F) ≤ Real.exp Λ := w797538.trans (Real.exp_le_exp.2 w495113)
  choose w544874 w622194 w314255 using hD F r s ℓ Λ δ hP w348522 w335227
  have hsurj : Function.Surjective (v080867 s) := fun x => (hP.w215121.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ w190414 hsurj (fun i => ⟨w544874 i, w622194 i⟩) P w560890
  obtain ⟨κ, w377706, w215941⟩ := hK F r s ℓ Λ hP
  have w336326 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ v064536 s := w377706 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← w377706] at hmem
  obtain ⟨q, hq⟩ := w276052 s κ w336326 a P hmem
  have w865852 : δ ^ a ≠ 0 := pow_ne_zero _ w190414
  choose c hc using fun f => w021529 F (q f) (δ ^ a) w865852
  obtain ⟨w804753, hxr⟩ : ∃ w804753 : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, w804753 f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have w638606 : w640820 F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 w495113)
    unfold w740804
    rw [Real.exp_add, Real.exp_log (by linarith [w643381 F])]
    have := Real.one_le_exp (w612037 F)
    nlinarith [w643381 F]
  have w904414 : ∀ f, house ((w804753 f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have w710664 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) w335227 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply w280718
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ w640820 F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul w638606 ((w687665 w _).trans w710664) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have w544534 : ∀ j, w923389 1 (w576920 s (κ j)) 0 := fun j => by
    simpa [w336326 j] using w011305 s (κ j)
  have w040200 : ∀ f : Fin a → Fin (4 ^ r), w923389 a (w576920 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (w923389.v629363 Finset.univ (α := fun k => w576920 s (κ (f k)))
      (β := fun k => w576920 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => w544534 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [w885598]
  obtain ⟨w009972, w604525⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * w576920 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have w458178 : w923389 a w009972 0 := by
    have h := w923389.v078602 Finset.univ (fun f _ => w923389.v338785 (c f) (w040200 f))
    simpa [← w604525] using h
  have hsplit : (∑ f, C (q f) * w576920 s (∏ k, κ (f k))) =
      ∑ f, C (w804753 f) * w576920 s (∏ k, κ (f k)) + C (δ ^ a) * w009972 := by
    rw [w604525, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have w137697 : w923389 (a + 1) (w576920 s P)
      (∑ f, C (w804753 f) * w576920 s (∏ k, κ (f k)) + C (δ ^ a) * w009972) :=
    hsplit ▸ hq
  have hhom := w340736 w458178
  have w334297 : ∀ i, w923389 1 (w576920 s (w544874 i)) 0 := fun i => by
    refine w923389.trans' (w923389.mono (w622194 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      w923389 (a + 1) (w576920 s (∏ i, w544874 i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      w923389 a (w576920 s (∏ i, w544874 i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := w923389.v629363 Finset.univ (α := fun i => w576920 s (w544874 i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => w622194 i) (fun i _ => w334297 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [w082479, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      w465618 ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨w040329, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 w040329 hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose w164232 w328808 w492313 using fun f => hlift (w804753 f)
  choose Le w649543 w693035 using fun μ : Fin r →₀ ℕ => hlift (w009972.coeff μ)
  have w948489 : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), w465618 ℓ k P B →
      w465618 ℓ k' P' B' →
      w465618 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have w182131 : ∀ f : Fin a → Fin (4 ^ r), w465618 ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := w465618.v629363 w948489 Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => w215941 (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, w164232 f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, w544874 i ^ μ i, ?_, ?_⟩
  · have h1 : w923389 (a + 1) (w576920 s (∑ f, w164232 f * ∏ k, κ (f k)))
        (∑ f, C (w804753 f) * w576920 s (∏ k, κ (f k))) := by
      rw [w560795]
      refine w923389.v078602 _ fun f _ => ?_
      rw [w459146]
      have h := w923389.mul (m := 0) (k := a) (α := w576920 s (w164232 f)) (β := C (w804753 f))
        (by simpa [w492313 f] using w011305 s (w164232 f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (w040200 f)
      rwa [zero_add] at h
    have h2 : w923389 (a + 1) (w576920 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        w544874 i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (w009972.coeff μ)) := by
      rw [w560795, Finset.mul_sum]
      refine w923389.v078602 _ fun μ hμ => ?_
      rw [w459146]
      have h := w923389.mul (m := 0) (k := a) (α := w576920 s (Le μ)) (β := C (w009972.coeff μ))
        (by simpa [w693035 μ] using w011305 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := w923389.v338785 (δ ^ a) (w923389.symm' hhom)
    have h4 := w923389.add h1 (w923389.trans' h2 h3)
    rw [← w247804] at h4
    exact w923389.trans' h4 (w923389.symm' w137697)
  · have w857782 : ∀ f : Fin a → Fin (4 ^ r), w465618 ℓ (4 * a + 1) (w164232 f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := w948489 1 (a * 2) _ _ _ _ (w328808 f) (w182131 f)
      refine w465618.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact w904414 f
    have hS1 := w465618.v078602 Finset.univ (fun f _ => w857782 f)
    have w639332 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((w009972.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have w795580 : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := w137697 μ (by omega)
      have hc' : (w576920 s P).coeff μ =
          ∑ f, w804753 f * (w576920 s (∏ k, κ (f k))).coeff μ + δ ^ a * w009972.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have w789391 : (δ : F) ≠ 0 := by exact_mod_cast w190414
      have he : ((w009972.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((w576920 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((w804753 f : 𝓞 F) : F) *
            (((w576920 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ w789391, one_pow]
        rw [hc']; push_cast; linear_combination (-((w009972.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((w576920 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((w576920 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (w182131 f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((w804753 f : 𝓞 F) : F) *
          (((w576920 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (w904414 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((w576920 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((w804753 f : 𝓞 F) : F) *
            (((w576920 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((w576920 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((w804753 f : 𝓞 F) : F) *
                (((w576920 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) w345261 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have w944431 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        w465618 ℓ (4 * a + 1) (Le μ * ∏ i, w544874 i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have w142484 := w465618.v629363 w948489 Finset.univ w544874 (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => w314255 i)
      simp only [hsum, Nat.cast_ofNat] at w142484
      have h := w948489 1 (a * 4) _ _ _ _ (w649543 μ) w142484
      refine w465618.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact w639332 μ hμ
    have w446516 := w465618.add hS1 (w465618.v078602 _ w944431)
    refine w465618.mono w446516 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact w414379 a r Λ B _ _ w453616 w393323 hB (by positivity) hbl (w073951 r a)

end w439130.w906888
