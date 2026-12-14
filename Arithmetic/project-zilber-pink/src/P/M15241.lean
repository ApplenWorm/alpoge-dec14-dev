module
public import P.M33885

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma w619011 {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (w906431 g M) d) (κ : ℂ)
    (u v : w935068 g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, w906431]
  ring

private lemma w911328 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (y : w935068 g M → L)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L) (z : Fin g → ℂ) :
    w029429 s τ σ ε (w372678 y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * w304546 M τ z (σ c)) P := by
  unfold w029429 w372678
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma w770021 (hAn : w944295)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : ℂ) (c : w935068 g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * w304546 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma w285756 (hAn : w944295) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (I : Option (Fin g) → w935068 g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * w304546 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * w304546 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * w938599 M τ z (σ ∘ I) := by
  have w841431 : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * w304546 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * w304546 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (w304546 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => w304546 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [w841431, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem w258728 : w227027 := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ w574023 w864629 w721131
    hcoeff hτ hε w441061 hconst w759487
  have w249456 : ∀ z, w039096 M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * w304546 M τ' z (σ c) := by
    intro z
    unfold w039096
    rw [← hconst]
  have w107972 : ∀ P : MvPolynomial (w935068 g M ⊕ w935068 g M) L,
      P.IsWeightedHomogeneous (w906431 g M) d → ∀ z,
      eval (w039096 M τ' σ ε z) (P.map s) =
        κ ^ d * w029429 s τ' σ ε (w372678 y P) z := by
    intro P hP z
    rw [eval_map, w249456, w619011 s P hP, w911328]
  have hb : ε b * w667951 M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have w413192 : ρ (w372678 y A * C (y b ^ 2)) =
      ρ (w372678 y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have w487040 : ρ (w372678 y A * C (y b ^ 2)) ≠ 0 := by
    rw [w413192]
    exact mul_ne_zero w574023 ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨w759951, w104886, -⟩ := hR g M L F ρ s τ' σ ε hτ hε w441061 (w372678 y B)
    (w372678 y A * C (y b ^ 2)) w487040
  obtain ⟨w467789, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε w441061 (X (I none)) (X (I none)) w864629
  have w197245 : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (w692027 s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => w029429 s τ' σ ε (X (I (some j))) w /
          w029429 s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε w441061 _ _ w864629).2.2
  filter_upwards [w759951, w104886, w467789, w197245] with z hQz w795422 w973184 w441784
  have w221627 : ((m.coeff : w508860 hM ρ) : F) =
      ρ (w372678 y B) / ρ (w372678 y A * C (y b ^ 2)) := by
    rw [hcoeff, w413192]
  rw [w029429, eval₂_X] at w973184
  have hW := hWr g (fun t w => ε (I t) * w304546 M τ' w (σ (I t))) z
    (fun t => w770021 hAn hτ _ _ z) w973184
  rw [w285756 hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (w692027 s τ' σ ε ρ ((m.coord j : w508860 hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * w304546 M τ' w (σ (I (some j))) /
          (ε (I none) * w304546 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [w721131 j, w441784 j]
    simp [w029429]
  have w715335 : w029429 s τ' σ ε (w372678 y A * C (y b ^ 2)) z =
      w029429 s τ' σ ε (w372678 y A) z * s (y b) ^ 2 := by
    simp [w029429, eval₂_mul]
  have hI := w759487 z
  rw [w107972 B hB.1 z, w107972 A hA.1 z, hb] at hI
  unfold w248793
  rw [w221627, w795422, hD, w715335]
  rw [w715335] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) w973184))
  linear_combination (κ ^ d * w029429 s τ' σ ε (w372678 y B) z) * hW + hI

end w439130.w611278
