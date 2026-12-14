module
public import P.M94780

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma w113582 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma w572691 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ w069772 g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ w069772 g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have w539986 : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((w539986.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have w264725 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [w264725] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (w113582 _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem w382706 : w249750 := by
  intro w064394 w065240 w133031 g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => w667951 M τ c) = fun τ => w983426 M 1 τ c :=
      funext fun τ => (w065240 g M τ c).1
    rw [hconst]
    exact ⟨(w064394 g M 1 c).1, (w064394 g M 1 c).2.1⟩
  · let F : Option (w574215 g) × Option (w574215 g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (w983426 M 1 τ (f st.1))
        fun p => w983426 M (X p.1.1 * X p.1.2) τ (f st.1)
    have w221793 : ∀ st, w296404 (F st) ∧ ContinuousOn (F st) (w069772 g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(w064394 g M 1 (f s)).1, (w064394 g M 1 (f s)).2.1⟩
      · exact ⟨(w064394 g M _ (f s)).1, (w064394 g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := w133031 g _ F w221793 (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ w069772 g,
        w593078 M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, w593078]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (w065240 g M τ (f s)).1]
      · simp [F, mvPolynomialX, (w065240 g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [w572691 hτ D] with t ht using heq _ ht

end w439130.w611278
