module
public import P.M27099
public import P.M31310

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

abbrev w813787 (g M : ℕ) : Type := MvPolynomial (Option (w935068 g M)) ℚ

def w047570 (g M : ℕ) : Option (w935068 g M) → ℕ := fun o => o.elim 0 fun _ => 1

def w711769 (g M : ℕ) : w813787 g M →ₐ[ℚ] w034115 g :=
  aeval fun o => o.elim (algebraMap ℂ (w034115 g) (w794249 M)) (w252331 M)

def w063899 {M : ℕ} (v : w935068 g M → ℂ) : w813787 g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (w794249 M) v

def w655594 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : w813787 (g' + 1) M →ₐ[ℚ] w034115 g' :=
  aeval fun o => o.elim (algebraMap ℂ (w034115 g') (w794249 M))
    fun a => if (a.1 j : ℕ) = 0 then w252331 M (a.erase j) else 0

abbrev w280324 (g M : ℕ) : Type := Equiv.Perm (w935068 g M) × (w935068 g M → Fin (8 * M ^ 2))

def w905293 {M : ℕ} (s : w280324 g M) : w813787 g M →ₐ[ℚ] w813787 g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem w074733 (M : ℕ) (r : w813787 g M) : w711769 g M r ∈ w666587 g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (w666587 g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [w711769] using w536690 (g := g) M
    · simpa [w711769] using w343485 M a

private theorem w504966 {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w w573381 hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w w573381 hw).1 (h₂ v w w573381 hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w w573381 hw).2 (h₂ v w w573381 hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w w573381 hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨w403388, w513159⟩ := h v w w573381 hw
    have w106157 := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul w403388 (hx v w573381) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul w403388 hd (norm_nonneg _) hK)
              (mul_le_mul w513159 (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem w322005 {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : w813787 (g' + 1) M) (hr : w655594 M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : w149763 c τ) : w063899 (w212434 M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := w959643 (hτ.w486741 j).1 1
  have hc : ((w439130.w056416.w999892.v080867 x).restrictScalars ℚ).comp (w655594 M j) =
      w063899 (w212434 M j τ) := by
    unfold w655594 w063899
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, w212434]
      split_ifs
      · show (w252331 M (a.erase j)).1 x = _
        rw [w025360, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem w635322 (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : w813787 (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (w047570 (g' + 1) M) d → w655594 M j r = 0 →
        ∃ C : ℝ, ∀ τ, w149763 c τ →
          ‖w063899 (w667951 M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', w795580⟩ := w407247 g' hc
  obtain ⟨B₁, hB₁⟩ := w177980 (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := w177980 g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := w795580 M hM
  obtain ⟨K, L, -, hL, hKL⟩ := w504966 (max B₁ B₀) (w794249 M) r
  refine ⟨L * (Fintype.card (w935068 (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have w573381 : ∀ a, ‖w667951 M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖w212434 M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold w212434
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.w486741 j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have w579418 := w322005 j r hr hτ
  have hsum : ∑ a, ‖w667951 M τ a - w212434 M j τ a‖ ≤
      Fintype.card (w935068 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : w935068 (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ w573381 hw).2
  change ‖w063899 (w667951 M τ) r - w063899 (w212434 M j τ) r‖ ≤ _ at h
  rw [w579418, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (w935068 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end w439130.w611278
