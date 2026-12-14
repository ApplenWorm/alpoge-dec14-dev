module

public import P.M82324

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def w445631 (W : WeierstrassCurve F) : w316265 W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma w907671 (W : WeierstrassCurve F) (T : w316265 W) :
    (w445631 W T).Finite := by
  cases T <;> simp [w445631]

private lemma w767607 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : w316265 W) :
    w465311 W σ T = T ↔ ∀ x ∈ w445631 W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [w445631])
  | some h => simp [w445631, w465311, Affine.Point.map_some]

private lemma w614165 {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem w513076 : w554691 := by
  classical
  intro hrep w441061 hbasis w359991 w706694 hprime
  obtain ⟨C₁, hC₁⟩ := w706694
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 w619423 ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases w359991 p r.range hG with ⟨v, w573381, hfix⟩ | w721173
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ w573381 (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ w619423
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (w721173 g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, w445631 W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ w907671 W (e v)
    have w773370 : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← w767607]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact w614165 _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, w779677, w795580, hL⟩ := w441061 F _ r S hS w773370
    have hbound := hC₂ F W p L hΔ hp h3 hfd w779677 (w795580 ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (w420111 W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end w387988
