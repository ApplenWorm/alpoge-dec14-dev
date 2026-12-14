module

public import P.M51912

public section

namespace w439130.V.w618655
open NumberField

namespace w563477

theorem w942365 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : w763284 d ι κ n s k J₀ Q) (w513829 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : w763284 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 w911673 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 w513829).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 w911673 h7

theorem w397912 (B w949398 : ℕ → ℕ) : w767388 (w347205 B w949398) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold w347205
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem w034780 (B w949398 : ℕ → ℕ) (k : ℕ) :
    (B (w949398 k) + 1) * (w949398 k + 1) ≤ w347205 B w949398 k := by
  unfold w347205
  exact (Finset.single_le_sum (f := fun j => (B (w949398 j) + 1) * (w949398 j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end w563477

open w563477 in
theorem w451582 : w563477 := by
  intro B w949398 hB hO
  refine ⟨w397912 B w949398, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 w911673
  have hk : k * k ≤ w949398 k := by simpa [sq] using hO.1 k
  have w058584 : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (w949398 k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := w034780 B w949398 k
  have w513829 : B (w949398 k) ≤ w347205 B w949398 k := le_trans (by nlinarith) hT
  have hQ : (B (w949398 k) + 1) * w949398 k ≤ w347205 B w949398 k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact w942365 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 w911673 (hC.mono w513829 le_rfl)) le_rfl hQ

end w439130.V.w618655
