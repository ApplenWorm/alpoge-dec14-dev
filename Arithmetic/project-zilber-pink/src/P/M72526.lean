module
public import P.M90161
public import P.M12782
public import P.M43925
public import P.M64554

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace w883580.Field

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w182583 : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem w213710 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w905586 w809109 := by
  classical
  choose C w819175 hC using fun τ : L ≃ₐ[ℚ] L => w212793 L (h.v072991 τ)
  refine ⟨∑ τ, C τ, fun w809109 w916902 τ 𝔞 w197232 x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 w197232 x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [w182583]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (w819175 τ).le) (Finset.mem_univ τ)).trans w916902

theorem w701325 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w952809 w809109 := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => w110590 (L := L) (h.v072991 τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.v072991 τ j : 𝓞 L) : L) with hK
  have w691000 : ∀ τ, 0 ≤ ∑ j, house ((h.v072991 τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (w691000 τ)
  refine ⟨∑ τ, K τ, fun w809109 w916902 τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ w809109 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans w916902
    have hcc : c τ ≤ w809109 := le_trans (by simp only [hK]; linarith [w691000 τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ w809109 := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans w916902
    have w069535 : ∑ j, house ((h.v072991 τ j : 𝓞 L) : L) ≤ w809109 :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.v072991 τ).equivFun.symm (fun j => (h.v072991 τ).repr a j) = a :=
      (h.v072991 τ).equivFun.symm_apply_apply a
    have h1 := w434060 (L := L) (h.v072991 τ) (fun j => (h.v072991 τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.v072991 τ).repr a j : ℝ)| * house ((h.v072991 τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.v072991 τ).repr a j : ℝ)| * w809109 := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.v072991 τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans w069535
      _ = w809109 * ∑ j, (|(h.v072991 τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem w504981 : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ w809109 ≥ c, h.w846418 w809109 m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := w386476 L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun w809109 w916902 𝔞 w197232 => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, w477261, -, hdvd⟩ := hS 𝔞 w197232
  refine ⟨π, hπ, 𝔪, w477261, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [w182583]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end v166225

end w883580.Field
