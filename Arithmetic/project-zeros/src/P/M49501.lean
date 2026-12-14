module

public import P.M55327
public import P.M72443

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580

theorem w189047.w269961 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.w321324 h η j μ ≤ 1 := by
  unfold w189047.w321324
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem w417364 : ∃ w175595 : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    w386538 w175595 sc g T' → (g.β * T') ^ w175595 ≤ sc.G → sc.τ ≤ (T' ^ w175595)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → w189047) (k₁ : ℤ), (∀ α, (P α).v364617 sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ w175595 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.w514595 sc q ((P α).w321324 g.β g.η)) := by
  obtain ⟨c, hc⟩ := w883580.w334618 w501828
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 w911673 σ P k₁ hP hk q _ w094685 w423175 => ?_⟩
  have w513829 : ∀ α, Nonempty (w.w514595 sc q ((P α).w321324 g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 w911673 _ q (w189047.w984150 (hP α) _ _)
      (w189047.w744601 (hP α) g le_rfl hk) (w189047.w269961 (hP α) _ _) w094685 w423175
  exact ⟨fun α => (w513829 α).some⟩

end w920300
