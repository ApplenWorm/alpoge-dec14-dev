import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w431251

open scoped NNReal ENNReal
open w211692.B

theorem w532137 {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    w595827 (Sum.elim lam x) (w380442 γ β) = w595827 lam γ * w595827 x β := by
  simp only [w595827, w380442, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem w835800 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖w595827 y α‖ ≤ (wt ρ α).toReal := by
  rw [w595827, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem w393477 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : w982518 ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • w595827 y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (w835800 ρ y hy α) (norm_nonneg _)

theorem w617290 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (w405805 : Λ → ℝ≥0) (w243586 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), w982518 (Sum.elim w405805 w243586) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (w405805 i : ℝ)) → (∀ i, ‖x i‖ ≤ (w243586 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * w595827 x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ w405805 w243586 f hf lam x w605702 hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim w405805 w243586 i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact w605702 i
    | inr i => exact hx i
  have hsum := w393477 (Sum.elim w405805 w243586) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • w595827 (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = w380442 p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have w423081 : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * w595827 x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • w595827 lam γ) * w595827 x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (w380442 γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, w532137, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise w423081

theorem w274701 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (w639974 (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => w380442 γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [w380442] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (w639974 (X := X) a) • w595827 (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => w380442 γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [w380442, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (w639974 (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [w639974, if_neg h2]
      simp [hc]
  unfold ev w588466
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (w380442 γ (0 : X →₀ ℕ)) (w639974 (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [w639974, w380442, Equiv.apply_symm_apply, if_pos]
  have h0 : w595827 x (0 : X →₀ ℕ) = 1 := by simp [w595827]
  simp only [hc, w532137, h0, mul_one]

theorem w328502 : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (w699407 e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev w588466
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (w699407 e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [w699407]
    rw [hα]
  have hx : w595827 y (Finsupp.equivCongrLeft (M := ℕ) e α) = w595827 (fun i => y (e i)) α := by
    unfold w595827
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem w707606 : w211692.B.w370010 := ⟨w617290, w274701, w328502⟩

end w211692.B.w431251
