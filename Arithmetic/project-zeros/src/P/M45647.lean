module

public import P.M65327
public import P.M23067
public import P.M00916
public import P.M63204
public import P.M16091
public import P.M05341
public import P.M60352
public import P.M96931
public import P.M87931
public import P.M21209

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {σ : Type}

def w571212 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def w612134 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem w768876 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → w189047} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s : ℝ} (θ : ℝ≥0) (u : w889322 w (∀ α, ZMod (q α))),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).v364617 m k₀ k₁) → (∀ α, (P' α).v364617 m k₀ k₁) → (∀ α, (P α).v364617 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.w514595 sc (q α) (w858600 h η K α),
      w623087 u (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u lo U δ →
    (∀ ζ : ∀ α, w551197 w sc (q₁ α) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    v974137 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / w480636)) + 20 ≤ S₁ → D ≤ w413510 / 10 ^ 9 →
    ∃ st : v568754 w sc h η (Sum.elim (w391350 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log w413510)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / w480636)) + 20) (o + (20 + 4 * θ) * w480636) (ε + w648824.w729643 sc),
      st.y = w648824.w406929 θ qx u ∧
      (∀ (w935852 : σ → ℕ) [∀ i, NeZero (w935852 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ w935852 i) →
        (∀ i, lo ≤ Real.log (w935852 i) ∧ Real.log (w935852 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.w514595 sc (w935852 i) (w858600 h η P i),
          Le w571212 (w889322.v361912 fun i => (J i).tow223076.tow889322) st.y
            ((δ + w648824.v670591 sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ w748354 : ∀ i, w551197 w sc (q₃ i) (w858600 h η P i), (∀ i, w648824.w464626 (w748354 i)) →
        Le w612134 st.y (w889322.v361912 fun i => (w748354 i).tow889322)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * w001460 ((sc.T ^ 9)⁻¹) S +
              w648824.v670591 sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := w418820.w842686
  obtain ⟨c₂, h₂⟩ := w418820.w252399
  obtain ⟨c₃, h₃⟩ := w418820.w822904
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s θ u
    w937686 w411834 w941553 w062749 w679990 w461109 w795666 w480804 w797860 w506672 w970436 w023742 w112723 w565288 w128696 w205778 w738989 w287185 w741384 w269045 w049367 w691812 w860190 w002634 w072134 w747348 w563213 w166369 w345857 w481065 w125502 w470009 a32 w143126 w842342 w027487 w805153 w583709 w269738
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u w937686 w411834 w941553 w062749 w679990 w461109 w795666 w480804 w797860 w506672 w970436 w023742 w112723 w565288 w128696 w205778 w738989 w287185 w741384 w269045 w049367 w691812 w860190 w002634 w072134 w747348 w563213 w166369 w345857 w481065 w125502 w470009 a32 w143126 w842342 w027487 w805153 w583709 w269738
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u w937686 w411834 w941553 w062749 w679990 w461109 w795666 w480804 w797860 w506672 w970436 w023742 w112723 w565288 w128696 w205778 w738989 w287185 w741384 w269045 w049367 w691812 w860190 w002634 w072134 w563213 w166369 w345857 w481065 w125502 w470009 a32 w143126 w842342 w027487 w805153 w269738
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u w937686 w411834 w941553 w062749 w679990 w461109 w795666 w480804 w797860 w506672 w970436 w023742 w112723 w565288 w128696 w205778 w738989 w287185 w741384 w269045 w049367 w691812 w860190 w002634 w072134 w563213 w166369 w345857 w481065 w125502 w470009 a32 w143126 w842342 w027487 w805153 w269738

end w920300.v468098
