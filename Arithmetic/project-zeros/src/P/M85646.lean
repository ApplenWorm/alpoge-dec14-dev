module

public import P.M44890
public import P.M23067
public import P.M47553
public import P.M96429
public import P.M45220

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w710468 : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ w480636 : ℝ},
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : v568754 w sc h η (w356284 h₀ P) q D R o ε,
      ∃ s' : v568754 w sc h η (w079898 h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w356284 h₀ P)) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w079898 h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + w648824.w729643 sc) := by
  obtain ⟨c, hc⟩ := w065405
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 hT he hS hP hh hη hk w100591 hz w922698 hcard
    w181890 hR hS₁ hD w908310 hlo w275866 w617200 w721042 hU s
  have w585466 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      w648824.w817216 sc.n (w858600 h η (w356284 h₀ P) x) (w858600 h η (w079898 h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), w585466, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => w225949 sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have w775050 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos w617200 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (w079898 h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (w538324 h₀ hP) w100591 hz w922698 (by rw [w585466]; exact hcard) w181890 hR (by rw [w585466]; exact hS₁) hD w908310
    hlo w275866 w775050 w721042 (Real.sqrt_nonneg _) (w815488 h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine w648824.w264325 hT ?_ ?_ hU s.y ?_ hδ
  · rw [w585466]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 w922698) hcard
  · intro x j μ
    simp only [w858600, w189047.w321324]
    split_ifs
    · exact w680254 h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (w538324 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (w815488 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end w920300.v468098.v811615
