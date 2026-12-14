module

public import P.M95856
public import P.M09036
public import P.M49442
public import P.M73045
public import P.M72396
public import P.M87912
public import P.M20289

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w161648 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : w556548 L) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.w646443 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.w368455 i)) →
      E.w323743 m (E.w740982 v) q → E.w328791 m r (E.Z ^ k')⁻¹ (E.w740982 v) → E.v886155 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.w348346 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.w740982 v) q X) (E.S.v885041 (E.v911147 σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := w373203 hH k
  obtain ⟨w475049, c2, h2⟩ := w462089 hH (k + 3)
  obtain ⟨w303567, w915672, h3⟩ := w315354 hH (k + 3)
  obtain ⟨w824431, w905775, h4⟩ := w605268 hH (k + 3)
  obtain ⟨w353047, w383179, h5⟩ := w711795 hH (k + 3)
  refine ⟨max (max w475049 w303567) (max w824431 w353047), max (max c0 (max c2 w915672)) (max w905775 w383179), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm w677183 hmn hi hσ w319248 w732630 hα0 w807648 w752513 w604799 w561876 w910240 hq hX
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w008947 : ∀ {m r : ℕ} {a : w354910 L} {δ δ' : ℝ}, δ ≤ δ' → E.w328791 m r δ a → E.w328791 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have w891789 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.w751549
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have w860464 : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm w677183 hmn
    hi hσ w319248 w732630 hα0 w807648 w752513 w604799 w561876 w910240 hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (w008947 (w891789 (le_max_of_le_left (le_max_left _ _))) hF)
  have w694113 := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (w008947 (w891789 (le_max_of_le_left (le_max_right _ _))) hF)
  have w033666 := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (w008947 (w891789 (le_max_of_le_right (le_max_left _ _))) hF)
  have w574061 := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (w008947 (w891789 (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end w920300.w541013

end
