module
public import P.M06366
public import P.M54213
public import P.M26682

@[expose] public section

noncomputable section
namespace w439130.w056610.w752253
open w351061

private theorem w318473 (P : Pair) (u : Fin P.n → P.K) :
    P.w965591 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.w107538 j (u i)).det := by
  rw [Pair.w965591, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem w921803 (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.w107538 j (u i) = P.w107538 j (P.x (σ₀ i) / P.x b)) :
    P.w965591 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.w107538 j (P.x (σ₀ i) / P.x b)).det := by
  rw [w318473]
  simp only [hdu]

theorem w631068 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.w107538 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.w107538 j (u i) = P.w107538 j (P.x (σ₀ i) / P.x b)) : P.w965591 u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [w921803 P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem w968333 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (w645331 : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.w107538 j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.w107538 j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.w107538 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.w107538 j (u i) = P.w107538 j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.w667821 b, O.valuation s = 1 ∧ s * w i ∈ P.w667821 b) :
    P.w965591 w / P.w965591 u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => w764936 P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, w221939⟩ := hws i
    exact w809607 O (fun l => P.x l / P.x b) hA hs hs₁ w221939 (hw i)
  choose C w731079 hC using hc
  have w976717 : P.w965591 w = (Matrix.of fun i j => ∑ l, C i l * P.w107538 j (P.x l / P.x b)).det := by
    rw [Pair.w965591]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.w107538 j)
  have hmem :=
    w353496 O (fun l j => P.w107538 j (P.x l / P.x b)) σ₀ w645331 h₀ C w731079
  have w728137 : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [w976717, w921803 P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem w728137 hmem

end w439130.w056610.w752253
