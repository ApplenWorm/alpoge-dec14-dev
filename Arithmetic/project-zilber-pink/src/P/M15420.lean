module
public import P.M89507
public import P.M31533

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

open Classical in
theorem w509667 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D)
    (h3 : 3 * τ ≤ w453407)
    {t : ℝ} (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : v780494 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ w453407 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, w704569 (V (some γ)) Z) :
    ∃ y : w.W.M.F, w327685 y (w280600 w139207 T) ∧ dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
      k * w609311 n b j w501155 A₀ t - 2 * w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.v565840.w625229 (w904492.w004295 (OnePoint.infty : OnePoint L)) y (w280600 w139207 T) := by
  obtain ⟨y, hyI, w590547, w286368, w169087⟩ := w284673.w000348 hI h3 w038255 ht Z w512847 hΘ κ hκ A₀ w257781 hA
  refine ⟨y, hyI, w590547, ?_⟩
  have hap : ∀ v, D.g v 0 0 * w904492.w004295 (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * w904492.w004295 (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, w025540, w904492.w004295, Matrix.map_apply]
  let w120109 : w904492.v999155 w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (w904492.w004295 OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [w904492.w004295, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      w560302 := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.w560302 fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (w280600 w139207 T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := w886880 D w120109 (fun v => by simp [w120109]) (fun v => by simp [w120109])
    (fun v => by simp [w120109]) hp
  have hg := w169087 w120109 (fun v => by simp [w120109]) (fun v => by simp [w120109]) (fun v => by simp [w120109])
    (by simp [w120109]) (by simp [w120109]) (by simp [w120109])
  have hgl : w120109.g (Fin.last k) = w904492.w004295 OnePoint.infty := by simp [w120109]
  have w147078 : w120109.z (Fin.last k) = y := by simp [w120109]
  have w428503 : w120109.R (Fin.last k) = w280600 w139207 T := by simp [w120109]
  rw [hgl, w147078, w428503] at hci
  have hy0 : 0 ≤ w225675 y ^ 2 := sq_nonneg _
  linarith

end w883580.Field.v690086
