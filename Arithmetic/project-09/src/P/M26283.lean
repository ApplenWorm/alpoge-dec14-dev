module

public import P.M01207
public import P.M84580
import P.M94317
import P.M59742

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w913560
variable {R : w913560} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w475984 {Z Z₂ : σ → w453644} {z} (h : R.v490046 Z z) (h₂ : R.v490046 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.v341837 (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → w453644, (∀ α, R.v341837 (Q α) (Z α) (Z₃ α) ∧ R.v341837 (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.v490046 (s.piecewise Z₃ Z) z ∧ R.v490046 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, w591178, w512847, w369588⟩ := w046331.w700225 h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨w591178 α, w046331.w021584 (w046331.v660856 (hc α)) (w591178 α)⟩,
    fun s => ⟨w512847 s s.subset_univ, w369588 s s.subset_univ⟩⟩

end w913560

namespace w678855
variable {R : w913560} (W : w678855 R)

theorem w027821 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → w453644}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) → W.w767388 𝔖 P → (∀ α, v298554 R 𝔖 (z α)) → R.v490046 Z z →
      R.v490046 Z₂ z → (∀ α, R.v341837 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (w308083 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (w308083 o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [w046331.w122926 (32 * R.n * T * W.w020316) (64 * R.n ^ 2 * W.w020316)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.w020316))) hη] with r ⟨δ, w522544, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, w591178, hC⟩ := w913560.w475984 h h₂ _ (fun α => w262676.w903420 hP (h.2.1 α) (k α)) hc
  have w472162 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.w020316 ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.w020316)) = √(Fintype.card σ * (T ^ 2 * W.w020316)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := w046331.w852496 W hP hg hz o k (fun s => (hC s).1) (fun α => (w591178 α).1) hk w522544 w472162 (by positivity) he
  have right := w046331.w852496 W hP hg hz o k (fun s => (hC s).2) (fun α => (w591178 α).2) hk w522544 w472162 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end w678855
end w357961.w075803
