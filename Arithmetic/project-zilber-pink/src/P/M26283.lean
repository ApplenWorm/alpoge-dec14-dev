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
  obtain ⟨C, -, hC, h1, h2⟩ := w046331.w700225 h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, w046331.w021584 (w046331.v660856 (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end w913560

namespace w678855
variable {R : w913560} (W : w678855 R)

theorem w027821 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → w453644},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) → W.w767388 𝔖 P → (∀ α, v298554 R 𝔖 (z α)) →
      R.v490046 Z z → R.v490046 Z₂ z → (∀ α, R.v341837 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (w308083 o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (w308083 o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [w046331.w122926 (32 * R.n * T * W.w020316) (64 * R.n ^ 2 * W.w020316)
    (M := √(N * (T ^ 2 * W.w020316))) (by positivity) hη] with r ⟨δ, w522544, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have w513829 := (R.w513829.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, w916030⟩ := w913560.w475984 h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [w262676.w903420 hP (h.2.1 α) ⌊r * T⌋₊, hP, w513829] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.w020316)) = √(N * (T ^ 2 * W.w020316)) * r := by
    rw [show N * ((r * T) ^ 2 * W.w020316) = N * (T ^ 2 * W.w020316) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (w046331.w852496 W hP hg hz o k (fun s => (w916030 s).1)
    (fun α => (hc₃ α).1) hk w522544 (by linarith) (by positivity) (hs ▸ he))
    (w046331.w852496 W hP hg hz o k (fun s => (w916030 s).2) (fun α => (hc₃ α).2) hk w522544
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end w678855
end w357961.w075803
