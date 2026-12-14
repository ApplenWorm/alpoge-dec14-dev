module
public import P.M97251
public import P.M53704

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem w915045 {D n : ℕ} {u : K} (hu : η.v702672 D u) (hn : η.v838020 ≤ n) :
    ∃ (z : Fin η.v838020 → ℂ) (a₀ : Fin η.v838020), η.v232916 v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.v838020 → ∀ M : ℝ, (∀ i, v ((η.w021049 (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.w672627 (v := v) (B := B) u
  have hmem := hφ₀
  simp only [v566686, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, w095346, w951797⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := w583441 η v.embedding (w113974 j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ w951797
  have w557215 : ∀ a, φ a ∈ η.v566686 v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 w095346) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact w064749 (w557215 a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.w021049 (u ^ (j + 1))).map v.embedding).eval (v272779 j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have w795580 : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine w913900 ((natDegree_map_le).trans (hb.w336522.trans w795580)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem w444527 {D n : ℕ} {u : K} (hu : η.v702672 D u) (hn : η.v838020 ≤ n) {A : ℝ}
    (h : ∀ j, j < η.v838020 → ∀ i, v ((η.w021049 (u ^ (j + 1))).coeff i) ≤ A) :
    η.v232916 v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := w915045 (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.v065462 0)
  rw [hsup]
  refine (w464305 z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem w064253 {D n : ℕ} {u : K} (hu : η.v702672 D u) (hn : η.v838020 ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.v838020 → ∀ i, v ((η.w021049 (u ^ (j + 1))).coeff i) ≤ δ * η.v232916 v B u ^ j) :
    η.v232916 v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := w915045 (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.v065462 0).trans (by simp))
  rw [hsup]
  refine (w609191 z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.v838020 := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end w439130.w250134
