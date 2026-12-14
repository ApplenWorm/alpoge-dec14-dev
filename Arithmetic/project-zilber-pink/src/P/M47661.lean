import Mathlib
import P.M83926

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 w581521.w406886 Matrix

theorem w433631 {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : w123946 R x) (l : R ≤ R') : w123946 R' x := by
  obtain ⟨P, p0, p1, p2, w042049⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), w042049⟩

theorem w540078 (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem w068279 : w019768 := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨w570428, c2⟩, a2⟩
  have l := w540078 R
  unfold w524132 at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(w066048 D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (w221971 D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (w221971 D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (w221971 D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [w066048, w932835, Sum.elim_inl, Sum.elim_inr, w970106, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (w221971 D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : v405338.e (K := ℝ) (w184345 D D').y₀ (w221971 D.n D'.n (.inl i), u) = v405338.e (K := ℝ) D.y₀ (i, u) := by
        show w426023 D.y₀ D'.y₀ (w221971 D.n D'.n (.inl i)) = D.y₀ i
        rw [w932835]; rfl
      rw [e]
      exact w433631 (a1 (i, u)) (by omega)
    · have e : v405338.e (K := ℝ) (w184345 D D').y₀ (w221971 D.n D'.n (.inr i), u) = v405338.e (K := ℝ) D'.y₀ (i, u) := by
        show w426023 D.y₀ D'.y₀ (w221971 D.n D'.n (.inr i)) = D'.y₀ i
        rw [w932835]; rfl
      rw [e]
      exact w433631 (a2 (i, u)) (by omega)

end w399838.w651187
