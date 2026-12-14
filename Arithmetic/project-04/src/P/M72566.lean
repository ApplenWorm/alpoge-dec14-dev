import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Complex.Basic

noncomputable section

open Matrix Submodule

namespace w439130.w772194.v795747.w337283

variable {R P N n : ℕ}

theorem w486297 (A : Matrix (Fin R) (Fin (n + 1)) ℂ)
    (Q : Matrix (Fin (n + 1)) (Fin P) ℂ)
    {L : Matrix (Fin (n + 1)) (Fin R) ℂ} {Q' : Matrix (Fin P) (Fin (n + 1)) ℂ} (hL : L * A = 1)
    (hQ : Q * Q' = 1) {t : ℂ} (ht : t ≠ 0) : (t • (A * Q)).rank = n + 1 := by
  have hc : t ∈ nonZeroDivisors ℂ := mem_nonZeroDivisors_of_ne_zero ht
  rw [rank_smul_of_mem_nonZeroDivisors _ hc]
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_le_width A)) ?_
  have h1 : L * (A * Q) * Q' = 1 := by
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul, hQ]
  calc n + 1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).rank := by simp
    _ = (L * (A * Q) * Q').rank := by rw [h1]
    _ ≤ (L * (A * Q)).rank := rank_mul_le_left _ _
    _ ≤ (A * Q).rank := rank_mul_le_right _ _

theorem w218148 {A : Matrix (Fin R) (Fin (n + 1)) ℂ}
    {Q : Matrix (Fin (n + 1)) (Fin P) ℂ}
    {Q' : Matrix (Fin P) (Fin (n + 1)) ℂ} (hQ : Q * Q' = 1) {t : ℂ} (ht : t ≠ 0) {c : Fin R → ℂ}
    (h : c ᵥ* (t • (A * Q)) = 0) : c ᵥ* A = 0 := by
  rw [vecMul_smul, ← vecMul_vecMul] at h
  have h' : c ᵥ* A ᵥ* Q = 0 := by
    rcases smul_eq_zero.mp h with h | h
    · exact absurd h ht
    · exact h
  calc c ᵥ* A = c ᵥ* A ᵥ* (Q * Q') := by rw [hQ, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, h', zero_vecMul]

theorem w994286 {A : Matrix (Fin R) (Fin (n + 1)) ℂ}
    {L : Matrix (Fin (n + 1)) (Fin R) ℂ}
    (hL : L * A = 1) (r : Fin (n + 1) → ℂ) : ∃ c, c ᵥ* A = r :=
  ⟨r ᵥ* L, by rw [vecMul_vecMul, hL, vecMul_one]⟩

theorem w475869 {T : (Fin N → ℂ) → Prop}
    (hex : ∃ B : Fin (n + 1) → Fin N → ℂ, (∀ a, T (B a)) ∧ LinearIndependent ℂ B)
    (w477261 : ∀ B : Fin (n + 1) → Fin N → ℂ, (∀ a, T (B a)) → LinearIndependent ℂ B →
      ∀ V, T V → V ∈ span ℂ (Set.range B))
    {w : Fin (n + 1) → Fin N → ℂ} (hw : ∀ i, T (w i)) :
    (∀ V, T V → ∃ r : Fin (n + 1) → ℂ, ∑ i, r i • w i = V) ↔ LinearIndependent ℂ w := by
  constructor
  · intro h
    obtain ⟨B, w618193, hB⟩ := hex
    have hle : span ℂ (Set.range B) ≤ span ℂ (Set.range w) := by
      rw [span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨r, hr⟩ := h (B a) (w618193 a)
      exact (mem_span_range_iff_exists_fun ℂ).mpr ⟨r, hr⟩
    rw [linearIndependent_iff_card_eq_finrank_span]
    refine le_antisymm ?_ (finrank_range_le_card w)
    calc Fintype.card (Fin (n + 1)) = Module.finrank ℂ (span ℂ (Set.range B)) :=
          (finrank_span_eq_card hB).symm
      _ ≤ (Set.range w).finrank ℂ := Submodule.finrank_mono hle
  · intro hind V hV
    exact (mem_span_range_iff_exists_fun ℂ).mp (w477261 w hw hind V hV)

theorem w644187 {ι : Type} {w : ι → Fin N → ℂ} (hw : LinearIndependent ℂ w)
    (a : ι → ℂ) : LinearIndependent ℂ (fun i => a i • w i) ↔ ∀ i, a i ≠ 0 := by
  constructor
  · intro h i hi
    exact h.ne_zero i (by simp [hi])
  · intro h
    have := hw.units_smul fun i => Units.mk0 (a i) (h i)
    convert this using 1
    ext i l
    simp [Units.smul_def]

theorem w053714 {m : ℕ} {u : Fin N → ℂ} {w : Fin m → Fin N → ℂ} (b : Fin N)
    (hu : u b = 1) (hw0 : ∀ i, w i b = 0) (hw : LinearIndependent ℂ w) :
    LinearIndependent ℂ (Fin.cons u w : Fin (m + 1) → Fin N → ℂ) := by
  rw [linearIndependent_finCons]
  refine ⟨hw, fun hmem => ?_⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hmem
  have := congrFun hc b
  simp [Finset.sum_apply, hw0, hu] at this

end w439130.w772194.v795747.w337283
