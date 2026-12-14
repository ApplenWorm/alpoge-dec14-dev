import P.M79214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : w166840 X n} {f : X → ℂ}

theorem w339571 (hs : V.Ω ⊆ U.Ω) (hΔ : ∀ x ∈ V.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0)
    (hp : ∀ j, V.w418478 fun x => U.p x j) (hinv : V.w418478 fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹)
    (hf : U.w418478 f) (hf' : V.w750543 f) : V.w418478 f := by
  obtain ⟨a, C, hC, h⟩ := (w822464 hf).exists
  obtain ⟨b, K, hK, hb⟩ := w628308 (U := V) (ι := Option (Option (Fin n)))
    (F := fun o x => o.elim 1 fun o => o.elim (MvPolynomial.eval (U.p x) U.Δ)⁻¹ (U.p x)) (by
      rintro (_ | _ | j)
      exacts [w268897 1, hinv, hp j])
  set N := a * (U.Δ.totalDegree + 1)
  set M := b * (V.Δ.totalDegree + 1)
  refine w978597 hf' (a := b * a + b * 2 * N) (m := M * a + M * 2 * N)
    (C := K ^ a * C * ((n + 1) * K ^ 2) ^ N) fun x hx => ?_
  have h0 := w754003 (V.p x)
  have h1 := w754003 (U.p x)
  have w313712 : ‖MvPolynomial.eval (V.p x) V.Δ‖ ^ b ≤ K * (1 + w142498 (V.p x)) ^ M := by simpa using hb none x hx
  have hi := hb (some none) x hx
  have hj : ∀ j, ‖MvPolynomial.eval (V.p x) V.Δ‖ ^ b * ‖U.p x j‖ ≤ K * (1 + w142498 (V.p x)) ^ M :=
    fun j => hb (some (some j)) x hx
  simp only [Option.elim] at hi
  set D := ‖MvPolynomial.eval (V.p x) V.Δ‖ ^ b with hD
  set B := K * (1 + w142498 (V.p x)) ^ M with hB
  have hw : D ^ 2 * (1 + w142498 (U.p x)) ≤ (n + 1) * B ^ 2 := by
    have hs : ∑ j, (D * ‖U.p x j‖) ^ 2 ≤ n * B ^ 2 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (D * ‖U.p x j‖) ^ 2) (B ^ 2) fun j _ => by
        gcongr
        exact hj j
    have h2 : D ^ 2 ≤ B ^ 2 := by gcongr
    simp only [mul_pow, ← Finset.mul_sum] at hs
    unfold w772194.w142498
    linarith
  have hfx : ‖f x‖ ≤ ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ^ a * (C * (1 + w142498 (U.p x)) ^ N) := by
    rw [norm_inv, inv_pow, le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (hΔ x hx)) a)]
    exact h x (hs hx)
  calc ‖MvPolynomial.eval (V.p x) V.Δ‖ ^ (b * a + b * 2 * N) * ‖f x‖
      ≤ ‖MvPolynomial.eval (V.p x) V.Δ‖ ^ (b * a + b * 2 * N) *
        (‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ^ a * (C * (1 + w142498 (U.p x)) ^ N)) := by gcongr
    _ = (D * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖) ^ a * C * (D ^ 2 * (1 + w142498 (U.p x))) ^ N := by
        simp only [hD, mul_pow, pow_add, pow_mul]
        ring
    _ ≤ B ^ a * C * ((n + 1) * B ^ 2) ^ N := by gcongr
    _ = _ := by
        simp only [hB, mul_pow, pow_add, pow_mul]
        ring

theorem w362890 {d : ℕ} {c : ℕ → ℂ} {u : ℂ} (h : ∑ k ∈ Finset.range (d + 1), c k * u ^ k = 0) :
    ‖c d‖ * ‖u‖ ≤ ∑ k ∈ Finset.range (d + 1), ‖c k‖ := by
  rw [Finset.sum_range_succ] at h ⊢
  have hS : 0 ≤ ∑ k ∈ Finset.range d, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt ‖u‖ 1 with hu | hu
  · nlinarith [norm_nonneg (c d)]
  have h1 : ‖c d‖ * ‖u‖ * ‖u‖ ^ d ≤ (∑ k ∈ Finset.range d, ‖c k‖) * ‖u‖ ^ d := by
    have h2 : ‖c d‖ * ‖u‖ ^ d ≤ ∑ k ∈ Finset.range d, ‖c k‖ * ‖u‖ ^ k := by
      rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_right h, norm_neg]
      exact norm_sum_le_of_le _ fun k _ => by rw [norm_mul, norm_pow]
    calc ‖c d‖ * ‖u‖ * ‖u‖ ^ d = ‖c d‖ * ‖u‖ ^ d * ‖u‖ := by ring
      _ ≤ (∑ k ∈ Finset.range d, ‖c k‖ * ‖u‖ ^ k) * ‖u‖ := by gcongr
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_assoc, ← pow_succ]
        gcongr
        exacts [hu.le, Finset.mem_range.1 hk]
  have := le_of_mul_le_mul_right h1 (by positivity)
  linarith [norm_nonneg (c d)]

end w439130.w705092.v776857
