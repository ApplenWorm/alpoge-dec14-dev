module

public import P.M21109
public import P.M90871
public import P.M03196
public import P.M42143

@[expose] public section

namespace w883580.w129986

open NumberField

theorem w822525 (hB : w110701) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, w453590⟩ := w933285 (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (w682963 N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, w682963 N χ c * (w761053 (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have w348293 : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have w128625 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have w307406 : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have w237598 : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd w128625 h; omega
    have w105227 : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd w348293 (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [w808760 N χ hp w237598 w105227, sub_self]
  have hdiff := w398077 w307406
  refine ⟨fun w => G w - LSeries (w883580.w392381 g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have w211822 : LSeriesSummable (w883580.w392381 f₂) w := by
    have h := w883580.w265192 (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, w883580.w392381, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have w880711 : LSeriesSummable (w883580.w392381 g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, w883580.w294943 w307406 hn]
  have hsplit : w883580.w392381 f₁ = w883580.w392381 f₂ + w883580.w392381 g := by
    funext n
    simp only [w883580.w392381, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := w883580.w024507 f₁ w
  have h₂ := w883580.w024507 f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (w883580.w392381 g) w = _
  rw [w453590 w hw, w303333 hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add w211822 w880711]
  ring

end w883580.w129986
