module

public import P.M58285
public import P.M42143

@[expose] public section

namespace w883580.w129986.v406768

open NumberField

theorem w073644 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes => (w761053 L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w)) := by
  have hb : ∀ n, n.Prime → ‖(fun n => (w761053 L c n : ℂ)) n‖ ≤ 1 := by
    intro n _
    have h0 := (w001988 L).1 c n
    have h1 : w761053 L c n ≤ ∑ c', w761053 L c' n :=
      Finset.single_le_sum (fun c' _ => (w001988 L).1 c' n) (Finset.mem_univ c)
    have h2 := (w001988 L).2.1 n
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hs := w265192 hb hw
  rw [w872814] at hs
  refine (hs.comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : Nat.Primes → ℕ))).congr
    fun p => ?_
  simp [Function.comp, LSeries.term_of_ne_zero p.2.ne_zero, w392381, p.2, Complex.cpow_neg,
    div_eq_mul_inv]

end w883580.w129986.v406768

namespace w883580.w129986

open NumberField

theorem w933285 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → w238839 (w761053 L) (w844987 L) δ)
    (φ : (L ≃ₐ[ℚ] L) → ℂ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes,
          ((∑ c, φ c * (w761053 L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) -
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  choose u hu using fun c => w493617 L h c
  refine ⟨fun w => ∑ c, φ c * u c w, ?_, fun w hw => ?_⟩
  · exact DifferentiableOn.fun_sum fun c _ => (hu c).1.const_mul (φ c)
  · have e1 : ∑ c, φ c * (1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1)) =
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
      rw [← Finset.sum_mul]
      ring
    have e2 : ∑ c, φ c * ∑' p : Nat.Primes,
          (w761053 L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        ∑' p : Nat.Primes,
          ((∑ c, φ c * (w761053 L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun c _ =>
        (v406768.w073644 L c hw).mul_left (φ c)]
      refine tsum_congr fun p => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    simp only [fun c => (hu c).2 w hw, mul_sub, Finset.sum_sub_distrib, e1, e2]

end w883580.w129986
