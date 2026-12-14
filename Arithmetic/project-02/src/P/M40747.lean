import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w811363

theorem w806235 {X : Type} {n : ℕ} (U : w166840 X n) (m : ℕ) (x : X) :
    U.v434556 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + w142498 (U.p x) := by
    have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [w166840.v434556, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    w166840.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end w811363

theorem w811363 : w396290 := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.w998366 n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < v728589 (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [v728589, w142498]
  obtain ⟨F, hF, hF0, w203289, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have w252643 : F ∈ U.v179057 φ := by
    have hd : U.v434556 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (w811363.w806235 U (n + 1))
    show F ∈ U.v124024 _
    rw [← hd]
    exact hF
  have w398641 : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ w398641 F w252643
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with w730680
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have w713276 : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have w477261 := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.v832321 (φ + (c' : ℝ) • U.α) := by
    rw [← w477261]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, w730680, hF0, mul_one, hk]
    exact inv_mul_cancel₀ w713276
  · intro x hx w288221
    simp only [Pi.smul_apply, smul_eq_mul, w730680, w203289 x hx w288221, mul_zero]

end w439130.w705092.v028199
