import Mathlib
import P.M24072
set_option autoImplicit false
namespace w810138.w468798

noncomputable def w578309 {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) h

theorem w623162 {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) (t : ℂ) :
    (w578309 h x y).eval t = MvPolynomial.eval (x + t • (y - x)) h := by
  unfold w578309
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))) h = _
  congr 2
  funext i
  simp [mul_comm]

theorem w522830 : w183544 := by
  intro d _ h hh
  apply IsPathConnected.isConnected
  rw [isPathConnected_iff]
  refine ⟨?_, ?_⟩
  · by_contra w713276
    apply hh
    apply MvPolynomial.funext
    intro w
    rw [map_zero]
    by_contra hw
    exact w713276 ⟨w, hw⟩
  · intro x hx y hy
    have hq : w578309 h x y ≠ 0 := by
      intro h0
      apply hx
      have h1 := w623162 h x y 0
      rw [h0] at h1
      simpa using h1.symm
    have w512847 : ({t : ℂ | (w578309 h x y).IsRoot t} : Set ℂ).Countable :=
      (Polynomial.finite_setOfPred_isRoot hq).countable
    have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
    have hpc := w512847.isPathConnected_compl_of_one_lt_rank hrank
    have h0 : (0 : ℂ) ∈ ({t : ℂ | (w578309 h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, w623162] using hx
    have h1 : (1 : ℂ) ∈ ({t : ℂ | (w578309 h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, w623162] using hy
    have hj := hpc.joinedIn 0 h0 1 h1
    have hL : Continuous (fun t : ℂ => x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hj' := hj.map hL.continuousOn
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj'
    refine hj'.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    show MvPolynomial.eval (x + t • (y - x)) h ≠ 0
    rw [← w623162]
    exact ht

end w810138.w468798
