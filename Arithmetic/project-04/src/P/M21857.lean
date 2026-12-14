import Mathlib
import P.M56801
import P.M70358
import P.M93317

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w823646

open MvPolynomial w733392.E w733392.G

theorem w306220 : w733392.X.w778853 := by
  intro F _ _ z δ ξ lam m hδ w871030 _ _ η hG w hw w314287 w687556 w795580 ht w685679
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have w592256 : Transcendental (w943568 z η) (η w) := w852330.w413278 z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (w943568 z η) {η w}) w871030 ≤ δ ^ 10 := by
    rw [w852330.w843001 z η w hw]
    simpa [w687699] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (w943568 z η) {η w}) w871030 := by
    apply FiniteDimensional.of_finrank_pos
    rw [w852330.w843001 z η w hw]
    exact Module.finrank_pos
  have w211270 : w314287.vars ⊆ w515026 z := by
    intro i hi
    have h1 := w687556.1.1 hi
    simp only [v746011, w515026, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have w818319 : w314287 ≠ 0 := by
    intro h
    apply w687556.1.2
    rw [h]
    simp
  set N := aeval (w852330.w221072 z η w) w314287 with hN
  have w015891 : Polynomial.aeval (η w) N = aeval η w314287 := w852330.w624457 z η w hw w314287 w211270
  have hNe : aeval η w314287 ≠ 0 := w852330.w847821 z η hind w314287 w211270 w818319
  have w595136 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← w015891, h, map_zero]
  have w070265 : N.natDegree ≤ δ ^ 14 := (w852330.w382541 z η w w314287).trans w795580
  let ι := {nu : AddValuation w871030 (WithTop ℤ) //
    (∃ π, w932045 (κ := w943568 z η) (η w) nu π) ∧ 0 < nu (aeval η w314287)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := w242163 (w943568 z η) w871030 (η w) w592256 hfin N (δ ^ 10) (δ ^ 14) w595136 w070265 hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [w015891]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have w179842 : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → w871030 := fun i => aeval η (lam i) with hx
  have w000881 : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : w312948 lam η = aeval x w085355 := by simp [w312948, w656543, w140923, w085355, w827330, w171756, hx]
  have w083233 : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : w871030) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : w943568 z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, w961853, w009678⟩ := w475880 w871030 ι (fun j => j.1) w083233 x (w543874 δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := w685679 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, w083233 j _ (Nat.factorial_ne_zero _), sub_zero, w000881] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [w000881]; exact w961853, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := w009678 ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [w000881, htx]
  exact ⟨h1, h2⟩

end w733392.X.w823646

namespace w733392.X

theorem w205506 : w778853 := w823646.w306220

end w733392.X
