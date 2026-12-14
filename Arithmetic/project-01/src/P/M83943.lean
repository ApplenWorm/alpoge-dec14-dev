import Mathlib
set_option autoImplicit false

namespace w675311.F.w447294
open MvPolynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {k : Type} [Field k]
theorem v989340 (f : MvPolynomial (Fin N) k) (m : ℕ) : (DirectSum.decompose (homogeneousSubmodule (Fin N) k) f m : MvPolynomial (Fin N) k) = homogeneousComponent m f := decomposition.decompose'_apply f m
theorem v537254 {I P : Ideal (MvPolynomial (Fin N) k)} (hI : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (p : P.IsPrime) (le : I ≤ P) :
    ∃ Q : Ideal (MvPolynomial (Fin N) k), Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ ∀ f ∈ Q, ∀ m, homogeneousComponent m f ∈ Q := by
  refine ⟨(P.homogeneousCore (homogeneousSubmodule (Fin N) k)).toIdeal, p.homogeneousCore, fun f o => ?_, P.toIdeal_homogeneousCore_le _, fun f o m => ?_⟩
  · rw [← sum_homogeneousComponent f]
    exact sum_mem fun m _ => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m, homogeneousComponent_mem m f⟩ (le (hI f o m))
  · rw [← v989340]
    exact (P.homogeneousCore _).isHomogeneous m o
theorem w668169 (a f : MvPolynomial (Fin N) k) (e m : ℕ) : homogeneousComponent e a * homogeneousComponent m f = homogeneousComponent (e + m) (a * homogeneousComponent m f) := by
  rw [← v989340 a, ← v989340 (a * _)]
  exact (DirectSum.coe_decompose_mul_add_of_right_mem _ (homogeneousComponent_mem m f)).symm
theorem v345744 {A : Type} [CommRing A] [IsNoetherianRing A] {I P : Ideal A} (φ : A →+* k) (h : ∀ f ∈ P, ∃ h, φ h ≠ 0 ∧ h * f ∈ I) : ∃ h ∈ I.colon P, φ h ≠ 0 := by
  obtain ⟨r, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian P)
  choose h h0 h1 using fun i => h (s i) (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨∏ i, h i, Submodule.mem_colon.2 fun f o => ?_, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 o
  rw [smul_eq_mul, Finset.mul_sum]
  exact sum_mem fun i _ => Ideal.mem_of_dvd _ (mul_dvd_mul (Finset.dvd_prod_of_mem h (Finset.mem_univ i)) (dvd_mul_left _ _)) (h1 i)
theorem v044035 [IsAlgClosed k] {I : Ideal (MvPolynomial (Fin N) k)} (hI : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I)
    (loc : ∀ y ≠ 0, (∀ f ∈ I, eval y f = 0) → ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval y h ≠ 0 ∧ h * f ∈ I) {x : Fin N → k} (x0 : x ≠ 0) (hx : ∀ f ∈ I, eval x f = 0) :
    ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧ (∀ f ∈ P, ∀ m, homogeneousComponent m f ∈ P) ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
      ∃ (e : ℕ) (a : Fin N → MvPolynomial (Fin N) k), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, a l * f ∈ I := by
  have law : ∀ y (P : Ideal (MvPolynomial (Fin N) k)), (∀ f, f ∈ P ↔ ∃ h, eval y h ≠ 0 ∧ h * f ∈ I) → I ≤ P ∧ ∀ Q : Ideal (MvPolynomial (Fin N) k), Q.IsPrime → I ≤ Q → (∀ f ∈ Q, eval y f = 0) → P ≤ Q :=
    fun y P h => ⟨fun f m => (h f).2 ⟨1, by simp, by simpa⟩, fun Q q l z f m => ((h f).1 m).elim fun g t => (q.mem_or_mem (l t.2)).resolve_left fun o => t.1 (z g o)⟩
  obtain ⟨P, p, hP⟩ := loc x x0 hx
  obtain ⟨le, w544947⟩ := law x P hP
  have z : ∀ f ∈ P, eval x f = 0 := w544947 (RingHom.ker (eval x)) (RingHom.ker_isPrime _) hx fun _ => id
  obtain ⟨Q, q, l, c, hQ⟩ := v537254 hI p le
  have hom : ∀ f ∈ P, ∀ m, homogeneousComponent m f ∈ P := fun f t m => c (hQ f (w544947 Q q l (fun f o => z f (c o)) t) m)
  refine ⟨P, p, hom, le, (Function.ne_iff.1 x0).imp fun l n m => n (by simpa using z _ m), ?_⟩
  have : ∀ l, ∀ᶠ e in atTop, X l ^ e ∈ P ⊔ I.colon P := fun l => by
    obtain ⟨e, he⟩ : X l ∈ (P ⊔ I.colon P).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro y m
      rw [aeval_X]
      by_contra n
      have zy : ∀ f ∈ P, eval y f = 0 := fun f o => m f (Ideal.mem_sup_left o)
      obtain ⟨P', p', hP'⟩ := loc y (fun e => n (congrFun e l)) fun f o => zy f (le o)
      obtain ⟨le', mn'⟩ := law y P' hP'
      obtain ⟨h, h1, h0⟩ := v345744 (eval y) fun f o => (hP' f).1 (w544947 P' p' le' (fun f o => z f (mn' _ p le zy o)) o)
      exact h0 (m h (Ideal.mem_sup_right h1))
    exact (eventually_ge_atTop e).mono fun _ => Ideal.pow_mem_of_pow_mem _ he
  obtain ⟨e, he⟩ := (eventually_all.2 this).exists
  choose b hb a ha s using fun l => Submodule.mem_sup.1 (he l)
  refine ⟨e, fun l => homogeneousComponent e (a l), fun l => ⟨homogeneousComponent_isHomogeneous _ _, ?_, fun f o => ?_⟩⟩
  · rw [← homogeneousComponent_eq_self (isHomogeneous_X_pow l e), ← map_sub, ← s, add_sub_cancel_right]
    exact hom _ (hb l) e
  · rw [← sum_homogeneousComponent f, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    rw [w668169]
    exact hI _ (Submodule.mem_colon.1 (ha l) _ (hom f o m)) _
end w675311.F.w447294
