import Mathlib

namespace w277889

open MvPolynomial

theorem w142117 {A R : Type} [CommRing A] [IsDomain A] [CharZero A] [CommRing R] [IsDomain R]
    [Algebra A R] (inj : Function.Injective (algebraMap A R)) {x : R} {P : Polynomial A} (hP : P ≠ 0)
    (hx : Polynomial.aeval x P = 0) :
    ∃ (Q : Polynomial A) (D : A), Q.natDegree ≤ P.natDegree ∧ Polynomial.aeval x Q = 0 ∧ D ≠ 0 ∧
      Polynomial.aeval x Q.derivative ∣ algebraMap A R D := by
  classical
  have ex : ∃ n, ∃ Q : Polynomial A, Q ≠ 0 ∧ Polynomial.aeval x Q = 0 ∧ Q.natDegree = n := ⟨_, P, hP, hx, rfl⟩
  obtain ⟨Q, hQ, hQx, hn⟩ := Nat.find_spec ex
  have least : ∀ S : Polynomial A, S ≠ 0 → Polynomial.aeval x S = 0 → Q.natDegree ≤ S.natDegree :=
    fun S h1 h2 => hn ▸ Nat.find_min' ex ⟨S, h1, h2, rfl⟩
  have pos : Q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hQx hQ
    rw [Polynomial.aeval_C] at hQx
    exact hQ (by rw [inj (hQx.trans (map_zero _).symm), map_zero])
  have ne : Polynomial.aeval x Q.derivative ≠ 0 := fun h =>
    absurd (least _ (fun h0 => pos (Polynomial.derivative_eq_zero.1 h0)) h)
      (not_le.2 (Polynomial.natDegree_derivative_lt pos))
  have w846424 : IsAlgebraic A x := ⟨P, hP, hx⟩
  have alg : ∀ S : Polynomial A, IsAlgebraic A (Polynomial.aeval x S) := by
    intro S
    induction S using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (isAlgebraic_algebraMap a).mul (w846424.pow n)
  obtain ⟨D, hD, hdvd⟩ := (alg _).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  exact ⟨Q, D, least P hP hx, hQx, hD, hdvd⟩

theorem w224059 {ι τ : Type} [Fintype ι] (w : (ι → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    ∃ ψ : MvPolynomial τ ℂ →+* MvPolynomial ι ℂ, ∀ p, (eval p).comp ψ = eval (w p) := by
  classical
  refine ⟨eval₂Hom C fun t => ∑ i, X i * C (w (fun j => if i = j then 1 else 0) t), fun p => ?_⟩
  refine MvPolynomial.ringHom_ext (fun a => by simp) fun t => ?_
  rw [LinearMap.pi_apply_eq_sum_univ w p]
  simp

theorem w648147 {ι τ : Type} [Fintype ι] [Fintype τ] {T : Set (ι → ℂ)} (w : (ι → ℂ) →ₗ[ℂ] (τ → ℂ)) {r : ℕ}
    (prime : ∀ G H : MvPolynomial ι ℂ, (∀ p ∈ T, eval p (G * H) = 0) →
      (∀ p ∈ T, eval p G = 0) ∨ ∀ p ∈ T, eval p H = 0)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0)
    (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) {f : ι} (hf : ∃ p ∈ T, p f ≠ 0) :
    ∃ (D : MvPolynomial τ ℂ) (P : ι → Polynomial (MvPolynomial τ ℂ)), D ≠ 0 ∧ (∀ i, (P i).natDegree ≤ r) ∧
      (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧ ∀ p ∈ closure T, eval (w p) D ≠ 0 →
        p f ≠ 0 ∧ ∀ i, (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := w224059 w
  have hψ' : ∀ p q, eval p (ψ q) = eval (w p) q := fun p q => by rw [← hψ p]; rfl
  have w000881 : ∀ p i (Q : Polynomial (MvPolynomial τ ℂ)),
      eval p (Q.eval₂ ψ (X i)) = Q.eval₂ (eval (w p)) (p i) := fun p i Q => by
    rw [Polynomial.hom_eval₂, hψ, eval_X]
  let I : Ideal (MvPolynomial ι ℂ) := RingHom.ker (RingHom.pi fun p : T => eval p.1)
  have mem : ∀ G, G ∈ I ↔ ∀ p ∈ T, eval p G = 0 := fun G => by
    simp [I, RingHom.mem_ker, funext_iff]
  obtain ⟨p₀, hp₀, hf₀⟩ := hf
  have : I.IsPrime := ⟨fun h => by simpa using (mem 1).1 (h ▸ Submodule.mem_top) p₀ hp₀,
    fun {G H} h => by rw [mem, mem]; exact prime G H ((mem _).1 h)⟩
  let : Algebra (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I) := ((Ideal.Quotient.mk I).comp ψ).toAlgebra
  have w789970 : ∀ q, algebraMap (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I) q = Ideal.Quotient.mk I (ψ q) :=
    fun _ => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [w789970, Ideal.Quotient.eq_zero_iff_mem, mem] at hq
    exact free q fun p hp => by rw [← hψ', hq p hp]
  have hae : ∀ i (Q : Polynomial (MvPolynomial τ ℂ)),
      Polynomial.aeval (Ideal.Quotient.mk I (X i)) Q = Ideal.Quotient.mk I (Q.eval₂ ψ (X i)) := fun i Q => by
    rw [Polynomial.hom_eval₂]; rfl
  have pass : ∀ G q, Ideal.Quotient.mk I G ∣ algebraMap (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I) q →
      ∀ p ∈ closure T, eval (w p) q ≠ 0 → eval p G ≠ 0 := by
    rintro G q ⟨H, hH⟩ p hp hq hG
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective H
    rw [w789970, ← map_mul, Ideal.Quotient.eq, mem] at hH
    have h : closure T ⊆ {p | eval p (ψ q - G * H) = 0} :=
      closure_minimal hH (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    have h' : eval p (ψ q - G * H) = 0 := h hp
    rw [map_sub, map_mul, hG, zero_mul, sub_zero, hψ'] at h'
    exact hq h'
  have rel : ∀ i, ∃ P : Polynomial (MvPolynomial τ ℂ), P ≠ 0 ∧ P.natDegree ≤ r ∧
      Polynomial.aeval (Ideal.Quotient.mk I (X i)) P = 0 := by
    intro i
    obtain ⟨P, hP, hr, hz⟩ := dep (LinearMap.pi fun o : Option τ =>
      o.elim (LinearMap.proj i) fun t => (LinearMap.proj t).comp w)
    refine ⟨optionEquivLeft ℂ τ P, by simpa using hP, ?_, ?_⟩
    · rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans hr.totalDegree_le
    · rw [hae, Ideal.Quotient.eq_zero_iff_mem, mem]
      intro p hp
      rw [w000881, ← Polynomial.eval_map, ← optionEquivLeft_elim_eval, ← hz p hp]
      congr 2
      funext o
      cases o <;> rfl
  choose P₀ hP₀ hr₀ hz₀ using rel
  choose P D w795580 hz hD hdvd using fun i => w142117 inj (hP₀ i) (hz₀ i)
  have w636690 : Ideal.Quotient.mk I (X f) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mem]
    exact fun h => hf₀ (by simpa using h p₀ hp₀)
  obtain ⟨E, hE, w426862⟩ := IsAlgebraic.exists_nonzero_dvd ⟨P₀ f, hP₀ f, hz₀ f⟩
    (mem_nonZeroDivisors_of_ne_zero w636690)
  refine ⟨E * ∏ i, D i, P, mul_ne_zero hE (Finset.prod_ne_zero_iff.2 fun i _ => hD i),
    fun i => (w795580 i).trans (hr₀ i), fun p hp i => ?_, fun p hp h => ?_⟩
  · have h := hz i
    rw [hae, Ideal.Quotient.eq_zero_iff_mem, mem] at h
    rw [← w000881, h p hp]
  · rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
    refine ⟨by simpa using pass _ _ w426862 p hp h.1, fun i => ?_⟩
    rw [← w000881]
    exact pass _ _ (hae i _ ▸ hdvd i) p hp (h.2 i (Finset.mem_univ i))

end w277889
