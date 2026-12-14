module

public import P.M01572

@[expose] public section

noncomputable section
namespace w387988.w897473
open MvPolynomial
open scoped Polynomial

private lemma w090406 {R J : Type} [CommRing R] [DecidableEq J] (i : J) (n : ℕ)
    (p : MvPolynomial J R) :
    (aeval (fun m => if m = i then (X i : MvPolynomial J R) else 0) p).coeff
        (Finsupp.single i n) = p.coeff (Finsupp.single i n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [aeval_monomial, coeff_monomial]
    by_cases h : ∃ m, m ≠ i ∧ β m ≠ 0
    · obtain ⟨m, hm, hβ⟩ := h
      have hz : β.prod (fun a k => (if a = i then (X i : MvPolynomial J R) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hβ) (by simp [hm, zero_pow hβ])
      have w713276 : β ≠ Finsupp.single i n := by
        intro heq
        apply hβ
        rw [heq, Finsupp.single_apply]
        simp [Ne.symm hm]
      rw [hz, mul_zero]
      simp [w713276]
    · push Not at h
      have hβ : β = Finsupp.single i (β i) := by
        ext m
        by_cases hm : m = i
        · subst hm; simp
        · simp [Ne.symm hm, h m hm]
      rw [hβ, Finsupp.prod_single_index (by simp), ite_eq_left (rfl : i = i), algebraMap_eq,
        coeff_C_mul, coeff_X_pow]
      by_cases hk : Finsupp.single i (β i) = Finsupp.single i n
      · simp [hk]
      · simp [hk]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    exact congrArg₂ (· + ·) hp hq

private lemma w799919 {R A J : Type} [CommRing R] [Fintype J]
    (u : J → A → R) (i : J) (β : A →₀ ℕ) (r : R) :
    (aeval (fun a => ∑ j, C (u j a) * X j) (monomial β r)).coeff
        (Finsupp.single i (β.sum fun _ k => k)) = aeval (u i) (monomial β r) := by
  classical
  rw [← w090406 i, ← AlgHom.comp_apply, comp_aeval]
  have hL : ∀ a, aeval (fun m => if m = i then (X i : MvPolynomial J R) else 0)
      (∑ j, C (u j a) * X j) = C (u i a) * X i := by
    intro a
    simp [map_sum, mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [hL, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hc : (C r * ∏ a ∈ β.support, C (u i a) ^ β a : MvPolynomial J R) =
      C (r * ∏ a ∈ β.support, u i a ^ β a) := by
    simp [map_prod, map_pow, C_mul]
  rw [← mul_assoc, algebraMap_eq, hc, coeff_C_mul, coeff_X_pow]
  simp [Finsupp.sum]

private lemma w838310 {R A J : Type} [CommRing R] [Fintype J] (u : J → A → R) (i : J)
    {H : MvPolynomial A R} {n : ℕ} (hH : H.IsHomogeneous n) :
    (w578634 u H).coeff (Finsupp.single i n) = aeval (u i) H := by
  unfold w578634
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd := hH (mem_support_iff.1 hβ)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
  rw [← hd]
  exact w799919 u i β _

private lemma w948720 {F L A : Type} [Field F] [Field L] (z : w439130.V.v294081 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (w953457 z H).IsHomogeneous n := by
  unfold w953457
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have hd := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_apply]
  simpa [Finsupp.weight_apply, Finsupp.sum] using hd

private lemma w716302 {F L : Type} [Field F] [Field L] (z : w439130.V.v294081 L F) :
    z.val 0 = 0 := by
  unfold w439130.V.v294081.val
  split_ifs with h
  · exact map_zero z.φ
  · rfl

private lemma w927861 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {y : K} {H : ℝ} {O : v566686 F K} (hO : w712604 𝓑 y H O) (b : 𝓑.v185394) :
    𝓑.s b ∈ O.1 := by
  unfold v354052.s
  exact mul_mem (pow_mem (hO.2.2 _ (Or.inl rfl)).1 _)
    (hO.2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1

theorem w531257 : w617825 := by
  intro _ w762939 w004449 w647901 w512334 w867638 G hNF F K _ _ _ _ 𝓑 P₀ y g D₀ H q M _ _ P i hS hq hN hI _
  by_contra hcon
  push Not at hcon
  obtain ⟨P'⟩ := w647901 F K hS.w482450 𝓑.D (𝓑.v185394 ⊕ Empty)
  have hstab : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1 := fun j => (hq j).1
  obtain ⟨z₀, hz₀⟩ := w004449 F K 𝓑.D (𝓑.v185394 ⊕ Empty) P' (Sum.elim q Empty.elim)
    (by rintro (j | e); exacts [hstab j, e.elim])
  obtain ⟨j₀⟩ := hI
  obtain ⟨z', hz'⟩ := w004449 F K 𝓑.D (𝓑.v185394 ⊕ M) P (Sum.elim q fun _ => q j₀)
    (by rintro (j | m); exacts [hstab j, hstab j₀])
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => w927861 (hq j) b
  have w579418 : ∀ e ≤ Fintype.card 𝓑.v185394, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      aeval (fun a => v080867 (q j₀) (𝓑.s a)) (w953457 z₀ (w470916 P' e D)) = 0 := by
    intro e he D hD hD'
    have w107972 := (w867638 F K 𝓑 q M (fun _ => q j₀) P' z₀ P z' w512334 hstab hN hsq
      (fun _ => hsq j₀) hz₀ hz' e D (Finsupp.single i (D ^ 2))).2
    rw [w838310 _ i ((w762939 F K 𝓑 M P).2 e D).1, hcon e he D hD hD', w716302,
      w838310 _ i (w948720 z₀ ((w762939 F K 𝓑 Empty P').2 e D).1)] at w107972
    exact w107972.symm
  have w573381 := hNF F K 𝓑 P₀ y g D₀ H q P' z₀ hS hq hN hz₀
    (algebraMap F (AlgebraicClosure F) ∘ fun a => v080867 (q j₀) (𝓑.s a)) (by
      intro e he D hD hD'
      rw [MvPolynomial.aeval_algebraMap_apply, w579418 e he D hD hD', map_zero])
  apply hN.2.2
  refine Matrix.det_eq_zero_of_row_eq_zero j₀ fun b => ?_
  have := congrFun w573381 b
  simpa using this

end w387988.w897473
