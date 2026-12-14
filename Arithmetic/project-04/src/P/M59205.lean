module
public import P.M90154

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w778250 {p : ℕ} [Fact p.Prime] {x : ℂ}
    (hx : x ∈ w012249 p) : IsIntegral ℤ x := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hx

private lemma w462859 {p : ℕ} [Fact p.Prime]
    (P : Polynomial (w012249 p)) {z : ℂ} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (Polynomial.aeval z P) := by
  have hmem : Polynomial.aeval z P ∈ integralClosure ℤ ℂ := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (w778250 (P.coeff i).2)
      (Subalgebra.pow_mem _ hz _)
  exact hmem

theorem w350029 (hS : w356851) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (b : ℕ) (β : ι → ℕ → ℂ)
    (w063764 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι, ∀ i τ, F i (γ • τ) = F (e i) τ)
    (hβ : ∀ i n, β i n ∈ w012249 p) (w354342 : ∀ i, w899367 p b (F i) (β i))
    {τ₀ : ℍ} (hj : IsIntegral ℤ (w949631 τ₀)) (i : ι) : IsIntegral ℤ (F i τ₀) := by
  classical
  set s : Multiset ℂ := Finset.univ.val.map fun i => F i τ₀ with hs
  have he : ∀ k, IsIntegral ℤ (s.esymm k) := by
    intro k
    obtain ⟨P, -, -, hP⟩ := hS (w012249 p) ⊤ ι F p b (fun i n => ⟨β i n, hβ i n⟩)
      (Fact.out : p.Prime).pos w063764 (fun _ _ => Submodule.mem_top) (fun i τ => (w354342 i).2 τ) k
    rw [hs, hP τ₀]
    exact w462859 P hj
  have hlift : (s.map fun t => Polynomial.X - Polynomial.C t).prod ∈
      Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm]
    refine Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _ (Subsemiring.pow_mem _ ?_ _)
      (Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts _ _))
    · simpa using Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) (-1)
    · exact Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) ⟨_, he j⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t)
  refine isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2
    ⟨Polynomial.X - Polynomial.C (F i τ₀), Multiset.mem_map.2 ⟨F i τ₀, ?_, rfl⟩, by simp⟩)
  exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩

theorem w406443 (hT : w434199) {l : ℕ} (hl : l.Prime) {τ₀ : ℍ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀) :
    IsIntegral ℤ (w949631 τ₀) := by
  obtain ⟨γ, b, w655964⟩ := w579501 hl A hA
  obtain ⟨F, -, hlead, -, hF⟩ := hT.w688432 l hl
  have w308160 : 0 < l := hl.pos
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2)
  have w167635 : ∀ x ∈ w927908 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
    intro x hx
    simp only [w927908, Finset.mem_filter] at hx
    obtain ⟨-, hmul, -⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have h2 : 0 < x.2.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have w588651 : 0 < ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2).im := by
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      have := τ₀.im_pos
      positivity
    simp only [pt, ofComplex_apply_of_im_pos w588651]
  obtain ⟨x, hx, hK⟩ : ∃ x ∈ w927908 l,
      w893473 l b = !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
    cases b with
    | none => exact ⟨(l, 0, 1), by simp [w927908]; omega, by simp [w893473]⟩
    | some k => exact ⟨(1, k.val, l), by simp [w927908]; omega, by simp [w893473]⟩
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    have hx' := hx
    simp only [w927908, Finset.mem_filter] at hx'
    exact Nat.cast_ne_zero.2 (by omega)
  have w537968 : w949631 (pt x) = w949631 τ₀ := by
    rw [hT.w084097.2]
    refine ⟨γ, UpperHalfPlane.ext ?_⟩
    have hD : ((algebraMap ℤ ℝ (γ 1 0) : ℂ) * (pt x : ℂ) + (algebraMap ℤ ℝ (γ 1 1) : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) (pt x)
      simpa [UpperHalfPlane.denom] using this
    rw [coe_specialLinearGroup_apply, div_eq_iff hD, w167635 x hx]
    have e := w807303.2
    rw [w655964, hK] at e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
    linear_combination e
  have h0 : (F.map (Int.castRingHom ℂ)).eval (w949631 τ₀) = 0 := by
    rw [hF τ₀ pt w167635]
    exact Finset.prod_eq_zero hx (sub_eq_zero.2 w537968.symm)
  refine ⟨-F, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlead, neg_neg]
  · rw [Polynomial.eval₂_neg, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, h0, neg_zero]

end w387988
