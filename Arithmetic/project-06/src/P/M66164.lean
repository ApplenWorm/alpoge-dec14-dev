module
public import P.M03344
public import P.M65979
public import P.M56047

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.v734797
open MvPolynomial w351061 w439130.V.w618655
open Fintype (card)

namespace w874358

theorem w119297 {e M S L : ℝ} (w646646 : 0 ≤ M) (hM : M + 2 ≤ e) (w262360 : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL w262360 (by linarith)
  have w570746 : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have w728137 : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg w646646 w262360)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right w570746 (by linarith)

theorem w552000 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w229109 {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), w387988.w428660]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem w171959 (M g : ℕ) : M + 2 ≤ w439130.v734797.w429958 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end w874358

open w874358 in
theorem w020576 : w874358 := by
  classical
  intro w359813 w432456 γ ι κ F _ _ _ _ _ M g Y c hM hY w050337
  obtain ⟨y, n, P, hy, hl⟩ := w359813 γ ι κ F M g Y c hM hY w050337
  have w441559 := w171959 M g
  set e := w439130.v734797.w429958 M g
  have w795580 : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, w713276, w000881⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) w713276 w000881)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (w795580 l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (w439130.w966260.w451509.w121249.w983409 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (w795580 l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (w795580 l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have w107972 : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => w552000 _
  have w823810 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have w480414 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast w441559
  have w471838 := w119297 (Nat.cast_nonneg M) hM2 w823810 w480414 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, w713276, w000881⟩⟩ := hl l
    · have w147078 : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [w147078]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := w229109 hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have w428092 : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) w713276
      rw [← w428092] at hne'
      have w597734 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact w000881
      rw [← w428092] at w597734
      have hb := w432456 (γ ⊕ ι) K e (P l) c' (z l) hPb hne' w597734
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, w387988.w428660]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => w229109 (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := w471838
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((w107972 (Y i)).trans (hy i)).trans (map_zero _).symm

end w439130.v262029.w988133.v645707.v734797
