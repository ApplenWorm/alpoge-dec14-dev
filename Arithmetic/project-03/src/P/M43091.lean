module
public import P.M53656

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]
variable {x y : L} {G : k[X][Y]}

theorem w309741.w165018 (h : w309741 x y G) (hd : w856334 G.natDegree G)
    (hx : w903725 k x) {m : ℕ} {w : L} (hw : w ∈ w169090 ((m : ℤ) • (w269440 k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ w856334 (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.v245173
  have := hx.2
  have w143865 := h.v708298
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := w678845 hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.w722859
  have w159613 := h.v980292
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ w169090 (((G.natDegree : ℤ) - j) • (w269440 k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := w749013 hx0 hy (w030161 (hd.w568967 j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ w169090 (((G.natDegree : ℤ) - 1 - i) • (w269440 k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, w159613, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert w491780 (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      w169090 (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (w269440 k x)⁻) := by
    intro i
    convert w491780 hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ w902579 using fun i => w200143 hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine w856334.v078602 _ fun i _ => ((w030161 (hQ i)).mul (w914944.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.w417036.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [w159613, derivative_map, w010648]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, w902579,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end w439130.w250134
