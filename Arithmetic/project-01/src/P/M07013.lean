import P.M99734
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.B w675311.C w675311.K.v893965

namespace w675311.L

theorem w013914 : w725441 → w601043 → w026782 → F.w818322 → G.w655487 → G.w873875 → G.w310076 → G.w147839 →
    w300371.w206673 := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, w130284⟩ w173738 am w592866 ge w794211
  refine ⟨fun σ => f σ + g σ, ((o.w382273 _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ w341306.w063834.v966035 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * w341306.w063834.v966035 S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * w341306.w063834.v966035 S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have w113447 : ∀ I : Ideal (v288669 N K), w335229.w692003 n d I → w335229.w774226 n S I → w785506.v407544 n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, w173738 N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := w130284 _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.w366866 am w592866 ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := w794211 N K {I | w124916.w833705 n d I ∧ w335229.w774226 n S I} T fun I k => h I (w113447 I (gen I k.1) k.2)
  refine ⟨fun I i k => v342601.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (w113447 I i k)), ⟨T, c', fun I i k => h I (w113447 I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end w675311.L
