import P.M99734
import P.M02018
import P.M91868
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module w675311.B w675311.C

namespace w675311.L

open Classical w675311.C.w678560 in
theorem w239012.v655071 {K Ω : Type} [Field K] [Field Ω] (φ : K →+* Ω) (T : Finset K) {m c r σ : ℕ} {u : ℝ} (u1 : 1 ≤ u) (hm : m ≤ σ)
    (hT : (T.card : ℝ) ≤ Real.exp (16 * r ^ 2 * ((c + 1) * u))) : ∃ F : Finset (Ideal (MvPolynomial (Fin m) Ω)),
      (F.card : ℝ) ≤ Real.exp ((16 * r ^ 2 * (c + 1) * (c + 1) ^ σ + c : ℕ) * u) ∧ ∀ χ : MvPolynomial (Fin m) K, χ ≠ 0 → χ.totalDegree ≤ c →
        (∀ α, χ.coeff α ∈ T) → ∀ P ∈ (Ideal.span {map φ χ}).minimalPrimes, P ∈ F := by
  obtain ⟨A, a1, a2⟩ := w020016 T m c
  choose F f1 f2 using w915055 (σ := Fin m) φ
  refine ⟨(A.filter fun χ => χ.totalDegree ≤ c).biUnion F, ?_, fun χ c0 h k P p =>
    Finset.mem_biUnion.2 ⟨χ, Finset.mem_filter.2 ⟨a2 χ h k, h⟩, f2 χ c0 P p⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_biUnion_le_card_mul _ _ c fun χ h => (f1 χ).trans (Finset.mem_filter.1 h).2).trans
    (Nat.mul_le_mul_right c ((Finset.card_filter_le _ _).trans a1)))).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, add_mul, Real.exp_add]
  refine mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hT _).trans ?_) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (c + 1) ^ m * (16 * r ^ 2 * (c + 1)) ≤ 16 * r ^ 2 * (c + 1) * (c + 1) ^ σ := by
      rw [mul_comm]
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right c.succ_pos hm)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (zero_le_one.trans u1))
    push_cast
    ring
  · have := Real.add_one_le_exp (c * u)
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem w190996 : w725441 → w601043 → w498208 := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.w382273 f g).2 a b).1
  have mu := fun f g a b => ((o.w382273 f g).2 a b).2.1
  have c1 := ad _ _ (ad _ _ cc (Computable.const 1)) (Computable.const 1)
  refine ⟨fun σ => 16 + 1 * 2 + (c σ + 1 + 1) + (c σ + 1 + 1) * σ + c σ + 1, ad _ _ (ad _ _ (ad _ _ (ad _ _ (Computable.const _) c1)
    (mu _ _ c1 Computable.id)) cc) (Computable.const 1), fun σ N n d K _ _ S l => ?_⟩
  beta_reduce
  have k := fun I g => C.w678560.v233583 o.sat o.gen o.field o.w891976 o.w689634 o.w181810 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ w341306.w063834.v966035 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [w341306.w063834.v966035, Real.log_abs]
    linarith
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  have nb := v132881.ad r2 (v132881.v665522 (v132881.v665522 (v132881.v665522 (v132881.v015092 r2 16) (v132881.w857491 (v132881.v153280 _) 2)) (v132881.ad r2 (le_refl (_ ^ c σ)) (v132881.v015092 r2 1)))
    (v132881.w857491 (v132881.ad r2 (le_refl (_ ^ c σ)) (v132881.v015092 r2 1)) σ)) (le_refl (_ ^ c σ))
  have w977435 : ((2 * finrank ℚ K : ℝ)) ^ c σ = ((2 * finrank ℚ K) ^ c σ : ℕ) := by push_cast; rfl
  rw [w977435] at k
  generalize (2 * finrank ℚ K) ^ c σ = κ at k nb
  have c0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.w063317 K ((κ + 1) * w341306.w063834.v966035 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := w239012.v655071 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => w785506.v407544 n d S J ∧ C.w678560.Q P J, (Nat.cast_le.2
    Finset.card_image_le).trans (f1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast nb)
      (zero_le_one.trans u1)))), fun I g => ?_⟩
  obtain ⟨-, χ, x0, w685942, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => w785506.v407544 n d S J ∧ C.w678560.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := w980207.v939934 t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 w685942 (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, w980207.w754151 f₁ η w⟩

end w675311.L
