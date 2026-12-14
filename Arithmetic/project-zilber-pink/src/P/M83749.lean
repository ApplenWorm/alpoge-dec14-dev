import Mathlib
import P.M17387
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798.w271790
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

theorem v202846 {S : w599178 r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : w599178 r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem w100736 (c : ℂ) : sym (w074208 (v394629 g (1 : w300491 r))) = v394629 g 1 ∧ c • v394629 g (1 : w300491 r) = v394629 g (c • 1) := by
  constructor
  · exact w809892 ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [v394629, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (w894543 : w907858) {β : ℂ → w541248 (g + r)} (hβ : AnalyticOnNhd ℂ β v017302) (hm : ∀ u ∈ v017302, sym (β u) ∈ w982834 g r) {C : ℝ}
    (hC : ∀ u ∈ v017302, ∀ i j, |(w833695 (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : w541248 (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) v017302 ∧ ∀ u ∈ v017302, β u + (N * (u + I)) • w ∈ w624951 (g + r) ∧
        v918804 (sym (β u + (N * (u + I)) • w)) = v918804 (sym (β u)) ∧ w340883 (sym (β u + (N * (u + I)) • w)) = w340883 (sym (β u)) := by
  refine ⟨r * C + 1, w074208 (v394629 g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (w894543 g r).1 _ (hm u hu)
  rw [w624951, Set.mem_setOf_eq, w880025, (w100736 0).1, (w100736 _).2, a2]
  obtain ⟨w747348, w583709, w462446, w810668, -⟩ := (w894543 g r).2.1 _ (hm u hu).2 (w340883 (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((w894543 g r).1 _ w747348).2.2.1.2 ?_, w583709, w462446⟩
  have h0 : 0 < u.im := hu
  rw [w810668]
  convert v202846 (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem w263417 {u : ℂ} (hu : u ∈ v017302) : 0 ≤ w927159 u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem w074523 {a a' : v460876 g ℚ} {b b' : w772616 g r ℚ} {c c' : w599178 r ℚ} (h : v453658 a b c = v453658 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (w694113 g r) (w694113 g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem w573579 (p q : w772616 g r ℝ) : (w601501 p q).IsSymm := by
  unfold Matrix.IsSymm w601501
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem w847095 : w188653 := by
  intro w079641 w066881 w894543 w367541 w303567 pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : w467740 g) (b : w772616 g r ℚ) (c : w599178 r ℚ), γ₀.1 = w769232 γ.1.1 ∧ c.IsSymm ∧
      v886128 γ.1.1 = v453658 (w154094 ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (w066881 g r).2.2.1 γ.1 (H.w462907 _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((w066881 g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(w074523 (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 w694113 using ex
  have sp : ∀ γ : w467740 g, w154094 ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((w079641 g).2.1 γ).1
  have mu := fun γ δ : Γ => w074523 ((w694113 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (w694113 γ) (w694113 δ)).trans ((((w066881 g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : w541248 (g + r), sym (w074208 (v918804 (sym y))) = v918804 (sym y) := fun y => w809892 (w079800 y)
  have law : ∀ γ : Γ, ∀ p ∈ S, v918804 (sym (w177209 γ.1 p.2.1)) = v089970 (π γ).1 (v918804 (sym p.2.1)) ∧
      w340883 (sym (w177209 γ.1 p.2.1)) = w154094 ℝ (π γ) * w340883 (sym p.2.1) + w343542 (b γ) ∧ w833695 (sym (w177209 γ.1 p.2.1)) = w833695 (sym p.2.1) +
        v708981 (w343542 (c γ) + (2 : ℝ)⁻¹ • w601501 (w343542 (b γ)) (w154094 ℝ (π γ) * w340883 (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (w894543 g r).1 _ hm
    have a2 := ((w894543 g r).2.1 (v918804 _) hm.2 (w340883 (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← w694113, show toR (w154094 ℚ (π γ)) = w154094 ℝ (π γ) by ext i j; simp [toR, w154094]] at a2
    rw [((w367541 _ _).2 _ ((H.w511153.mem p hp).2 _ γ.2)).2.1, (w079641 _).1, a2, (w079641 g).1]
    obtain ⟨-, w583709, w462446, w810668, -⟩ := (w894543 g r).2.1 _ (((w079641 g).2.2.2 _ (sp (π γ))).2 (v918804 _) hm.2).1
      (w154094 ℝ (π γ) * w340883 (sym p.2.1) + w343542 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((w573579 (w343542 (b γ)) (w154094 ℝ (π γ) * w340883 (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨w583709, w462446, w810668⟩
  refine ⟨{ pr := fun y => w074208 (v918804 (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            w464246 := fun p hp => ⟨w083829 _, show sym _ ∈ w499241 g from (hc _).symm ▸ (H.mem p hp).2⟩
            w163620 := fun γ p hp => congrArg w074208 ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => w340883 (sym y)
            s₁ := fun y => (w833695 (sym y)).map re
            s₂ := fun y => (w833695 (sym y)).map im
            b := b
            c := c
            w692588 := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            w609506 := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, w694113 γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have w560602 := ((w894543 g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, w560602.map re, w560602.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, v708981, Matrix.add_apply (w833695 _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [w990159, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.w609506 β hβ
    obtain ⟨N, w, a1, a2⟩ := shift w894543 (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.w464246 u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := w303567 _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [w035300, w990159, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (w263417 hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end w228282.w468798.w271790
