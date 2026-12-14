import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def v454453 (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem w226184 {o : w078915 (Fin 2)} (ho : w790937 o 0 1) {m k : ℕ} (hk : k ≤ m) :
    w795810 o m ((Finset.range (k + 1)).image (v454453 m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [v454453]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : v454453 m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [v454453]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [v454453]; omega

theorem w330696 : w840550 := by
  intro w395855 w123472 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have w679729 : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [w679729] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using w123472 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, w456038, w475049⟩ := w395855 (B X X) (B X Y) (B Y Y) (B (v892529 K t) X) (B (v892529 K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, w838305, w862646⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have w023185 : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have w240417 : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (v454453 m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : v454453 m j 0 = m - j := by simp [v454453]
    have a1 : v454453 m j 1 = j := by simp [v454453]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (v454453 m) := fun a b h => by simpa [v454453] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (w226184 ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [w240417 j hj, map_add, map_smul, map_smul, w838305, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [w456038 j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (w475049.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have w747348 : B X' X' = B X X := by rw [w838305, hB.symm X', w838305, ← mul_assoc, w862646, one_mul]
    rw [w240417 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, w747348, hB.symm X' Y, w838305 Y,
      hB.symm Y X]
    push_cast
    ring

theorem w699602 : w889274 := by
  intro w230038 w878374 w418621 w105017 w201916 w872374 w210011 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w005232 X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := w230038 2
  obtain ⟨e, he⟩ := w418621 K W (fun A w => w ∉ A ∧ B (v892529 K t) (c ⊤ - c A) ≤
    v857391 A ⊤ * (B (v892529 K t) (c (A ⊔ K ∙ w) - c A) + B (v892529 K t) X / 2)) (fun A hA =>
      ((w201916 L Ω K t x ht hx B hB W G D c ch w005232).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (w878374 L Ω K t x ht hx W G _ (e i)).1 w005232.span (he i).1
  have hc : v887503 L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := w105017 L Ω K t x ht hx B hB W G D c ch w005232 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(w005232.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, w005232.bot.1, sub_zero, s1.right hB, v857391, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := w210011 L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, w456038, w475049⟩ := w872374 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have w303567 : w900565 L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := w900565.v078602 _ fun i _ => by
    simpa [w005232.bot.1] using (w005232.step _ _ _ (w456038 i)).1
  have w824431 : w618655 L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert w303384 (w303384 w303567.w674260 w475049) (w658471 (q := m / 2) (by positivity) s1.symm.w674260) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (w456038 i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl w824431
  · exact .inr (by simpa only [sub_neg_eq_add] using w824431)

theorem w636743 : w848932 := by
  intro ⟨_, hA⟩ hG w319278 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w005232
  have g := w319278 L Ω K t x ht hx B hB W G D c ch w005232
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [w005232.span] at a
  generalize (fun p : w267866 Ω x => v386819 p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A w713276 ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨w180682 ν ⊤ + (|r| + |B (v892529 K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (v892529 K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (v892529 K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨w087246, w105579⟩ := hD.w720259 ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at w087246 w105579
  rw [A.ker_mkQ, top_inf_eq] at w105579
  have := Submodule.Quotient.nontrivial_iff.mpr w713276
  obtain ⟨v, -, v0, w573381⟩ := hQ.small _ ⊤ ε w087246 top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have w579066 : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, w358612⟩ := hD.w720259 ν A.mkQ (A ⊔ K ∙ w) (w034456 hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, w986376 (ν' := fun b => v687809 (ν b) A.mkQ ⊤) fun b z hz => by
    unfold v687809
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ w087246 trivial v0).2] at w358612
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = v857391 A ⊤ := by
    rw [v857391, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have w575353 : 0 < v857391 A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem w579066).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => w579066 (by simp [h]))] at this
  refine ⟨w, w579066, ?_⟩
  rw [r1, w105579, w358612, sub_le_iff_le_add, div_le_iff₀ w575353, ← g, ← g, ← g, r2] at w573381
  rw [map_sub, map_sub]
  unfold v857391 at w573381 ⊢
  push_cast at w573381
  linarith

end w439130.w893729.w657597
