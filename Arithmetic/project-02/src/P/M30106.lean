import P.M26430

noncomputable section

namespace w439130.w902588.w606029

open w439130.w902588 IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem w936693 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : v929462 W i ∈ W := by
  unfold v929462
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem w986376 {ν ν' : w267866 L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : w180682 ν W = w180682 ν' W := by
  unfold w180682
  refine congrArg _ (funext fun b => congrArg w553964 ?_)
  unfold w907786
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (w936693 W j)

theorem w781419 {H U : Submodule Ω V} (w107961 : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe w107961).finrank_eq]

theorem w370207 (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem v225764 (hB : v696127 L t) (hSub : w926366) (w876472 : w355628) (w362630 : w369092) (w210011 : w662699)
    {ν : w267866 L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : w092911 ν W) (w520568 : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (w180682 ν H + w180682 ν W) / 2 - η ≤ w180682 ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := w362630 L Ω t hB V (V ⧸ H) V ν f W hW
  have w119781 : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr w520568
  rw [w119781] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := w781419 w520568
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, w590547⟩ :=
    w210011 L Ω t hB (V ⧸ H) V V (fun b => v687809 (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, w352298⟩ := w876472 L Ω t hB (V ⧸ H) V V (fun b => v687809 (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have w325820 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf w520568 fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have w292498 : w092911 ν G := hSub L Ω t hB V V V ν W G hW w325820
  have w309902 : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have w654377 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, w415612⟩ := w362630 L Ω t hB V (V ⧸ H) V ν f G w292498
  rw [w654377, w309902] at w415612
  have hcong : w180682 (fun b => v687809 (ν b) f G) (Ω ∙ y) = w180682 (fun b => v687809 (ν b) f W) (Ω ∙ y) := by
    refine w986376 fun b z hz => ?_
    unfold v687809
    congr 1
    ext s
    constructor
    · rintro ⟨v, w573381, hfv, hs⟩
      exact ⟨v, w325820 w573381, hfv, hs⟩
    · rintro ⟨v, w573381, hfv, hs⟩
      exact ⟨v, ⟨w573381, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le w325820
  have w793207 := w781419 hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at w793207
  rw [w309902, finrank_span_singleton hy0] at w793207
  refine ⟨G, hHG, w325820, by omega, ?_⟩
  linarith

theorem w460805 (hB : v696127 L t) (hSub : w926366) (w876472 : w355628) (w362630 : w369092)
    (w259668 : w209492) (w210011 : w662699) (ν : w267866 L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, w092911 ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * w180682 ν W ≤ ((m : ℝ) + 2) * w180682 ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, w573381, w961853, w624778⟩ := w210011 L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, w013595⟩ := w876472 L Ω t hB V V V ν W v hW w573381 w961853
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr w573381, finrank_span_singleton w961853, ?_⟩
    rw [w013595]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := w259668 L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ w180682 ν U = x}
    have w901280 : S.Nonempty := by
      obtain ⟨U, hU, w126757⟩ := w370207 W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, w126757, rfl⟩
    have w572979 : BddAbove S := by
      refine ⟨w180682 ν W + a, ?_⟩
      rintro _ ⟨U, hU, w126757, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [w126757, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have w383500 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, w102697, w617340, rfl⟩, hF⟩ := exists_lt_of_lt_csSup w901280 (sub_lt_self (sSup S) hδ)
    obtain ⟨H, w368621, w091241, w830699⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW w102697) w617340 (ε / 2) (half_pos hε)
    obtain ⟨G, -, w325820, w793207, w779249⟩ :=
      v225764 hB hSub w876472 w362630 w210011 hW (w368621.trans w102697) w091241 hWr hδ
    have w707638 : w180682 ν G ≤ sSup S := le_csSup w572979 ⟨G, w325820, w793207, rfl⟩
    refine ⟨F, w102697, w617340, ?_⟩
    have h1 : w180682 ν W ≤ 2 * w180682 ν F + 4 * δ - w180682 ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem w330195 (hB : v696127 L t) (hSub : w926366) (w876472 : w355628) (w362630 : w369092)
    (w259668 : w209492) (w210011 : w662699) (ν : w267866 L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, w092911 ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ w180682 ν W / ((n : ℝ) + 1) - ε ≤ w525959 ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have w713276 : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, w573381, w961853⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have w002246 : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr w573381) (by rw [finrank_span_singleton w961853, hWr])
    obtain ⟨-, w013595⟩ := w876472 L Ω t hB V V V ν W v hW w573381 w961853
    refine ⟨v, w573381, w961853, ?_⟩
    rw [← w013595, w002246]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, w520568, w091241, w830699⟩ :=
      w460805 hB hSub w876472 w362630 w259668 w210011 ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, w573381, w961853, w624778⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW w520568) w091241 (ε / 2) (half_pos hε)
    refine ⟨v, w520568 w573381, w961853, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : w180682 ν W / ((n : ℝ) + 1 + 1) - w180682 ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end w439130.w902588.w606029

namespace w439130.w902588

open Module

theorem w936232 : w926266 := by
  intro _ _ hSub _ w876472 w362630 w259668 _ w210011 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW w547309 hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact w547309 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, w573381, w961853, w624778⟩ :=
    w606029.w330195 hB hSub w876472 w362630 w259668 w210011 ν n W hW hn ε hε
  refine ⟨v, w573381, w961853, ?_⟩
  rw [hn]
  push_cast
  exact w624778

end w439130.w902588
