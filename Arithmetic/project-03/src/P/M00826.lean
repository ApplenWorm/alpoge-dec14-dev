module
public import P.M83363
import P.M64143

public section

noncomputable section

namespace w387988.w623502

open NumberField IsDedekindDomain Module Real Height Function
open w387988.w113691 w387988.w295499 w387988.w233111 w439130.V.w618655

variable {K : Type} [Field K] [NumberField K]

private lemma w450224 (w : FinitePlace K) (y : K) :
    w y = 1 ↔ (FinitePlace.maximalIdeal w).valuation K y = 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_eq_one, ← map_one (WithZeroMulInt.toNNReal _)]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).injective.eq_iff

omit [NumberField K] in
private lemma w244956 {M : ℕ} (e : Fin M → K) (x : K) (a : Fin M) :
    w015344 (w699512 e x) (fun _ _ ↦ 1) (fun _ : Unit ↦ .inr a) = w393548 e x a := by
  simp [w015344, Matrix.det_unique, w699512, w393548]

private def w557247 {M : ℕ} (e e' : Fin M → K) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  w319818 e v ∧ w319818 e' v ∧ (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)

private lemma w389416 {M : ℕ} {e e' : Fin M → K} (he : w757361 e)
    (w681963 : w757361 e') {x : K} {w : FinitePlace K} {a : Fin M}
    (hz : ∀ j, w166727 e e' j ≠ 0 → w (w166727 e e' j) = 1) (hx : w (x - e a) ≠ 1) :
    w557247 e e' x (FinitePlace.maximalIdeal w) := by
  set v := FinitePlace.maximalIdeal w
  have hunit : ∀ j, w166727 e e' j ≠ 0 → v.valuation K (w166727 e e' j) = 1 :=
    fun j hj ↦ (w450224 w _).mp (hz j hj)
  refine ⟨fun b ↦ ⟨hunit (.inl (.inl b)) (he.2 b), fun c hbc ↦
      hunit (.inr (.inl (b, c))) (sub_ne_zero.mpr (he.1.ne hbc))⟩,
    fun b ↦ ⟨hunit (.inl (.inr b)) (w681963.2 b), fun c hbc ↦
      hunit (.inr (.inr (b, c))) (sub_ne_zero.mpr (w681963.1.ne hbc))⟩, ?_⟩
  rcases lt_or_gt_of_ne (mt (w450224 w _).mpr hx) with h | h
  · exact .inr ⟨a, h⟩
  · refine .inl (lt_of_not_ge fun hx1 ↦ h.not_ge ?_)
    have w284325 : v.valuation K (e a) = 1 := hunit (.inl (.inl a)) (he.2 a)
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 w284325.le)

private lemma w961505 {M : ℕ} [NeZero M] {e e' : Fin M → K} {x : K}
    {w : FinitePlace K} (h : w557247 e e' x (FinitePlace.maximalIdeal w)) :
    ∃ a, w (x - e a) ≠ 1 := by
  obtain ⟨hg, -, hp | ⟨a, ha⟩⟩ := h
  · refine ⟨0, fun h1 ↦ hp.ne' ?_⟩
    rw [w450224, Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)] at h1
    exact h1
  · exact ⟨a, fun h1 ↦ ha.ne ((w450224 w _).mp h1)⟩

theorem w520329 : w845207 := by
  intro M K _ _ e e' x E hM he w681963 hx w740289
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set u := w393548 e x with w428303
  have hu : ∀ a, u a ≠ 0 := fun a ↦ inv_ne_zero (sub_ne_zero.mpr (hx a))
  choose a ha using fun w : InfinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  choose b hb using fun w : FinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  have hia : ∀ w : InfinitePlace K, ⨆ i, w (u i) = w (u (a w)) := fun w ↦
    le_antisymm (ciSup_le (ha w)) (Finite.le_ciSup_of_le (a w) le_rfl)
  have hib : ∀ w : FinitePlace K, ⨆ i, w (u i) = w (u (b w)) := fun w ↦
    le_antisymm (ciSup_le (hb w)) (Finite.le_ciSup_of_le (b w) le_rfl)
  set S := ⋃ i, mulSupport fun w : FinitePlace K ↦ w (x - e i)
  have hS : S.Finite :=
    Set.finite_iUnion fun i ↦ FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx i))
  set g := fun w : FinitePlace K ↦
    if w557247 e e' x (FinitePlace.maximalIdeal w) then w439130.V.w874488.w370835 w else 0
  have hg : (support g).Finite := hS.subset fun w hw ↦ by
    by_cases h : w557247 e e' x (FinitePlace.maximalIdeal w)
    · exact Set.mem_iUnion.mpr (w961505 h)
    · simp [g, h] at hw
  have h := w740289 (fun w _ ↦ .inr (a w)) (fun w _ ↦ .inr (b w))
    (fun w ↦ by rw [w244956]; exact hu _)
    (fun w ↦ by rw [w244956]; exact hu _)
  simp only [w244956, ← w428303] at h
  obtain ⟨c, hcg, hc, h⟩ : ∃ c : FinitePlace K → ℝ, (∀ w, c w ≤ g w) ∧ (support c).Finite ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
        ∑ᶠ w : FinitePlace K, (log (w (u (b w))) - c w) ≤ E := by
    refine ⟨_, fun w ↦ ?_, ?_, h⟩
    · dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨hz, -, w713276⟩ := h1
        exact absurd (w389416 he w681963 hz w713276) h2
      · exact log_natCast_nonneg _
      · exact le_rfl
    · refine hS.subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      split_ifs at hw with h1
      · obtain ⟨-, -, w713276⟩ := h1
        exact Set.mem_iUnion.mpr ⟨b w, w713276⟩
      · exact absurd rfl hw
  have hL : (support fun w : FinitePlace K ↦ log (w (u (b w)))).Finite :=
    Set.Finite.subset
      (w758501.w876016 (Function.ne_iff.mpr ⟨0, hu 0⟩))
      fun w hw h1 ↦ hw (by simp only [← hib, h1, log_one])
  have hH : logHeight u = ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
      ∑ᶠ w : FinitePlace K, log (w (u (b w))) := by
    have hinf : ∀ w : InfinitePlace K, 0 < (⨆ i, w (u i)) ^ w.mult := fun w ↦ by
      rw [hia]
      exact pow_pos (w.pos_iff.mpr (hu _)) _
    have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (u i) := fun w ↦ by
      rw [hib]
      exact FinitePlace.pos_iff.mpr (hu _)
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.mpr ⟨0, hu 0⟩),
      log_mul (Finset.prod_pos fun w _ ↦ hinf w).ne' (finprod_ne_zero fun w ↦ (hfin w).ne'),
      log_prod fun w _ ↦ (hinf w).ne', log_finprod hfin]
    simp [hia, hib, log_pow]
  have w749115 : (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : w319818 e v ∧ w319818 e' v ∧
      (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ w, g w := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v ↦ ?_
    have w573381 : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm v) = v :=
      FinitePlace.maximalIdeal_mk v
    rw [finsum_eq_if]
    simp only [g, w557247, w439130.V.w874488.w370835, w573381]
  have hex : (finrank ℚ K : ℝ) * w481695 e e' x = logHeight u - ∑ᶠ w, g w := by
    have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    simp only [w481695, v296260, w063121, ← w428303]
    rw [w749115]
    field_simp
  rw [finsum_sub_distrib hL hc] at h
  have := finsum_le_finsum hc hg hcg
  rw [hex, hH]
  linarith

end w387988.w623502
