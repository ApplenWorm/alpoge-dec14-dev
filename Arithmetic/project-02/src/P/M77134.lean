import P.M01964

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

namespace w763853

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma w664357 (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma w539718 (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    v558972 w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold v558972
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := w664357 w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := w664357 w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end w763853

namespace w763853

open Real IsDedekindDomain

lemma v153869 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma w510592 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma v120212 (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma w494901 (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← v120212, ← v120212, h]

lemma w389960 (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma w997724 {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : v558972 l ≤ finrank ℚ K * v558972 w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have w239942 : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold v558972
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end w763853

theorem w740586 : w763853 := by
  intro w459411 hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, w193190, hFE, w639603, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := w459411.w473136 F
  choose w246440 hcb using w639603
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → w687479) := (algebraMap E w687479).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image w246440 ∪
    (Finset.univ.filter (fun w842588 : Fin s × Fin s => w842588.1 ≠ w842588.2)).image (fun w842588 => w246440 w842588.1 - w246440 w842588.2)
    with w836095
  have w966046 : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [w836095, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have w715609 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image w246440)
      ((Finset.univ.filter (fun w842588 : Fin s × Fin s => w842588.1 ≠ w842588.2)).image
        (fun w842588 => w246440 w842588.1 - w246440 w842588.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := w246440))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun w842588 : Fin s × Fin s => w842588.1 ≠ w842588.2))
      (f := fun w842588 => w246440 w842588.1 - w246440 w842588.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun w842588 : Fin s × Fin s => w842588.1 ≠ w842588.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [w836095]; omega
    exact_mod_cast this
  have w998640 := w459411.part
  have w721156 : 0 ≤ ht b := (w998640.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have w944453 : ∀ i, Height.logHeight₁ (w246440 i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := w998640.2 E (Fin 1) (fun _ => w246440 i) 0
    have h2 := (w998640.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (w246440 i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have w652828 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have w667311 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have w076856 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [w836095, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := w944453 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (w246440 i) (w246440 j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := w944453 i
      have := w944453 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with w591657
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [w591657, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (w966046 c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with w726349
  have w533218 : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    w763853.w494901 l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have w704948 : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => w533218 w l₁ l₂ h₁ h₂))
  refine ⟨w704948.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ w704948.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g w198414 w939040 using hS'
    set G : w704948.toFinset → FinitePlace E := fun x => g x.1 x.2 with w281082
    have hginj : Set.InjOn G (w704948.toFinset.attach : Set w704948.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := w939040 x₂.1 x₂.2
      have w681963 : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← w681963] at h₂
      exact w533218 _ _ _ (w939040 x₁.1 x₁.2) h₂
    have w580185 : ∀ w : FinitePlace E, 0 ≤ v558972 w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have w563147 : ∀ x ∈ w704948.toFinset.attach, v558972 x.1 ≤ d * v558972 (G x) := by
      intro ⟨l, hl⟩ _
      have hR := w939040 l hl
      show v558972 l ≤ d * v558972 (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← w763853.v120212]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← w763853.v120212]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc v558972 l ≤ finrank ℚ F * v558972 (g l hl) := w763853.w997724 l (g l hl) _ hp hl' hw'
        _ ≤ d * v558972 (g l hl) := by
          have := w580185 (g l hl)
          gcongr
    have w866331 : ∑ w ∈ hW.toFinset, v558972 w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, v558972 w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [w591657] using hw
            calc v558972 w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := w763853.w539718 w (w966046 c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := w763853.w389960 hW.toFinset (w966046 c hc)
            have h2 := w763853.w389960 hW.toFinset (inv_ne_zero (w966046 c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have w420040 : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ w704948.toFinset, v558972 l = ∑ x ∈ w704948.toFinset.attach, v558972 x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ w704948.toFinset.attach, d * v558972 (G x) := Finset.sum_le_sum w563147
      _ = ∑ w ∈ w704948.toFinset.attach.image G, d * v558972 w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * v558972 w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * v558972 w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using w198414 l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (w580185 w)
      _ = d * ∑ w ∈ hW.toFinset, v558972 w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := w652828 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v w573381
    obtain ⟨w522105, t, ht, hvt⟩ := w573381
    have hp := P.prime l
    have hvp : v (P.p l : w687479) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : w687479) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (w763853.w510592 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := w459411.restrict E v w522105 ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := w763853.v153869 (w763853.w510592 l (x : F)) ht
      have e2 := w763853.v153869 (w763853.w510592 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have w293587 : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have w313712 : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact w293587 ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact w313712 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w246440 (Finset.mem_univ i)))
    · have h := w313712 (w246440 i - w246440 j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (w246440 i - w246440 j) = up (w246440 i) - up (w246440 j) from map_sub _ _ _, hcb, hcb] at h

end w439130.w893729.v010040
