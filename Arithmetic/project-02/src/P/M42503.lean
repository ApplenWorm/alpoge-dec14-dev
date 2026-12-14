import P.M50800
import P.M06605

namespace w439130.w285463.w733139
open w705092 Metric IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma w495092 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma w977480 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma w964089 (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma v543710 (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma w986980 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma w620962 (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma w137020 {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : w626528 B ev) {k : ℕ} (hk : 0 < k)
    {η : ℂ⸨X⸩} (hη : w337187 B k η) : ∃ (Q H : B) (h : ℂ → ℂ), H.1 = Q.1 * η ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 / 50)) ∧ h 0 = η.coeff 0 ∧
      ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Q ≠ 0 ∧ h s = ev s H / ev s Q := by
  obtain ⟨hneg, y, n, N, c, hy, hc, w798851⟩ := hη
  set w220291 : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : w220291 ∈ B := hB.1 _ fun k => by
    show ‖w220291.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  let w698149 : B := ⟨w220291, hX⟩
  let w461455 : B := ⟨y, hB.1 y hy.2⟩
  set K := k * n * N with hK
  let w340002 : B := w698149 ^ K * (∏ i, (w461455 - algebraMap ℂ B (c i))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => w220291 ^ k * (y - algebraMap ℂ ℂ⸨X⸩ (c i))
  have w510147 : ∀ i, ∀ l < 0, (S i).coeff l = 0 := by
    intro i l hl
    simp only [S]
    rw [v543710, HahnSeries.coeff_sub, w986980, ite_eq_right (by omega), hy.1.2 _ (by omega),
      sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [v543710, HahnSeries.coeff_sub, w986980, ite_eq_right (by omega), zero_sub, hy.1.1, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => w964089 _ (w510147 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← w977480, hp, hS0]
  let w816214 : PowerSeries ℂ := PowerSeries.mk fun k => η.coeff k
  have w487474 : HahnSeries.ofPowerSeries ℤ ℂ w816214 = η := w964089 _ hneg
  have hQ : (w340002 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, w340002, w698149, w461455]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc k n N]
  have w307765 : (w340002 : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, w977480, map_pow, map_prod]
    simp [hp0]
  let w586295 : B := w698149 ^ K * ⟨_, w798851⟩
  have w465117 : (w586295 : ℂ⸨X⸩) = (w340002 : ℂ⸨X⸩) * η := by
    simp only [w586295, w340002, w698149, w461455]
    push_cast
    ring
  have w875385 : (w586295 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * w816214) := by
    rw [w465117, hQ, map_mul, w487474]
  have w961140 : (w586295 : ℂ⸨X⸩).coeff 0 = η.coeff 0 := by
    rw [w875385, w977480, map_mul, ← w977480, ← w977480, ← hQ,
      w307765, w487474, one_mul]
  have w409619 : ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s w340002 ≠ 0 := by
    intro s h0 hs
    have w655024 : ev s w698149 = s := ((hB.2.2 w698149).1 s (w308621 h0 hs)).unique (w620962 s)
    simp only [w340002, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, w655024]
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp h0))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => ?_))
    have h1 := (w653299.size hB (Y := w461455) hy h0 hs).1
    have w462571 : ‖s‖ ^ k ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    rw [h] at h1
    have := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg s) k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB.2.2 w586295).2.2.2 (fun k hk => by rw [w875385]; exact w495092 _ hk)
  have hf₂ := (hB.2.2 w340002).2.2.2 (fun k hk => by rw [hQ]; exact w495092 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · w586295) 0 ((w586295 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · w340002) 0 ((w340002 : ℂ⸨X⸩).coeff 0)
  have w709117 : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, w307765]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact w409619 s (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp hs)
  have hsub : Metric.ball (0 : ℂ) (1 / 50) ⊆ Metric.ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨w340002, w586295, fun s => f₁ s / f₂ s, w465117, (hf₁.mono hsub).div (hf₂.mono hsub) w709117, ?_, fun s h0 hs =>
    ⟨w409619 s h0 hs, ?_⟩⟩
  · simp only [f₁, f₂, Function.update_self, w307765, w961140, div_one]
  · simp only [f₁, f₂, Function.update_of_ne (norm_pos_iff.mp h0)]

private lemma w321341 {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : w626528 B ev) {L : Type} [Field L]
    [Countable L] (Θ : L →+* ℂ⸨X⸩) (hΘ : ∀ f, ∃ a b : B, b ≠ 0 ∧ b.1 * Θ f = a.1) : ∃ S : Set ℂ, S.Countable ∧
      ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, s ∉ S → ∃ χ : L →+* ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
  choose a b hb hab using hΘ
  refine ⟨_, Set.countable_iUnion fun f => (hB.2.2 (b f)).2.2.1 (hb f), fun s hs hS => ?_⟩
  have ne : ∀ f, ev s (b f) ≠ 0 := fun f h => hS (Set.mem_iUnion.mpr ⟨f, hs, h⟩)
  obtain ⟨χ, key⟩ : ∃ χ : L → ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
    refine ⟨fun f => ev s (a f) / ev s (b f), fun f a' b' h => ?_⟩
    have e : b' * a f = a' * b f := Subtype.ext (by
      push_cast
      rw [← h, ← hab]
      ring)
    rw [← mul_div_assoc, ← map_mul, e, map_mul, mul_div_cancel_right₀ _ (ne f)]
  refine ⟨⟨⟨⟨χ, by simpa using key 1 1 1 (by simp)⟩, fun f g => ?_⟩, by simpa using key 0 0 1 (by simp), fun f g => ?_⟩,
    key⟩
  · have h := key (f * g) (a f * a g) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_mul]
      ring)
    rw [map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))
  · have h := key (f + g) (a f * b g + a g * b f) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_add]
      ring)
    rw [map_add, map_mul, map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))

theorem w446248 : w315469 := by
  classical
  intro slope k D M m N hk
  obtain ⟨c, slope⟩ := slope k D (M + M) hk
  refine ⟨max 1 (N * (c + c) ^ m), le_max_left _ _, ?_⟩
  intro B ev y z η L _ _ Θ Z hB hy hz hΘ hη w512847 hx hχ
  refine le_max_of_le_right ?_
  obtain ⟨Q, H, h, hH, hd, h0, hh⟩ := w137020 hB hk hη
  choose! p q hpq using fun x (h : x ∈ Z) => (hx x h).2.1
  obtain ⟨r, ⟨w575353, hr⟩, slope⟩ := slope B ev y z (Z.image p ∪ Z.image q) hB hy hz
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans w512847) (Finset.card_image_le.trans w512847)))
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  obtain ⟨S, hS, w715738⟩ := w321341 hB Θ fun f => by
    have sub : Algebra.adjoin ℂ {y.1, z.1} ≤ B := Algebra.adjoin_le (Set.pair_subset y.2 z.2)
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp (hΘ f)
    by_cases w277002 : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, w277002]⟩
    · exact ⟨⟨a, sub ha⟩, ⟨b, sub hb⟩, fun h => w277002 (congrArg Subtype.val h), by
        rw [e]
        exact mul_div_cancel₀ _ w277002⟩
  have good : ∀ s, ‖s‖ = r → s ∉ S → ‖h s‖ ≤ N * (c + c) ^ m := by
    intro s hs hsS
    obtain ⟨hQ, e⟩ := hh s (by linarith) (by linarith)
    obtain ⟨χ, key⟩ := w715738 s (w308621 (by linarith) (by linarith)) hsS
    obtain ⟨x, w859824, hle⟩ := hχ χ fun f a hf => by
      simpa using key f (algebraMap ℂ B a) 1 (by rw [hf]; simp)
    obtain ⟨hu, -, w018422⟩ := hx x w859824
    obtain ⟨w713276, w598513⟩ := hpq x w859824
    obtain ⟨P, hP⟩ : ∃ P : B, P.1 = v279246 y.1 z.1 (p x) := ⟨_, w198909 y z _⟩
    obtain ⟨A, hA⟩ : ∃ A : B, A.1 = v279246 y.1 z.1 (q x) := ⟨_, w198909 y z _⟩
    obtain ⟨P', hP', -⟩ := (hB.2.2 P).2.1
    obtain ⟨A', hA', -⟩ := (hB.2.2 A).2.1
    have w785456 := fun h0 => slope (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ w859824)) h0 P P' hP hP' s hs
    have w975141 := fun h0 => slope (q x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ w859824)) h0 A A' hA hA' s hs
    rw [← hP, ← hA] at w598513
    have w160042 : A.1 ≠ 0 := fun h0 => by
      have e₁ : A = 0 := Subtype.ext h0
      have e₂ : P = 0 := Subtype.ext (by rw [← w598513, h0, mul_zero]; rfl)
      exact w713276.elim (fun h => (w785456 h).1 (by rw [e₂, map_zero])) fun h => (w975141 h).1 (by rw [e₁, map_zero])
    have P0 : P.1 ≠ 0 := w598513 ▸ mul_ne_zero hu w160042
    obtain ⟨w716020, w858668⟩ := w785456 fun h => P0 (by simp [hP, h, v279246])
    obtain ⟨n746359, w427540⟩ := w975141 fun h => w160042 (by simp [hA, h, v279246])
    have log : derivative ℂ x.1 / x.1 * (P.1 * A.1) = P'.1 * A.1 - P.1 * A'.1 := by
      rw [hP', hA', ← w598513, w738162.w209100.v389074.v269615]
      field_simp
      ring
    have rel := key x.2 (H * (P * A) ^ m) (Q * (P' * A - P * A') ^ m) (by
      push_cast
      rw [← log, hH, w018422, mul_pow]
      ring)
    simp only [map_mul, map_pow, map_sub] at rel
    have val : h s = χ x.2 * (ev s P' / ev s P - ev s A' / ev s A) ^ m := by
      rw [e, div_sub_div _ _ w716020 n746359, div_pow, ← mul_div_assoc,
        div_eq_div_iff hQ (pow_ne_zero _ (mul_ne_zero w716020 n746359)), ← rel]
      ring
    rw [val, norm_mul, norm_pow]
    have w236842 : ‖ev s P' / ev s P - ev s A' / ev s A‖ ≤ c + c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr w716020)]
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr n746359)]
    gcongr
  have nm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos w575353]
  have cont : Continuous fun θ => ‖h (circleMap 0 r θ)‖ :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => mem_ball_zero_iff.mpr (by rwa [nm])).norm
  have all : ∀ θ, ‖h (circleMap 0 r θ)‖ ≤ N * (c + c) ^ m := fun θ =>
    closure_minimal (fun θ hθ => good _ (nm θ) hθ) (isClosed_le cont continuous_const)
      ((hS.preimage_circleMap 0 w575353.ne').dense_compl ℝ θ)
  rw [← h0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (closedBall_subset_ball hr)) (fun s hs => ?_) (subset_closure (mem_ball_self w575353))
  rw [frontier_ball _ w575353.ne', ← abs_of_pos w575353, ← range_circleMap] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact all θ

end w439130.w285463.w733139
