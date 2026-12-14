module
public import P.M18644
public import P.M23717
public import P.M51727

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w428106

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def w112503 (a : w228079 r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem w435568 (hW : w883580.w356041) {J : Type} [Fintype J] (a : J → w228079 r)
    (ha : ∀ j, w192414 n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p ∧ ∃ lam : ℝ≥0, v364617 p (w868153 (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, w883580.Cone.w521941 p n (a j i) (∑ k, w908345 (w112503 (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have w282479 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have w196553 : MeasurableSet (v383305 p) := by rw [w282479]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose w413114 w407423 using hb
  set B : ℝ≥0 := ∑ q, w413114 q with w332491
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (w407423 (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with w398431
  have hε0 : 0 < ε0 := by positivity
  set w873955 : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with w669957
  have w316566 : 0 < w873955 := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with w730680
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / w873955
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ v383305 p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [w282479] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / w873955, fun μ hμ => ?_⟩
      rw [w282479] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / w873955| ≤ B / w873955
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / w873955 :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) w316566.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ w316566.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨w994948, _, V, w108657, w165578, hVU, hfl⟩ := w485044 w196553 g hgm hgb
  choose w733844 hzf using hfl
  set w636152 : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card w994948 + 1)) with w333637
  have hε2 : 0 < w636152 := by positivity
  have w069016 : ∀ σ, V σ ⊆ v383305 p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal w636152 := by
    intro σ
    refine (w108657 σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((w069016 σ).trans w282479.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc w763817 using hK
  have w243701 : Pairwise (Function.onFun Disjoint K) := fun σ τ w713276 => (w165578 w713276).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, w909655, w040182⟩ := w763163 K hKc w243701
  let ι := {σ : w994948 // (K σ).Nonempty}
  let w584401 : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ v383305 p ∩ Set.Ioo (h * (w733844 none k.1 - 1)) (h * (w733844 none k.1 + 2))
  have w775804 : ∀ (σ : w994948) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * w733844 none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (w733844 none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((w909655 σ).2 hμ), w069016 σ hV⟩, by nlinarith, by nlinarith⟩
  have w578751 : ∀ k, w584401 k ∈ U k := fun k => w775804 k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => w282479 ▸ hμ.1.2
  have w563258 : Pairwise (Function.onFun Disjoint U) := by
    intro k l w794563
    have : k.1 ≠ l.1 := fun e => w794563 (Subtype.ext e)
    exact (w040182 this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have w536415 : ∀ j i m k, w112503 (a j) (w584401 k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < w584401 k := (hUI k (w578751 k)).1
    have w860464 : (1 : ℝ≥0) ≤ (w584401 k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le w860464).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, w584401, fun k => ?_, w563258, fun k => ?_, w578751, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((w909655 k.1).1.inter (by rw [w282479]; exact isOpen_Ioo)).inter isOpen_Ioo
    have w287389 : U k ⊆ v383305 p := fun μ hμ => hμ.1.2
    exact ⟨hUo, w287389, (p : ℝ).toNNReal,
      ⟨w018765 hUo.measurableSet w287389, w159508 (hUI k), w997523 hUo ⟨w584401 k, w578751 k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (w733844 none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (w733844 none k.1 - 1)) 1 := le_max_right _ _
      have w304552 : h * (w733844 none k.1 - 1) ≤ max (h * (w733844 none k.1 - 1)) 1 := le_max_left _ _
      have w078760 := mul_le_mul_of_nonneg_left hm1 hδ.le
      have w989617 := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, w908345 (w112503 (a j) (w584401 k)) (U k) i) m μ =
        ∑ k, w112503 (a j) (w584401 k) i m * w868153 (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, w908345, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := v383305 p \ ⋃ σ, K σ
    have w435328 : MeasurableSet Z := w196553.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := w574661 (p := p)
    have w776354 : (w099946 p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have w853659 : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 w853659
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc w099946 p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := w034000 Z w435328
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : w994948, ENNReal.ofReal w636152 := Finset.sum_le_sum fun σ _ => (w763817 σ).le
        _ = ENNReal.ofReal (Fintype.card w994948 * w636152) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card w994948 : ℝ) + 1) * w636152 = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [w333637]; field_simp
          nlinarith

    have w220495 : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        w629832 p (w883580.v036057 p (a j i m)) (w883580.v036057 p ((∑ k, w908345 (w112503 (a j) (w584401 k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have w167635 : ∀ μ, ((w883580.v036057 p (a j i m) μ : ℝ) - w883580.v036057 p ((∑ k, w908345 (w112503 (a j) (w584401 k)) (U k) i) m) μ) ^ 2
          ≤ (p * w873955) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases w743437 : μ ∈ v383305 p
        swap
        · simp only [w883580.v036057, Set.indicator_of_notMem w743437, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * w873955)]
        simp only [w883580.v036057, Set.indicator_of_mem w743437]
        rw [hG]
        have hμ1 : 1 < μ := (w282479 ▸ w743437).1
        have hμp : μ < p := (w282479 ▸ w743437).2
        by_cases w671945 : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := w671945
          have w512847 : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem w512847, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [w149785 w563258 _ (w775804 σ μ hσ : μ ∈ U k)]
          have w882351 : w584401 k ∈ K σ := k.2.some_mem
          have w578897 : 1 < w584401 k := (hUI k (w578751 k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (w584401 k) (hKV σ w882351)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / w873955 - (a j i m (w584401 k) : ℝ) / (w584401 k) / w873955| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos w316566, div_lt_one w316566] at hlt
          have hc : ((w112503 (a j) (w584401 k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (w584401 k) : ℝ) / w584401 k * μ := by
            simp only [w112503, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ w584401 k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (w584401 k) : ℝ) / w584401 k * μ| ≤ p * w873955 := by
            have : (a j i m μ : ℝ) - (a j i m (w584401 k) : ℝ) / w584401 k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (w584401 k) : ℝ) / w584401 k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (w584401 k) : ℝ) / w584401 k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (w584401 k) : ℝ) / w584401 k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * w873955) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have w512847 : μ ∈ Z := ⟨w743437, fun hu => w671945 (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem w512847, Pi.one_apply, mul_one]
          have w912953 : (∑ k, w112503 (a j) (w584401 k) i m * w868153 (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [w149785 w563258 _ hk]
              exact mul_le_mul' (w536415 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [w727623 _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have w793207 : ((∑ k, w112503 (a j) (w584401 k) i m * w868153 (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 w912953
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have w736210 := NNReal.coe_nonneg (∑ k, w112503 (a j) (w584401 k) i m * w868153 (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have w671926 := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, w112503 (a j) (w584401 k) i m * w868153 (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * w873955)]
      have w726502 : w873955 ≤ 1 / p := min_le_left _ _
      have w107949 : w873955 ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * w873955 ≤ 1 := by
        calc (p : ℝ) * w873955 ≤ p * (1 / p) := mul_le_mul_of_nonneg_left w726502 hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * w873955 ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * w873955 ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left w107949 hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * w873955 := by positivity
      have hL := w039475 (p := p)
      have w262360 : 0 ≤ (w099946 p).real Set.univ := measureReal_nonneg
      have w019127 : 0 ≤ (w099946 p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (w099946 p) :=
        ((integrable_const (1 : ℝ)).indicator w435328).const_mul _
      have hint : Integrable (fun μ => (p * w873955) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (w099946 p) :=
        (integrable_const _).add hi1
      unfold w629832
      calc _ ≤ ∫ μ, ((p * w873955) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂w099946 p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall w167635)
        _ = (p * w873955) ^ 2 * (w099946 p).real Set.univ + C ^ 2 * (w099946 p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one w435328, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * w873955) ^ 2 * (w099946 p).real Set.univ ≤ (p * w873955) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 w262360]
            have s2 : (p * w873955) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have w624511 : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (w099946 p).real Z ≤ (C ^ 2 + 1) * (w099946 p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left w776354 (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have w624511 : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, w883580.Cone.w521941 p n (a j i) (∑ k, w908345 (w112503 (a j) (w584401 k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [w883580.Cone.w521941]
          exact Finset.sum_le_sum fun m hm => w220495 i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [w398431]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem w591011 {a : w228079 r} (ha : w192414 n a) (μ : ℝ) : w228431 n (w112503 a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [w112503, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end w920300.w047857
