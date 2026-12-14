module
public import P.M50558
public import P.M18810
public import P.M57608
public import P.M29024
public import P.M51629
public import P.M58306
public import P.M70446

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w685658

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.Filter

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w033986 : Function.Injective fun v : Fin 3 => v617641.v500975 p (v253188 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [v617641.v500975, v253188] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem w098058 (v : Fin 3) : w812163 p (v617641.v500975 p (v253188 v)) = v := by
  have hinj := w033986 (p := p)
  unfold w812163
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem w923632 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ w747023 p, f (w812163 p x) = ∑ v, f v := by
  classical
  unfold w747023
  rw [Finset.sum_image (fun a _ b _ h => w033986 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [w098058]

theorem w724982 : (w747023 p).card = 3 := by
  classical
  unfold w747023
  rw [Finset.card_image_of_injective _ w033986]
  simp

theorem w013365 {x : OnePoint (ZMod p)} (hx : x ∈ w747023 p) : v617641.v500975 p (v253188 (w812163 p x)) = x := by
  classical
  unfold w747023 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [w098058]

def w763850 (p : ℕ) (x : OnePoint (ZMod p)) : v617641 :=
  open Classical in
  if x ∈ w747023 p then v253188 (w812163 p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem w152951 (x : OnePoint (ZMod p)) : v617641.v500975 p (w763850 p x) = x := by
  classical
  unfold w763850
  split_ifs with hx
  · exact w013365 hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem w853247 {J : Set ℝ} (w513829 : MeasurableSet J) (t : ℝ≥0) :
    w883580.w849085 n (t • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [w883580.Cone.w398937, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator w513829).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, w883580.Cone.w398937, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, w883580.Cone.w398937, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [w883580.Cone.w398937, show ¬ m < n by omega]

theorem w019231 : w883580.w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w948941 (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    w883580.Cone.v376252 p n (s • w883580.Cone.w398937 n γ) (t • w883580.Cone.w398937 n γ) =
      n * ((s : ℝ) * t * w025060 p (w883580.v036057 p γ) (w883580.v036057 p γ)) := by
  unfold w883580.Cone.v376252
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * w025060 p (w883580.v036057 p γ) (w883580.v036057 p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, w883580.Cone.w398937, if_pos hi', w025060, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ v383305 p <;> simp [w883580.v036057, h] <;> ring

theorem w308211 (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem w772897 (r : ℕ) : ∑ i : Fin (r + 1), w047857.w687699 r i = 0 := by
  unfold w047857.w687699
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem w064526 (r : ℕ) (i : Fin (r + 1)) : w047857.w687699 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold w047857.w687699
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have w802658 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem w835368 : (∀ v, 0 ≤ v599770 v ∧ v599770 v ≤ 1) ∧ ∑ v, v599770 v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [v599770, A] <;> norm_num
  · simp [v599770, A, Fin.sum_univ_three]; norm_num

theorem w178651 : (w099946 p).real Set.univ = Real.log p := by
  have h1 : (w099946 p).real Set.univ = ((w099946 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, w910652.w134305, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem w397829 (γ : ℝ → ℝ≥0) :
    ∫ μ in v383305 p, (γ μ : ℝ) * γ μ ∂w099946 p = w025060 p (w883580.v036057 p γ) (w883580.v036057 p γ) := by
  unfold w025060
  rw [← integral_indicator w883580.Cone.w196528]
  congr 1
  funext μ
  by_cases h : μ ∈ v383305 p <;> simp [w883580.v036057, h]

theorem w089248 (hW : w883580.w356041) (hp : 7 ≤ p) {w499190 : ℝ≥0} {J : Set ℝ} (w513829 : MeasurableSet J)
    (w337794 : J ⊆ Set.Ici (2 * (w499190 : ℝ)) ∩ v383305 p) {j : ℕ} (hj : j < n) :
    w696661 p r (w747023 p)
        (fun x => (w499190 * (v599770 (w812163 p x)).toNNReal) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * w499190) ^ 2 *
        w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (w499190 * (v599770 (w812163 p x)).toNNReal) • w883580.Cone.w398937 n γ with w151379
  have := w478601.w059650 (p := p)
  have w418518 : Measurable γ := measurable_const.indicator w513829
  have w400692 : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = w499190 * v599770 (w812163 p v) * γ μ := fun v μ => by
    simp [w151379, w883580.Cone.w398937, hj, Real.coe_toNNReal _ (w835368.1 _).1]
  have hS : ∀ μ, ∑ v ∈ w747023 p, (ω v j μ : ℝ) = 2 * w499190 * γ μ := fun μ => by
    simp_rw [hω]
    rw [w923632 (fun k => (w499190 : ℝ) * v599770 k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, w835368.2]
    ring
  have hK : ∀ μ, ∑ v ∈ w747023 p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * w499190 * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ v383305 p, (w883580.Cone.w975879 (w747023 p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := w883580.Cone.w150995 hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ w747023 p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, w400692]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (w337794 h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have w631905 : ∀ v ∈ w747023 p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ w747023 p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (w835368.2 ▸ w835368).1 (w812163 p v)
      have w528902 : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have w308160 : (0 : ℝ) ≤ w499190 := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg w308160 w528902, h1.1, h1.2]
    have hd := w571074 hp w724982 hsum w631905
    unfold w883580.Cone.w975879
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (w322081 (w747023 p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold w696661
  have w215050 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (w099946 p |>.restrict (v383305 p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp w418518).mul (measurable_coe_nnreal_real.comp w418518)).aestronglyMeasurable
    · rw [w400692]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * w499190) ^ 2 * ((γ μ : ℝ) * γ μ))
      (w099946 p |>.restrict (v383305 p)) :=
    (integrable_const _).add (w215050.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem w883580.Cone.w196528 fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ w883580.Cone.w975879 (w747023 p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (w883580.Cone.w975879 (w747023 p) ω j μ : ℝ)
    have w354342 : ∀ i : Fin (r + 1), (g * w047857.w687699 r i + r * w499190 * γ μ) ^ 2 =
        g ^ 2 * w047857.w687699 r i ^ 2 + 2 * g * (r * w499190 * γ μ) * w047857.w687699 r i + (r * w499190 * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => w354342 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, w772897, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have w367731 : ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => w064526 r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have w581423 : 0 ≤ ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 w367731 w581423 zero_le_one]
  · rw [integral_add (integrable_const _) (w215050.const_mul _),
      integral_const, integral_const_mul, w397829, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (w099946 p).real (v383305 p) ≤ Real.log p :=
      w178651 (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end w920300.w685658
