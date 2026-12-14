module
public import P.M19487
public import P.M51218
public import P.M32778
public import P.M05955
public import P.M84783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w455554

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w359757 (r : ℕ) : ∑ i : Fin (r + 1), w047857.w687699 r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold w047857.w687699
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem w172404 (i : Fin (r + 1)) : |w047857.w687699 r i| ≤ r / 2 := by
  unfold w047857.w687699
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem w974388 (r : ℕ) : ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), w047857.w687699 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := w172404 i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + w047857.w687699 r i)]
  calc ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem w206030 (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * w047857.w687699 r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * w047857.w687699 r i + A) ^ 2 =
      x ^ 2 * w047857.w687699 r i ^ 2 + 2 * x * A * w047857.w687699 r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, w359757, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem w789781 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ w721260 a b j μ := le_max_left _ _

theorem w774497 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : w721260 a b j μ ≤ 3 * a * b j μ := by
  unfold w721260
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem w839596 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (w883580.Cone.w975879 N (fun _ => a • b) j μ : ℝ) ≤ max 1 (w721260 a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [v383305, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have w846707 : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := w046951 hp hN h3
  have hg : (w883580.Cone.w975879 N (fun _ => a • b) j μ : ℝ) =
      μ * (w964486 N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * w964486 N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have w354342 : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [w354342]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold w721260
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem w113211 (hp : 7 ≤ p) (L : w325693 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ w118222 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ∑ i : Fin (r + 1), ((w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) * w047857.w687699 r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [v383305, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have w021028 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, w206030]
  have hg0 : (0 : ℝ) ≤ w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have w767044 := w789781 (L.a : ℝ) L.b j μ
  have w003360 := w774497 ha L.b j μ
  by_cases hh : μ ∈ w118222 (L.a : ℝ)
  · have w136683 : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 j μ
    have w328243 := w839596 hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) =
        w721260 L.a L.b j μ * w047857.w687699 r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [w186447, Set.indicator_of_mem hh]
      have hi := w172404 (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg w767044 (by linarith [hi.1] : (0 : ℝ) ≤ w047857.w687699 r i + r / 2),
          mul_nonneg (sub_nonneg.2 w003360) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [w206030]
    have hg2 : (w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ w721260 L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 w328243 with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have w328243 := w839596 hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have w429106 : w721260 L.a L.b j μ = 0 := le_antisymm (by rw [hb] at w003360; simpa using w003360) w767044
    rw [w429106] at w328243
    have hg1 : (w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using w328243
    have hG : 0 ≤ ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem w367234 (hp : 7 ≤ p) (L : w325693 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ w118222 L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) + w739605 p r n := by
  haveI : IsFiniteMeasure (w099946 p) := w883580.v589840.w548934
  have w743437 : MeasurableSet (v383305 p) := by unfold v383305; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have w886785 := w974388 r
  have w463900 : (w099946 p).real (v383305 p) ≤ Real.log p := by
    rw [← w883580.v589840.w955577]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have w823810 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have w593320 := w548344 (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2) ((w099946 p).restrict (v383305 p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := w593320 i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have w868156 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((w099946 p).restrict (v383305 p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have w156420 : w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p := by
    unfold w183652 w883580.Cone.v376252
    simp only [w883580.Cone.w166123.w226127]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have w032394 : w739605 p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [w739605, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [w156420, w032394, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold w696661
  have w749115 : (w099946 p).real (v383305 p) * ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul w463900 w886785 hS0 w823810
    linarith
  calc _ ≤ ∫ μ in v383305 p, (∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2) ∂w099946 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((w868156 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem w743437 fun μ hμ => w113211 hp L hN hhi j hμ
    _ = ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p +
          (w099946 p).real (v383305 p) * ∑ i : Fin (r + 1), w047857.w687699 r i ^ 2 := by
        rw [integral_add (w868156 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end w920300.w651662.w455554
