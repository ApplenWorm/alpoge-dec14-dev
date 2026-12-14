module

public import P.M97925
public import P.M72443
public import P.M50049
public import P.M14906
public import P.M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w593226

open w883580 w357961 w357961.w080701 w903466

theorem w326514 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    w047857.w786356 (-s) (w047857.w786356 s Z) = Z := by
  unfold w047857.w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, neg_add_cancel, w047857.w582252, Matrix.one_mulVec]

theorem w329984 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    w047857.w786356 s (w047857.w786356 (-s) Z) = Z := by
  unfold w047857.w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, add_neg_cancel, w047857.w582252, Matrix.one_mulVec]

theorem w269961 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
  simp only [w189047.w321324, w189047.w225257]
  split_ifs <;> simp

theorem w605426 {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : w699599 β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (w713276 : w189047.w321324 (w189047.w225257 fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [w189047.w321324, w189047.w225257] at w713276
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at w713276
    exact absurd rfl w713276
  rw [if_pos hμ] at w713276
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at w713276
    exact absurd rfl w713276
  have hgk : g k ≠ 0 := by omega
  obtain ⟨w532320, w982945⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have w491374 : 0 < μ / h := div_pos hμ hh
  have w246520 : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have w308160 : 0 < Real.log (μ / h) := by rw [w246520]; exact mul_pos hx0 hη
  have w239942 : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [w246520]
    linarith
  have he := Real.exp_log w491374
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 w308160
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 w239942
    rw [div_le_iff₀ hh] at h1
    linarith

theorem w726423 {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : w699599 β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (w189047.w225257 fun k => g k - k').v364617 m 0 (w519940 β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w189047.w225257]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [w189047.w225257]
    split_ifs <;> simp
  · simp only [w189047.w225257]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [w189047.w225257] at w713276
    by_cases hj : j < g k - k'
    · obtain ⟨w532320, w982945⟩ := hg.2 k (by omega)
      refine ⟨w532320, ?_⟩
      unfold w519940
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at w713276
      exact absurd rfl w713276

theorem w548444 {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, w849085 m (a i)) :
    w849085 m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section w775258

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem w472792 (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w305071 (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * w189047.w321324 (w189047.w225257 fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f β.1 k - k') h η j μ := by
  simp only [w305071, w631223, w826752, w183593, Finset.sum_apply]

theorem w424844 {β₀ : ℝ} (hw : ∀ t, w699599 β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (w713276 : w305071 (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, w189047.w321324 (w189047.w225257 fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (w605426 (hw β.1) hη hh k' h')
  apply w713276
  rw [w472792]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem w459515 (β : Fin N × Fin n × Fin M) (i : Fin (v153280 n + 1)) (j : ℕ) (μ : ℝ) :
    (w305071 (n := n) f h η (v153280 n) β i j μ : ℝ) ≤ 51 * n := by
  rw [w472792]
  have h1 := w269961 (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ w748409 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => w269961 _ h η j μ
      _ = n := by simp
  have h3 : ((v153280 n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : v153280 n - (i : ℕ) ≤ 50 * n := by unfold v153280; omega
    exact_mod_cast this
  have key : ((v153280 n - (i : ℕ) : ℕ) : ℝ≥0) * w189047.w321324 (w189047.w225257 fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have w911673 : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [w911673] at h5
    exact h5
  exact_mod_cast key

theorem w735656 {β₀ : ℝ} {m : ℕ} (hw : ∀ t, w699599 β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : w849085 m (w305071 (n := n) f h η r β i) := by
  have e : w305071 (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • w826752 f h η β + w183593 (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (w849085.smul (w189047.w984150 (w726423 (hw β.1) hη hnm _) h η) _).add ?_
  unfold w183593
  exact w548444 _ fun k' => w189047.w984150 (w726423 (hw β.1) hη hnm _) h η

end w775258

theorem w583173 {w982008 n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    w081091 w982008 a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have w386711 : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have w943180 := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le w386711,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh w386711), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold w081091
  calc ∑ m ∈ Finset.range w982008, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range w982008, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range w982008).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem w422592 {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (w814361 : 0 ≤ β) (w195375 : β ≤ 1 / 100) :
    ((N * (n * M) * (v153280 n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((w226739 N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with w143865 | hnpos
  · subst w143865
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have w497236 : ((w226739 N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold w226739
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (v153280 n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold v153280
    push_cast
    ring
  have w477127 : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, w497236]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [w477127, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg w579870 (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end w920300.v493898.w593226

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w628075 (w : w178017 L) (sc : w816080) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (w054873 : w875043 sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n))
    (hE : w369767 (fun o i => E i o)) :
    w225675 (w855193 w P sc.n (fun β i => w226739 N n M • w305071 (n := n) f h η (v153280 n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨w767044, hη, -, hnn, hwf, hβ, w420040, w322482⟩ := w054873
  have h7 := sc.ω.w899016 P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => w226739 N n M • w305071 (n := n) f h η (v153280 n) ν.1.1 ν.1.2 with hA
  have hU : w369767 fun o (ν : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L)) =>
      w047857.w786356 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => w047857.w786356 s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => w047857.w786356 (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show w047857.w786356 (-s) (w047857.w786356 s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [w593226.w326514]
        right_inv := fun x => by
          funext ν
          show w047857.w786356 s (w047857.w786356 (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [w593226.w329984] }
    exact w063112.w523873 hE Φ
  have hst : ∀ ν, w849085 sc.n (A ν) := fun ν =>
    (w593226.w735656 f h η hwf hη hnn (v153280 n) ν.1.1 ν.1.2).smul _
  have hip := w920300.v476373.w862178.w056047 w.v886128 h7 hst hst
    (E := fun ν o => w047857.w786356 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ w713276
    have hne' : w305071 (n := n) f h η (v153280 n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply w713276
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := w593226.w424844 f h η hwf hη w767044 (v153280 n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) w767044.le)⟩
  have w354342 : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have w344415 : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ w713276
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ w713276
    have h4 := mul_lt_mul_of_pos_left w354342 w767044
    exact ⟨lt_of_le_of_lt w420040 h2, by linarith⟩
  have w107972 : ∀ ν j μ, (A ν j μ : ℝ) ≤ (w226739 N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := w593226.w459515 f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (w226739 N n M).2
  have w156420 : ∀ ν, w883580.Cone.v376252 (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((w226739 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [w920300.v476373.w862178.w577445 w.w012600 (w322482 P hP) (w344415 ν) (w344415 ν)]
    exact w593226.w583173 w767044 (le_max_right _ _) (w107972 ν) (hsupp ν)
  rw [← w206583]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, w883580.Cone.v376252 (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ w275265 : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((w226739 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => w156420 ν
    _ = ((N * (n * M) * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((w226739 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        w593226.w422592 hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end w920300.v493898
