import P.M10354

namespace w439130.w285463.w733139
open w705092 Metric
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma w901859 {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : ‖w - 1‖ ≤ 1 / 49 := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have w702938 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert w702938 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  linarith

lemma w308621 {s : ℂ} (h0 : 0 < ‖s‖) (hs : ‖s‖ < 1 / 50) : s ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
  ⟨mem_ball_zero_iff.mpr (by linarith), norm_pos_iff.mp h0⟩

lemma w653299.size {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : w626528 B ev) {k : ℕ} {Y : B}
    (hY : w653299 k Y.1) {s : ℂ} (h0 : 0 < ‖s‖) (hs : ‖s‖ < 1 / 50) :
    1 / 2 ≤ ‖s‖ ^ k * ‖ev s Y‖ ∧ ‖s‖ ^ k * ‖ev s Y‖ ≤ 2 := by
  have h := ((Equiv.subRight (k : ℤ)).hasSum_iff.mpr ((hB.2.2 Y).1 s (w308621 h0 hs))).mul_left (s ^ k)
  have hs0 : s ≠ 0 := norm_pos_iff.mp h0
  have key := w901859 (c := fun n => Y.1.coeff (n - k)) (s := s) (w := s ^ k * ev s Y)
    (fun n hn => hY.1.2 _ (by omega)) (by simpa using hY.1.1) (fun n => hY.2 _) hs (by
      convert h using 2 with n
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [zpow_sub₀ hs0, zpow_natCast]
      field_simp)
  have h1 := abs_norm_sub_norm_le (s ^ k * ev s Y) 1
  rw [norm_one, norm_mul, norm_pow, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

lemma w198909 {B : Subalgebra ℂ ℂ⸨X⸩} {D k : ℕ} (Y Z : B) (q : Fin D × Fin k → ℂ) :
    ((∑ i, algebraMap ℂ B (q i) * (Y ^ (i.1 : ℕ) * Z ^ (i.2 : ℕ)) : B) : ℂ⸨X⸩) = v279246 Y.1 Z.1 q := by
  unfold v279246
  push_cast
  rfl

theorem w779122 : w202461 := by
  classical
  intro w354250 k D M hk
  let w : Fin D × Fin k → ℕ := fun i => k * i.1 + (k + 1) * i.2
  have hw : Function.Injective w := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : (b : ℕ) + k * (a + b) = b' + k * (a' + b') := by
      simp only [w] at h
      linarith
    have hb : (b : ℕ) = b' := by
      have := congrArg (· % k) h'
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] using this
    rw [hb] at h'
    have ha := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel h')
    exact Prod.ext (Fin.ext (by simpa using ha)) (Fin.ext hb)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (k + 2) := ⟨_, rfl⟩
  have E2 : 2 ≤ E := hE ▸ le_self_pow₀ one_le_two (by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = E ^ (D + k) := ⟨_, rfl⟩
  have C1 : 1 ≤ C := hC ▸ one_le_pow₀ (by linarith)
  have hCE : ∀ i : Fin D × Fin k, E ^ (i.1 : ℕ) * E ^ (i.2 : ℕ) ≤ C := fun i => by
    rw [hC, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (Fin D × Fin k) := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀, H⟩ := w354250 _ w M (2 * n * C ^ 2) (1 / 100) hw (by norm_num)
  refine ⟨n * C * (2 * C) / (r₀ / 2), fun B ev y z Q hB hy hz hQ => ?_⟩
  obtain ⟨r, ⟨hr, hr'⟩, H⟩ := H Q hQ
  have w575353 : 0 < r := hr₀.trans_le hr
  refine ⟨r, ⟨w575353, by linarith⟩, fun q hq w190203 a a' ha ha' s hs => ?_⟩
  obtain ⟨i, hi, H⟩ := H q hq w190203
  have n1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  have w000881 : ∀ t, ev t a = ∑ j, q j * (ev t y ^ (j.1 : ℕ) * ev t z ^ (j.2 : ℕ)) := fun t => by
    rw [Subtype.ext (ha.trans (w198909 y z q).symm), map_sum]
    simp only [map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have w305471 : ∀ t ∈ closedBall s (r / 2), r / 2 ≤ ‖t‖ ∧ ‖t‖ < 1 / 50 := fun t ht => by
    have h1 := abs_norm_sub_norm_le t s
    rw [mem_closedBall, dist_eq_norm] at ht
    rw [abs_le, hs] at h1
    constructor <;> linarith [h1.1, h1.2]
  have up : ∀ t ∈ closedBall s (r / 2), ∀ (l : ℕ) (Y : B), l ≤ k + 1 → w653299 l Y.1 → ‖ev t Y‖ ≤ E / r ^ l := by
    intro t ht l Y hl hY
    obtain ⟨h1, h2⟩ := w305471 t ht
    have h3 := (hY.size hB (by linarith) h2).2
    rw [le_div_iff₀ (by positivity)]
    calc ‖ev t Y‖ * r ^ l ≤ ‖ev t Y‖ * (2 * ‖t‖) ^ l := by gcongr; linarith
      _ = 2 ^ l * (‖t‖ ^ l * ‖ev t Y‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ (k + 1) * 2 := by gcongr; exact one_le_two
      _ = E := by rw [hE]; ring
  have low : ∀ (l : ℕ) (Y : B), w653299 l Y.1 → 1 / r ^ l ≤ E * ‖ev s Y‖ := by
    intro l Y hY
    have h3 := (hY.size hB (s := s) (by linarith) (by linarith)).1
    rw [hs] at h3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have upper : ∀ t ∈ closedBall s (r / 2), ∀ j : Fin D × Fin k,
      ‖q j * (ev t y ^ (j.1 : ℕ) * ev t z ^ (j.2 : ℕ))‖ ≤ C * (‖q j‖ / r ^ w j) := by
    intro t ht j
    have h1 := up t ht k y (by omega) hy
    have h2 := up t ht (k + 1) z le_rfl hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc _ ≤ ‖q j‖ * ((E / r ^ k) ^ (j.1 : ℕ) * (E / r ^ (k + 1)) ^ (j.2 : ℕ)) := by gcongr
      _ = E ^ (j.1 : ℕ) * E ^ (j.2 : ℕ) * (‖q j‖ / r ^ w j) := by
        simp only [w]
        rw [pow_add r (k * _), pow_mul, pow_mul, div_pow, div_pow]
        field_simp
      _ ≤ _ := by gcongr; exact hCE j
  have lower : ‖q i‖ / r ^ w i ≤ C * ‖q i * (ev s y ^ (i.1 : ℕ) * ev s z ^ (i.2 : ℕ))‖ := by
    have h1 := low k y hy
    have h2 := low (k + 1) z hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc _ = ‖q i‖ * ((1 / r ^ k) ^ (i.1 : ℕ) * (1 / r ^ (k + 1)) ^ (i.2 : ℕ)) := by
          simp only [w]
          rw [pow_add r (k * _), pow_mul, pow_mul, div_pow, div_pow, one_pow, one_pow]
          field_simp
      _ ≤ ‖q i‖ * ((E * ‖ev s y‖) ^ (i.1 : ℕ) * (E * ‖ev s z‖) ^ (i.2 : ℕ)) := by gcongr
      _ = E ^ (i.1 : ℕ) * E ^ (i.2 : ℕ) * (‖q i‖ * (‖ev s y‖ ^ (i.1 : ℕ) * ‖ev s z‖ ^ (i.2 : ℕ))) := by
        rw [mul_pow, mul_pow]
        ring
      _ ≤ _ := by gcongr; exact hCE i
  set τ := ‖q i‖ / r ^ w i with hτ
  have w416359 : 0 < τ := div_pos (norm_pos_iff.mpr hi) (by positivity)
  have w641148 : ∀ t ∈ closedBall s (r / 2), ‖ev t a‖ ≤ n * (C * τ) := by
    intro t ht
    rw [w000881, hn, ← nsmul_eq_mul, ← Finset.card_univ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => (upper t ht j).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    by_cases hj : j = i
    · rw [hj]
    · refine le_trans (le_mul_of_one_le_left (by positivity) ?_) (H j hj)
      nlinarith [one_le_pow₀ (n := 2) C1]
  have small : τ ≤ 2 * C * ‖ev s a‖ := by
    have h1 : ‖∑ j ∈ Finset.univ.erase i, q j * (ev s y ^ (j.1 : ℕ) * ev s z ^ (j.2 : ℕ))‖ ≤ τ / (2 * C) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (τ / (2 * C) / n) fun j hj =>
        (upper s (mem_closedBall_self (by linarith)) j).trans ?_).trans ?_)
      · rw [le_div_iff₀ (by linarith), le_div_iff₀ (by linarith)]
        refine le_trans (le_of_eq ?_) (H j (Finset.ne_of_mem_erase hj))
        ring
      · have h2 : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ n := by
          rw [hn]
          exact_mod_cast Finset.card_le_univ _
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
        field_simp
    have h2 := w000881 s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_eq_iff_eq_add] at h2
    rw [← h2] at lower
    have h3 := lower.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right h1 _)) (by linarith))
    have h4 : C * (τ / (2 * C)) = τ / 2 := by field_simp
    linarith
  refine ⟨fun h => by rw [h, norm_zero] at small; linarith, ?_⟩
  obtain ⟨b, hb, hd⟩ := (hB.2.2 a).2.1
  obtain rfl : a' = b := Subtype.ext (ha'.trans hb.symm)
  have hd' : ∀ t ∈ closedBall s (r / 2), HasDerivAt (ev · a) (ev t a') t := fun t ht =>
    hd t (w308621 (by linarith [(w305471 t ht).1]) (w305471 t ht).2)
  have w257306 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := (ev · a)) (c := s) (half_pos w575353)
    (DifferentiableOn.diffContOnCl_ball (fun t ht => (hd' t ht).differentiableAt.differentiableWithinAt) subset_rfl)
    fun t ht => w641148 t (sphere_subset_closedBall ht)
  rw [(hd' s (mem_closedBall_self (by linarith))).deriv] at w257306
  calc _ ≤ _ := w257306
    _ ≤ n * (C * (2 * C * ‖ev s a‖)) / (r₀ / 2) := by gcongr
    _ = _ := by ring

end w439130.w285463.w733139
