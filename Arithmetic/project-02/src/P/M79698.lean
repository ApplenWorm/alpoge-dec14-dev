import P.M47489
import P.M86612
import P.M99649
import P.M02937
import P.M95102

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w439130.w705092.w738162.w438592.w225677.w533716

open w439130.w705092.w151119.w438592.w643926 w092378
open w439130.w705092.w738162.w438592.w225677.w957938
open w439130.w705092.w738162.w438592.w225677.w654023

private lemma w521418 {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma w504008 (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ v758082 := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma w790220 {y : ℂ⸨X⸩} (hy : y ∈ v758082) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : w021680 (HahnSeries.single n 1 * y) s = s ^ n * w021680 y s := by
  have h := map_mul (w583739 s hs hs1) ⟨_, w504008 n 1⟩ ⟨y, hy⟩
  simp only [w032054] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, w504008 n 1⟩ * ⟨y, hy⟩ : v758082) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold w021680
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma w106607 {y c : ℂ⸨X⸩} (hy : y ∈ v758082) (hc : c ∈ v758082) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖w021680 y t / w021680 c t‖ ≤ C := by
  set k := c.order
  have hY := w263397.w591979 hy k hyc
  have hC := w263397.w591979 hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have w960916 : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC w960916).norm
  have w000881 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖w021680 y t / w021680 c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht w846707
    have w842969 : t ≠ 0 := w846707
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ w842969
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp w000881)
  exact ⟨ε, hε, _, fun t ht w846707 => (hball (by simpa using ht) w846707).le⟩

theorem w693793 {f : ℂ⸨X⸩} (hf : IsIntegral v758082 f) {c : ℂ⸨X⸩}
    (hc : c ∈ v758082) (hc0 : c ≠ 0) (hcf : c * f ∈ v758082) : f ∈ v758082 := by
  classical
  by_cases w029106 : f = 0
  · rw [w029106]
    exact Subalgebra.zero_mem _
  obtain ⟨p, w527694, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ v758082 := Subalgebra.mul_mem _ (w504008 _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 w029106),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 w029106]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖w021680 (p.coeff i : ℂ⸨X⸩) t‖
  have w736210 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖w021680 y t / w021680 c t‖ ≤ G t := by
    intro t w846707 w038255
    have w554858 : w021680 y t = t ^ (N : ℤ) * w021680 (c * f) t := w790220 hcf N w846707 w038255
    by_cases hct : w021680 c t = 0
    · rw [hct, div_zero, norm_zero]
      exact w736210 t
    set φ := w021680 (c * f) t / w021680 c t with w121837
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : v758082) ^ (d - i) * (⟨c * f, hcf⟩ : v758082) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have w759487 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c w759487]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (w583739 t w846707 w038255) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, w032054] at hE
    have w313712 : w021680 (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (w583739 t w846707 w038255)
      simpa [w032054] using this
    have hlead : p.coeff d = 1 := w527694.coeff_natDegree
    have w432456 : φ ^ d + ∑ i ∈ Finset.range d, w021680 (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : w021680 c t ^ d *
          (∑ i ∈ Finset.range (d + 1), w021680 (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have w759487 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [w121837, div_pow, ← pow_sub_mul_pow (w021680 c t) w759487]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, w313712, one_mul] at hsum
      linear_combination hsum
    have hφ := w521418 w432456
    rw [w554858, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) w038255.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, w713276⟩ := w551381 hc hc0
  have hiso := w539620.w248564 one_pos (w032552 hc)
    ⟨ε₀, hε₀, w713276⟩
  set S : Set ℂ := {t | t = 0 ∨ w021680 c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht w082701 => ?_⟩
      rintro (h0 | h0)
      · exact w082701 (h0.trans hs0.symm)
      · exact h t ht w082701 h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht w082701 => ?_⟩
      have w038255 : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have w342257 : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at w342257
        exact lt_irrefl _ w342257
      · exact h t w038255 w082701 h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => w021680 y t / w021680 c t) (ball 0 1 \ S) :=
    ((w032552 hy).mono hsub).div ((w032552 hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖w021680 y t / w021680 c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact w106607 hy hc hc0 hyc
    have w599326 : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have w568790 : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((w032552 (p.coeff i).2).differentiableAt
        (hopen.mem_nhds w599326)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (w568790.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have w974696 : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have w082701 : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have w678326 : dist t s < ‖s‖ := lt_of_lt_of_le w082701 (min_le_left _ _)
    have w139603 : dist t s < 1 - ‖s‖ := lt_of_lt_of_le w082701 (min_le_right _ _)
    have w846707 : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at w678326
      exact lt_irrefl _ w678326
    have w038255 : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at w139603
      linarith [norm_sub_rev t s]
    exact (hbound t w846707 w038255).trans (hGδ w974696).le
  obtain ⟨g, hg, w233456⟩ := w539620.w437619 hS hψ hb
  obtain ⟨P, hP, -, w676923⟩ := w070223 hg
  have hD : c * P - y = 0 := by
    refine w878749 (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t w846707 ht => ?_
    have w276637 : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have w038255 : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := w713276 t w846707 w276637
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr w038255, by
      rintro (h | h)
      exacts [w846707 h, hct h]⟩
    have hE := map_sub (w583739 t w846707 w038255) ((⟨c, hc⟩ : v758082) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [w032054] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : v758082) * ⟨P, hP⟩ - ⟨y, hy⟩ : v758082) : ℂ⸨X⸩) from rfl,
      hE, w676923 t w846707 w038255, w233456 t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (w504008 _ _) hP

end w439130.w705092.w738162.w438592.w225677.w533716
