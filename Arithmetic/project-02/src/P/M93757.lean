import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w777392

theorem w449236 (G : w987144) (k : ℤ) :
    G.ι ((G.s ^ k : G.Kˣ) : G.K) =
      ((fun t : ℂ => t ^ k : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  have w083233 : ∀ m : ℕ, G.ι ((G.s ^ m : G.Kˣ) : G.K) =
      ((fun t : ℂ => t ^ m : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    intro m
    have h1 : ((fun t : ℂ => t ^ m) : ℂ → ℂ) = (id : ℂ → ℂ) ^ m := by
      funext t; simp
    rw [Units.val_pow_eq_pow_val, map_pow, G.coord, h1, Filter.Germ.coe_pow]
  cases k with
  | ofNat m =>
    have := w083233 m
    simpa [zpow_natCast] using this
  | negSucc m =>
    have hx0 : ((G.s ^ (m + 1) : G.Kˣ) : G.K) ≠ 0 := Units.ne_zero _
    have hinv : ((G.s ^ (Int.negSucc m) : G.Kˣ) : G.K) =
        ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹ := by
      rw [zpow_negSucc, Units.val_inv_eq_inv_val]
    have w728137 : G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K) *
        ((fun t : ℂ => t ^ (Int.negSucc m) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
      rw [w083233, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [Pi.mul_apply, Pi.one_apply]
      rw [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero _ ht')]
    rw [hinv]
    calc G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹
        = G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹ * (G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K) *
          ((fun t : ℂ => t ^ (Int.negSucc m) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ)) := by
          rw [w728137, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hx0, map_one, one_mul]

theorem v587328 {N : ℕ} (hN : 0 < N) {P : ℂ → Prop}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P (t ^ N)) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, w366117⟩ := h
  refine ⟨ε ^ N, pow_pos hε N, fun s hs hs0 => ?_⟩
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s hN
  have w846707 : t ≠ 0 := by
    rintro rfl
    exact hs0 (by simp [zero_pow hN.ne'])
  have w276637 : dist t 0 < ε := by
    rw [dist_zero_right] at hs ⊢
    rw [norm_pow] at hs
    exact lt_of_pow_lt_pow_left₀ N hε.le hs
  exact w366117 w276637 w846707

end w777392

theorem w777392 : w155461 := by
  intro w932139 G R X _ ρ σ N len ρ' w hN hA hex
  obtain ⟨-, -, w472461, -, -⟩ := w932139 G
  obtain ⟨w702372, w308160⟩ := hex
  obtain ⟨l1, -, w239942⟩ := Finset.exists_max_image Finset.univ
    (fun l => G.O.valuation (ρ' (w l))) ⟨w702372, Finset.mem_univ _⟩
  have w350689 : ρ' (w l1) ≠ 0 := by
    intro h
    have := w239942 w702372 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact w308160 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  obtain ⟨n, hn⟩ := w472461 _ w350689
  have hle : ∀ l, G.O.valuation (ρ' (w l)) ≤ G.O.valuation ((G.s ^ n : G.Kˣ) : G.K) :=
    fun l => hn ▸ w239942 l (Finset.mem_univ _)
  refine ⟨n, ⟨hle, l1, hn⟩, ?_⟩
  have hsn : G.O.valuation ((G.s ^ n : G.Kˣ) : G.K) *
      G.O.valuation ((G.s ^ (-n) : G.Kˣ) : G.K) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      map_one]
  have hb : ∀ l, ρ' (w l) * ((G.s ^ (-n) : G.Kˣ) : G.K) ∈ G.O := by
    intro l
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, ← hsn]
    exact mul_le_mul_left (hle l) _
  choose h hh hι using fun l => (G.mem _).1 (hb l)
  have hunit : IsUnit (⟨_, hb l1⟩ : G.O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    show G.O.valuation (ρ' (w l1) * ((G.s ^ (-n) : G.Kˣ) : G.K)) = 1
    rw [map_mul, hn, hsn]
  have w754179 : h l1 0 ≠ 0 := by
    rw [← G.value ⟨_, hb l1⟩ (h l1) (hh l1) (hι l1)]
    exact (hunit.map G.ev).ne_zero
  have w264725 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ l, ρ (σ (t ^ N)) (w l) = h l t * t ^ n := by
    refine Filter.eventually_all.2 fun l => ?_
    have : ((fun t : ℂ => ρ (σ (t ^ N)) (w l) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
        ((h l * fun t : ℂ => t ^ n : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
      rw [Filter.Germ.coe_mul, ← hι l, ← w777392.w449236, ← map_mul, mul_assoc,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
      exact (hA (w l)).symm
    exact Filter.Germ.coe_eq.1 this
  set H : ℂ → ℝ := fun t => ∑ l, ‖h l t‖ ^ 2 with w736681
  have w069535 : ContinuousAt H 0 := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin len))
      (fun l _ => ((hh l).continuousAt.norm.pow 2 : ContinuousAt (fun t => ‖h l t‖ ^ 2) 0))
    exact this
  have w152520 : 0 < H 0 := by
    have h1 : ‖h l1 0‖ ^ 2 ≤ H 0 :=
      Finset.single_le_sum (f := fun l => ‖h l 0‖ ^ 2) (fun l _ => by positivity)
        (Finset.mem_univ l1)
    have h2 : 0 < ‖h l1 0‖ ^ 2 := by positivity
    linarith
  have w000881 := (w069535.log w152520.ne').eventually (Metric.ball_mem_nhds _ one_pos)
  have hpos := w069535.eventually (lt_mem_nhds w152520)
  have key : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      |v668546 ρ w (σ (t ^ N)) - n * Real.log (‖t‖ ^ 2)| ≤ |Real.log (H 0)| + 1 := by
    filter_upwards [w264725, self_mem_nhdsWithin, nhdsWithin_le_nhds w000881,
      nhdsWithin_le_nhds hpos] with t ht w846707 hd hp
    have w842969 : t ≠ 0 := w846707
    have hnt : 0 < ‖t‖ ^ 2 := by positivity
    have hsum : w772194.w142498 (fun l => ρ (σ (t ^ N)) (w l)) = (‖t‖ ^ 2) ^ n * H t := by
      simp only [w772194.w142498, ht, w736681, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_zpow, mul_pow, mul_comm, ← zpow_natCast (‖t‖ ^ n) 2,
        ← zpow_natCast (‖t‖) 2, ← zpow_mul, ← zpow_mul, mul_comm n]
    have hw : v668546 ρ w (σ (t ^ N)) = n * Real.log (‖t‖ ^ 2) + Real.log (H t) := by
      unfold v668546
      rw [hsum, Real.log_mul (zpow_pos hnt n).ne' hp.ne', Real.log_zpow]
    rw [hw, add_sub_cancel_left]
    have hd' : |Real.log (H t) - Real.log (H 0)| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hd
    have := abs_sub_abs_le_abs_sub (Real.log (H t)) (Real.log (H 0))
    linarith
  unfold w253765
  refine ⟨|Real.log (H 0)| + 1, w777392.v587328 hN ?_⟩
  filter_upwards [key, self_mem_nhdsWithin] with t hk w846707
  have w842969 : t ≠ 0 := w846707
  have heq : ((n : ℝ) / (N : ℝ)) * Real.log (‖t ^ N‖ ^ 2) = n * Real.log (‖t‖ ^ 2) := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [norm_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.log_pow]
    field_simp
  rw [heq]
  exact hk

end w439130.w705092.w541206.w676963
