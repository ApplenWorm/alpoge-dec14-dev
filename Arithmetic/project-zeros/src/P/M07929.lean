module

public import P.M69642
public import P.M15486

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w449887 {δ : ℝ} (hδ : 0 < δ) (f : ℤ → ℝ) (s : Finset ℤ)
    (hf : ∀ i ∉ s, f i = 0) :
    ∫ a : ℝ, f ⌈a / δ⌉ = δ * ∑ i ∈ s, f i := by
  have key : ∀ a : ℝ, f ⌈a / δ⌉ =
      ∑ i ∈ s, (Set.Ioc ((i - 1 : ℝ) * δ) (i * δ)).indicator (fun _ => f i) a := fun a => by
    simp only [Set.indicator_apply, Set.mem_Ioc, ← lt_div_iff₀ hδ, ← div_le_iff₀ hδ,
      ← Int.ceil_eq_iff, Finset.sum_ite_eq]
    split_ifs with h
    exacts [rfl, hf _ h]
  simp only [key]
  rw [integral_finset_sum _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by rw [sub_mul, one_mul]; linarith), smul_eq_mul]
  ring

theorem w413131 {α β L C : Type*} [SemilatticeSup L] [OrderBot L]
    [CompleteLattice C] (Φ : L → C) (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  refine le_antisymm (le_iInf fun t => iInf_le_of_le (t.image (Function.surjInv he)) ?_)
    (le_iInf fun s => iInf_le_of_le (s.image e) ?_)
  · rw [Finset.sup_image]
    simp only [Function.comp_def, Function.surjInv_eq he, le_refl]
  · rw [Finset.sup_image]
    exact le_rfl

variable {L : Type} [w694147 L] {y z : w560912 L} {δ R R' : ℝ}

theorem w560912.w181919 {y' z' : w560912 L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ)
    (hφ : Function.Surjective φ) (hy : ∀ a, y'.step a = y.step (φ a))
    (hz : ∀ b, z'.step b = z.step (ψ b)) (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) :
    (y' ⊞₂ z').step c = (y ⊞₂ z).step (θ c) := by
  simp only [w560912.w823686, Set.mem_Iio, hy, hz, h]
  rw [← θ.surjective.iInf_comp fun d => ⨅ _ : d < θ c, ⨆ b, y.step b ⊓ z.step (d - b)]
  simp only [θ.lt_iff_lt]
  exact iInf_congr fun c' => iInf_congr fun _ => hφ.iSup_comp fun b => y.step b ⊓ z.step (θ c' - b)

namespace w510657

theorem v200390 (hy : w510657 y δ R) (a : ℝ) : y.step a = y.step ((⌈a / δ⌉ : ℤ) * δ) := by
  rw [hy.1 a, mul_comm]

theorem w616492 (hδ : 0 < δ) (hy : w510657 y δ R) {r : ℕ} (hr : ⌊R / δ⌋₊ ≤ r) :
    v631890.w937865 r (fun j : ℤ => y.step (j * δ)) ∧ y.step ((-r : ℤ) * δ) = ⊤ := by
  have h1 : R / δ < r + 1 := (Nat.lt_floor_add_one _).trans_le (by gcongr)
  have htop : y.step ((-r : ℤ) * δ) = ⊤ := by
    have h2 : (-r : ℤ) ≤ ⌈-R / δ⌉ := by
      rw [Int.le_ceil_iff]
      have := neg_div δ R
      push_cast
      linarith
    refine top_unique ?_
    rw [← hy.2.1, hy.v200390 (-R)]
    exact y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 h2) hδ.le)
  refine ⟨⟨fun i j hij => y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le),
    fun j => le_top.trans_eq htop.symm, fun j hj => hy.2.2 _ ?_⟩, htop⟩
  have h3 : (r : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.2 hj
  rw [gt_iff_lt, ← div_lt_iff₀ hδ]
  linarith

theorem w316778 (hδ : 0 < δ) (hy : w510657 y δ R) (c a : ℝ) : y.step a ⊓ z.step (c - a) ≤
    y.step ((⌈a / δ⌉ : ℤ) * δ) ⊓ z.step (c - (⌈a / δ⌉ : ℤ) * δ) := by
  have h : a ≤ (⌈a / δ⌉ : ℤ) * δ := (div_le_iff₀ hδ).1 (Int.le_ceil _)
  exact inf_le_inf (hy.v200390 a).le (z.anti (by linarith))

theorem w789773 (hδ : 0 < δ) (hz : w510657 z δ R') (c : ℝ) (j : ℤ) :
    z.step (c - j * δ) = z.step ((⌈c / δ⌉ - j : ℤ) * δ) := by
  rw [hz.v200390, sub_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_sub_intCast]

theorem w074669 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R') (c : ℝ) :
    (y ⊞₂ z).step c =
      v631890.conv ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉ := by
  have w512847 : Antitone fun j : ℤ => z.step (j * δ) := fun i j hij =>
    z.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le)
  rw [w560912.w823686]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => Finset.sup_le fun j _ => le_iSup_of_le (j * δ) ?_)
  · obtain ⟨c', h1, h2⟩ := exists_between (show ((⌈c / δ⌉ : ℤ) - 1 : ℝ) * δ < c by
      rw [← lt_div_iff₀ hδ]; linarith [Int.ceil_lt_add_one (c / δ)])
    have hk : ⌈c' / δ⌉ = ⌈c / δ⌉ := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
      exact ⟨h1, h2.le.trans ((div_le_iff₀ hδ).1 (Int.le_ceil _))⟩
    refine (iInf₂_le c' h2).trans (iSup_le fun a => (w316778 hδ hy c' a).trans ?_)
    rw [w789773 hδ hz, hk]
    exact v631890.w235135 (w616492 hδ hy le_rfl).1 w512847 _ _
  · beta_reduce
    rw [w789773 hδ hz]
    have := Int.ceil_mono (div_le_div_of_nonneg_right (Set.mem_Iio.1 hc').le hδ.le)
    exact inf_le_inf_left _ (w512847 (by omega))

theorem v665726 : w510657 (0 : w560912 L) 1 0 := by
  refine ⟨fun a => ?_, by simp [w560912.w767154], fun a ha => by simp [w560912.w767154, not_le.2 ha]⟩
  simp only [w560912.w767154, div_one, one_mul, Int.cast_nonpos, Int.ceil_nonpos]
end w510657

theorem w619842 {x : ℝ} (hx : 1 ≤ x) :
    ∃ q : ℕ, 2 * ⌊x⌋₊ ≤ 2 ^ q ∧ (2 : ℝ) ^ q * (q + 1) ≤ 24 * x * Real.log (2 * x) := by
  set p := Nat.log 2 ⌊x⌋₊
  have hp : (2 : ℝ) ^ p ≤ x := (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.2 hx).ne' :
    (2 : ℝ) ^ p ≤ ⌊x⌋₊).trans (Nat.floor_le (by linarith))
  have w463900 : ((p : ℝ) + 1) * Real.log 2 ≤ Real.log (2 * x) := by
    have := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (p + 1) ≤ 2 * x by rw [pow_succ]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  refine ⟨p + 2, ?_, ?_⟩
  · have h : ⌊x⌋₊ ≤ 2 ^ (p + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    calc 2 * ⌊x⌋₊ ≤ 2 * 2 ^ (p + 1) := by gcongr
      _ = 2 ^ (p + 2) := by ring
  · have hL : (p : ℝ) + 3 ≤ 6 * Real.log (2 * x) := by
      nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    push_cast
    rw [pow_add]
    nlinarith [mul_le_mul hp hL (by positivity) (by linarith)]

end w357961
