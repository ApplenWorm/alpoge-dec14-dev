module

public import P.M69642
public import P.M15486

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w449887 {δ : ℝ} (hδ : 0 < δ) (f : ℤ → ℝ) (s : Finset ℤ) (hf : ∀ i ∉ s, f i = 0) :
    ∫ a : ℝ, f ⌈a / δ⌉ = δ * ∑ i ∈ s, f i := by
  have hcell : ∀ (a : ℝ) (i : ℤ), a ∈ Set.Ioc ((i - 1) * δ) (i * δ) ↔ ⌈a / δ⌉ = i := fun a i => by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ, Set.mem_Ioc]
  have hsum : ∀ a : ℝ, f ⌈a / δ⌉ = ∑ i ∈ s, (Set.Ioc ((i - 1) * δ) (i * δ)).indicator (fun _ => f i) a := fun a => by
    classical
    simp only [Set.indicator_apply, hcell, Finset.sum_ite_eq]
    split_ifs with h
    exacts [rfl, hf _ h]
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const measure_Ioc_lt_top.ne), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by nlinarith), smul_eq_mul]
  ring

theorem w413131 {α β L C : Type*} [SemilatticeSup L] [OrderBot L] [CompleteLattice C] (Φ : L → C)
    (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  obtain ⟨e', w681963⟩ := he.hasRightInverse
  refine le_antisymm (le_iInf fun s => iInf_le_of_le (s.image e') (le_of_eq ?_))
    (le_iInf fun s => iInf_le_of_le (s.image e) (le_of_eq ?_))
  · simp only [Finset.sup_image, Function.comp_def, w681963 _]
  · simp only [Finset.sup_image, Function.comp_def]

variable {L : Type} [w694147 L] {y z : w560912 L} {δ R R' : ℝ}

theorem w560912.w181919 {y' z' : w560912 L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : (y' ⊞₂ z').step c = (y ⊞₂ z).step (θ c) := by
  rw [w560912.w823686, w560912.w823686]
  refine θ.surjective.iInf_congr θ fun c' => ?_
  simp only [Set.mem_Iio, θ.lt_iff_lt, hy, hz, h]
  exact iInf_congr fun _ => (hφ.iSup_comp fun a => y.step a ⊓ z.step (θ c' - a)).symm

namespace w510657

theorem v200390 (hy : w510657 y δ R) (a : ℝ) : y.step a = y.step ((⌈a / δ⌉ : ℤ) * δ) := by rw [mul_comm]; exact hy.1 a

theorem w616492 (hδ : 0 < δ) (hy : w510657 y δ R) {r : ℕ} (hr : ⌊R / δ⌋₊ ≤ r) :
    v631890.w937865 r (fun j : ℤ => y.step (j * δ)) ∧ y.step ((-r : ℤ) * δ) = ⊤ := by
  have hanti : Antitone fun j : ℤ => y.step (j * δ) := fun i j h =>
    y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 h) hδ.le)
  have hlt : R / δ < r + 1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hr)
  have htop : y.step ((-r : ℤ) * δ) = ⊤ := by
    refine top_le_iff.1 (hy.2.1.ge.trans ((hy.v200390 _).le.trans (hanti ?_)))
    rw [Int.le_ceil_iff, neg_div]
    push_cast
    linarith
  refine ⟨⟨hanti, fun j => le_top.trans htop.ge, fun j hj => hy.2.2 _ ?_⟩, htop⟩
  have : (r : ℝ) + 1 ≤ j := by exact_mod_cast hj
  exact (div_lt_iff₀ hδ).1 (hlt.trans_le this)

theorem w316778 (hδ : 0 < δ) (hy : w510657 y δ R) (c a : ℝ) : y.step a ⊓ z.step (c - a) ≤
    y.step ((⌈a / δ⌉ : ℤ) * δ) ⊓ z.step (c - (⌈a / δ⌉ : ℤ) * δ) :=
  inf_le_inf (hy.v200390 a).le (z.anti (sub_le_sub_left ((div_le_iff₀ hδ).1 (Int.le_ceil _)) c))

theorem w789773 (hδ : 0 < δ) (hz : w510657 z δ R') (c : ℝ) (j : ℤ) :
    z.step (c - j * δ) = z.step ((⌈c / δ⌉ - j : ℤ) * δ) := by
  rw [hz.v200390, sub_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_sub_intCast]

theorem w074669 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R') (c : ℝ) : (y ⊞₂ z).step c =
    v631890.conv ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉ := by
  have w512847 := (hz.w616492 hδ le_rfl).1.anti
  have hsup : ∀ c', ⨆ a, y.step a ⊓ z.step (c' - a) =
      v631890.conv ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c' / δ⌉ := fun c' => by
    refine le_antisymm (iSup_le fun a => (hy.w316778 hδ c' a).trans ?_) (Finset.sup_le fun j _ => ?_)
    · rw [hz.w789773 hδ]
      exact v631890.w235135 (hy.w616492 hδ le_rfl).1 w512847 _ _
    · exact le_iSup_of_le (j * δ) (by rw [hz.w789773 hδ])
  rw [w560912.w823686]
  simp only [hsup]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => Finset.sup_mono_fun fun j _ => inf_le_inf_left _ (w512847 ?_))
  · obtain ⟨c', h₁, h₂⟩ := exists_between ((lt_div_iff₀ hδ).1 (Int.ceil_eq_iff.1 (rfl : ⌈c / δ⌉ = _)).1)
    have : ⌈c' / δ⌉ = ⌈c / δ⌉ := Int.ceil_eq_iff.2
      ⟨(lt_div_iff₀ hδ).2 h₁, (div_le_div_of_nonneg_right h₂.le hδ.le).trans (Int.le_ceil _)⟩
    exact iInf₂_le_of_le c' h₂ (by rw [this])
  · exact sub_le_sub_right (Int.ceil_mono (div_le_div_of_nonneg_right (le_of_lt hc') hδ.le)) j

theorem v665726 : w510657 (0 : w560912 L) 1 0 := by
  refine ⟨fun a => ?_, by simp [w560912.w767154], fun a ha => by simp [w560912.w767154, ha]⟩
  have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  simp [w560912.w767154, this]
end w510657

theorem w619842 {x : ℝ} (hx : 1 ≤ x) :
    ∃ q : ℕ, 2 * ⌊x⌋₊ ≤ 2 ^ q ∧ (2 : ℝ) ^ q * (q + 1) ≤ 24 * x * Real.log (2 * x) := by
  have hr : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  obtain ⟨p, hp, hp'⟩ : ∃ p, 2 ^ p ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < 2 ^ (p + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two _⟩
  refine ⟨p + 2, by rw [pow_succ] at hp' ⊢; omega, ?_⟩
  have h₁ : (2 : ℝ) ^ p ≤ x := le_trans (by exact_mod_cast hp) (Nat.floor_le (by linarith))
  have h₂ : (p + 1 : ℝ) * Real.log 2 ≤ Real.log (2 * x) := by
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    rwa [← pow_succ', Real.log_pow, Nat.cast_succ] at this
  have h₃ : (p + 3 : ℝ) ≤ 6 * Real.log (2 * x) := by
    have := Real.log_two_gt_d9
    nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  calc (2 : ℝ) ^ (p + 2) * ((p + 2 : ℕ) + 1) = 4 * (2 ^ p * (p + 3)) := by push_cast; ring
    _ ≤ 4 * (x * (6 * Real.log (2 * x))) := by gcongr
    _ = _ := by ring

end w357961
