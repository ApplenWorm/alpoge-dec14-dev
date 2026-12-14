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

namespace w173083

theorem w549944 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : 0 < γ) (h1 : γ < 1)
    (m n : ℤ) : γ ^ m ≤ γ ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ h0 h1

theorem v537254 {Γ ι : Type*} [LinearOrderedCommGroupWithZero Γ] [Fintype ι] [Nonempty ι] {γ : Γ}
    (h0 : 0 < γ) (h1 : γ < 1) (P : Finset (ℕ × ℤ)) (W : ℕ) (hw : ∀ p ∈ P, 0 < p.2 ∧ p.2 ∣ (W : ℤ))
    (c : ι → ℕ × ℤ → Γ) (w713276 : ∀ a, ∃ p ∈ P, c a p ≠ 0)
    (w462571 : ∀ a p, c a p ≠ 0 → ∃ n : ℤ, c a p = (γ ^ n) ^ W) : ∃ e : ℤ,
    (∀ j : ℤ, (∀ a, ∃ p ∈ P, γ ^ (j * p.2) ≤ c a p) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ P, γ ^ (e * p.2) * c a p ≤ 1) ∧ ∀ a, ∃ p ∈ P, 1 ≤ γ ^ (e * p.2) * c a p := by
  have w420389 : ∀ a p, ∃ n : ℤ, c a p ≠ 0 → c a p = (γ ^ n) ^ W := by
    intro a p
    by_cases h : c a p = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨n, hn⟩ := w462571 a p h
      exact ⟨n, fun _ => hn⟩
  choose n hn using w420389
  set t : ι → ℕ × ℤ → ℤ := fun a p => n a p * ((W : ℤ) / p.2) with ht
  have key : ∀ a, ∀ p ∈ P, c a p ≠ 0 → c a p = γ ^ (t a p * p.2) := by
    intro a p hp hc
    rw [hn a p hc, ← zpow_natCast, ← zpow_mul]
    congr 1
    obtain ⟨hpos, hdvd⟩ := hw p hp
    rw [ht]
    simp only
    rw [mul_assoc, Int.ediv_mul_cancel hdvd]
  have w159613 : ∀ a, ∃ q ∈ P.filter (fun p => c a p ≠ 0), ∀ p ∈ P.filter (fun p => c a p ≠ 0),
      t a q ≤ t a p := by
    intro a
    obtain ⟨p, hp, hc⟩ := w713276 a
    exact Finset.exists_min_image _ (t a) ⟨p, Finset.mem_filter.2 ⟨hp, hc⟩⟩
  choose q hq w286472 using w159613
  obtain ⟨a₀, -, ha₀⟩ :=
    Finset.exists_max_image Finset.univ (fun a => t a (q a)) Finset.univ_nonempty
  refine ⟨-t a₀ (q a₀), ?_, ?_, ?_⟩
  · intro j
    rw [neg_neg]
    constructor
    · intro h
      obtain ⟨p, hp, hle⟩ := h a₀
      have hc : c a₀ p ≠ 0 := by
        intro hc
        rw [hc] at hle
        exact (zpow_pos h0 _).ne' (le_antisymm hle zero_le)
      rw [key a₀ p hp hc, w549944 h0 h1] at hle
      have hpos := (hw p hp).1
      have := w286472 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      have : t a₀ p ≤ j := le_of_mul_le_mul_right hle hpos
      omega
    · intro hj a
      obtain ⟨w681560, hqc⟩ := Finset.mem_filter.1 (hq a)
      refine ⟨q a, w681560, ?_⟩
      rw [key a (q a) w681560 hqc, w549944 h0 h1]
      have hpos := (hw (q a) w681560).1
      have := ha₀ a (Finset.mem_univ _)
      exact mul_le_mul_of_nonneg_right (by omega) hpos.le
  · refine ⟨a₀, fun p hp => ?_⟩
    by_cases hc : c a₀ p = 0
    · rw [hc, mul_zero]
      exact zero_le
    · rw [key a₀ p hp hc, ← zpow_add₀ h0.ne', ← zpow_zero γ, w549944 h0 h1]
      have hpos := (hw p hp).1
      have := w286472 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      rw [← add_mul]
      exact mul_nonneg (by omega) hpos.le
  · intro a
    obtain ⟨w681560, hqc⟩ := Finset.mem_filter.1 (hq a)
    refine ⟨q a, w681560, ?_⟩
    rw [key a (q a) w681560 hqc, ← zpow_add₀ h0.ne', ← zpow_zero γ, w549944 h0 h1]
    have hpos := (hw (q a) w681560).1
    have := ha₀ a (Finset.mem_univ _)
    rw [← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) hpos.le

theorem w537348 (g : ℕ) : w767092 g ⊆ w740608 g := by
  intro q hq
  simp only [w767092, w740608, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
  omega

theorem w472390 (g : ℕ) : ∀ q ∈ w767092 g, 0 < q.2 ∧ q.2 ∣ ((small g : ℕ) : ℤ) := by
  intro q hq
  simp only [w767092, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨-, h1, h2⟩ := hq
  refine ⟨by omega, ?_⟩
  have hq : q.2 = ((q.2.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hq, Int.natCast_dvd_natCast, small]
  apply Nat.dvd_factorial (by omega)
  have : q.2.toNat ≤ (4 * g + 2) ^ 2 := by
    have h3 : ((q.2.toNat : ℕ) : ℤ) ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast h3
  exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem w447669 {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (j w : ℤ) :
    O.valuation (((s ^ j : Kˣ) : K) ^ w) = O.valuation (s : K) ^ (j * w) := by
  rw [map_zpow₀, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_mul]

end w173083

theorem w173083 : v366395 := by
  intro w092569 g S₀ Q co cell hg hD K _ _ r C C' w365541 w167635 w721173 O s hs hyp
  obtain ⟨-, hr, hrange, hnz⟩ := w092569 g S₀ Q co cell hg hD K r C C' w365541 w167635 w721173
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : 0 < O.valuation (s : K) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 s.ne_zero
  obtain ⟨e, h1, h2, h3⟩ := w173083.v537254 h0 hs (w767092 g) (small g) (w173083.w472390 g)
    (fun a p => O.valuation ((C' a).c p.1 p.2))
    (fun a => by
      obtain ⟨p, hp, hc⟩ := hnz a
      exact ⟨p, hp, (Valuation.ne_zero_iff _).2 hc⟩)
    (fun a p hc => by
      obtain ⟨n, hn⟩ := hyp a p.1 p.2 ((Valuation.ne_zero_iff _).1 hc)
      refine ⟨n, ?_⟩
      simp only [hn, Units.val_zpow_eq_zpow_val, map_zpow₀])
  refine ⟨e, fun j => ?_, ?_, fun a => ?_⟩
  · rw [← h1 j]
    constructor
    · intro hB a
      have hmem : (C' a).v812463 co ∈ Prod.snd '' Q.w382262 (C.v812463 co) := hrange ▸ ⟨a, rfl⟩
      obtain ⟨z, hz, hz2⟩ := hmem
      obtain ⟨p, hp, hle⟩ := hB z hz
      refine ⟨co p, (hD.box.2.2 p).1 hp, ?_⟩
      rw [w173083.w447669, hD.box.2.1 p, hz2] at hle
      exact hle
    · intro hA z hz
      have hmem : z.2 ∈ Set.range (fun a => (C' a).v812463 co) := hrange ▸ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hmem
      obtain ⟨q, hq, hle⟩ := hA a
      have hq' : q ∈ Set.range co := by
        rw [hD.box.1]
        exact w173083.w537348 g hq
      obtain ⟨p, rfl⟩ := hq'
      refine ⟨p, (hD.box.2.2 p).2 hq, ?_⟩
      rw [w173083.w447669, hD.box.2.1 p, ← ha]
      exact hle
  · obtain ⟨a, ha⟩ := h2
    refine ⟨a, fun p hp => ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, w173083.w447669]
    exact ha p hp
  · obtain ⟨p, hp, h⟩ := h3 a
    exact ⟨p, hp, by rw [map_mul, w173083.w447669]; exact h⟩

end w439130.w705092.w541206.w676963
