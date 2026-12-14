import Mathlib
import P.M33870
import P.M62015
import P.M85065

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

theorem w186419 (F : Type) [Field F] [NumberField F] (x : ℝ) (hx : 0 ≤ x) :
    ({w : HeightOneSpectrum (𝓞 F) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧
        ¬ (Ideal.absNorm w.asIdeal).Prime}.ncard : ℝ) ≤ Module.finrank ℚ F * √x := by
  classical
  have hfin : {w : HeightOneSpectrum (𝓞 F) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧
      ¬ (Ideal.absNorm w.asIdeal).Prime}.Finite :=
    (v648205.v481545.w919143 (K := F) ⌊x⌋₊).subset (by
      intro w hw
      obtain ⟨h1, _⟩ := hw
      exact Nat.le_floor h1)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have w428092 : ∀ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal).minFac ∈
      (Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    obtain ⟨hwx, hwp⟩ := hw
    obtain ⟨p, f, hp, hf, hN⟩ := v648205.v481545.w732175 w
    rw [hN, hp.pow_minFac hf.ne']
    have hf2 : 2 ≤ f := by
      by_contra hcon
      have hf1 : f = 1 := by omega
      apply hwp
      rw [hN, hf1, pow_one]
      exact hp
    have hpx : (p : ℝ) ^ 2 ≤ x := by
      have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ ((p ^ f : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right hp.pos hf2
      rw [hN] at hwx
      push_cast at h1 hwx
      linarith
    have hpy : p ≤ ⌊√x⌋₊ := Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) hx).2 hpx)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  have w423081 : ∀ p ∈ (Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime,
      (hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p)).card ≤
        Module.finrank ℚ F := by
    intro p w167635
    have hp : p.Prime := (Finset.mem_filter.1 w167635).2
    have hdvd : ∀ v ∈ hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p),
        p ∣ Ideal.absNorm v.asIdeal := by
      intro v w573381
      rw [← (Finset.mem_filter.1 w573381).2]
      exact Nat.minFac_dvd _
    have hsum := v648205.v481545.w245201 p hp _ hdvd
    have w800715 : ∀ v ∈ hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p),
        Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal) := by
      intro v w573381
      obtain ⟨q, f, hq, hf, hN⟩ := v648205.v481545.w732175 v
      have w713276 : Ideal.absNorm v.asIdeal ≠ 0 := by
        rw [hN]
        exact pow_ne_zero _ hq.ne_zero
      apply Real.log_le_log (by exact_mod_cast hp.pos)
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero w713276) (hdvd v w573381)
    have h3 : ((hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p)).card : ℝ) *
        Real.log p ≤ Module.finrank ℚ F * Real.log p := by
      calc ((hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p)).card : ℝ) *
            Real.log p
          = ∑ v ∈ hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p),
              Real.log p := by simp
        _ ≤ ∑ v ∈ hfin.toFinset.filter (fun w => (Ideal.absNorm w.asIdeal).minFac = p),
              Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_le_sum w800715
        _ ≤ _ := hsum
    have w800614 : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact_mod_cast le_of_mul_le_mul_right h3 w800614
  have hcard := Finset.card_le_mul_card_image_of_maps_to w428092 _ w423081
  have ht : ((Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime).card ≤ ⌊√x⌋₊ := by
    have hsub : (Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime ⊆
        (Finset.range (⌊√x⌋₊ + 1)).erase 0 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_erase.2 ⟨hp.2.ne_zero, hp.1⟩
    calc ((Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime).card
        ≤ ((Finset.range (⌊√x⌋₊ + 1)).erase 0).card := Finset.card_le_card hsub
      _ = ⌊√x⌋₊ := by
        rw [Finset.card_erase_of_mem (by simp)]
        simp
  have hy : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  calc (hfin.toFinset.card : ℝ)
      ≤ ((Module.finrank ℚ F * ((Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime).card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ Module.finrank ℚ F * √x := by
      push_cast
      gcongr
      exact le_trans (by exact_mod_cast ht) hy

theorem w506087 (F : Type) [Field F] [NumberField F] :
    ({w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.ncard : ℝ) *
      Real.log 2 ≤ w025156 F := by
  classical
  have hD0 : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hsub : ∀ w : HeightOneSpectrum (𝓞 F), w.asIdeal ∣ differentIdeal ℤ (𝓞 F) →
      Ideal.absNorm w.asIdeal ∣ (discr F).natAbs := by
    intro w hw
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact map_dvd Ideal.absNorm hw
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    (v648205.v481545.w919143 (K := F) (discr F).natAbs).subset (fun w hw =>
      Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hsub w hw))
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hmem : ∀ w ∈ hfin.toFinset, w.asIdeal ∣ differentIdeal ℤ (𝓞 F) := fun w hw => by
    rw [Set.Finite.mem_toFinset] at hw
    exact hw
  have w728137 : ∏ w ∈ hfin.toFinset, w.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
    apply Finset.prod_dvd_of_coprime _ hmem
    intro a _ b _ hab
    exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne a.isMaximal b.isMaximal
      (fun h => hab (HeightOneSpectrum.ext h)))
  have hnorm : ∏ w ∈ hfin.toFinset, Ideal.absNorm w.asIdeal ∣ (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F), ← map_prod]
    exact map_dvd Ideal.absNorm w728137
  have h2 : 2 ^ hfin.toFinset.card ≤ ∏ w ∈ hfin.toFinset, Ideal.absNorm w.asIdeal := by
    apply Finset.pow_card_le_prod
    intro w _
    obtain ⟨p, f, hp, hf, hN⟩ := v648205.v481545.w732175 w
    rw [hN]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  have h3 : 2 ^ hfin.toFinset.card ≤ (discr F).natAbs :=
    h2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hnorm)
  have h4 : (2 : ℝ) ^ hfin.toFinset.card ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h3
  unfold w025156
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h4

theorem w368382 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (w : HeightOneSpectrum (𝓞 F))
    (h : ¬ ((Ideal.absNorm w.asIdeal : ℤ) ∣ discr L)) : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
  intro hw
  apply h
  have h1 : Ideal.absNorm w.asIdeal ∣ (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact map_dvd Ideal.absNorm hw
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h2 : (discr F).natAbs ∣ (discr L).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)]
    exact Dvd.dvd.mul_left (dvd_pow_self _ Module.finrank_pos.ne') _
  exact Int.natCast_dvd.2 (h1.trans h2)

end

end w636409
end v648205
