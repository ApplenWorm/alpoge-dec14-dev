module
public import P.M62182
public import P.M88607
public import P.M84226
public import P.M44964

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem w904049 {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (γ : SL(2, ℤ))
    (τ : ℍ) : w822730 (w924160 fun n => c * b n - d * e n) γ τ =
      c * w822730 (w924160 b) γ τ - d * w822730 (w924160 e) γ τ := by
  simp only [w822730, w067997 hb he]
  ring

private theorem w344455 (hU : w944073) {a : ℕ → ℤ} {M N : ℕ}
    (k : ℕ) (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, w822730 (w924160 a) γ τ = w822730 (w924160 a) γ τ')
    (hMN : M ∣ N) (w287166 : 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ, w822730 (w924160 fun n => a (2 ^ k * n)) γ τ =
      2 ^ k * w822730 (w924160 a) γ τ + w822730 (w924160 a) g τ := by
  obtain ⟨ρ, δ, hδ⟩ := hU N 2 k Nat.prime_two w287166 γ hγ
  have hh : 0 < 2 ^ k := by positivity
  obtain ⟨g, hg, w741465⟩ := w522328 (Φ := w924160 a) (h := 2 ^ k) hh hMN hΦ hγ
    ρ δ fun i => ⟨(hδ i).1, by push_cast; exact (hδ i).2⟩
  refine ⟨g, hg, fun τ => ?_⟩
  have h := w741465 τ
  rw [w627280 ha hh, w627280 ha hh] at h
  push_cast at h
  exact h

private theorem w829725 {a : ℕ → ℤ} {M N : ℕ}
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, w822730 (w924160 a) γ τ = w822730 (w924160 a) γ τ')
    (w708934 : ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N) (k : ℤ) (w578897 : 1 ≤ k) (hk : 6 * k ≤ 60)
    (H : ∀ γ ∈ Gamma0 N, ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      k * w822730 (w924160 a) γ τ = w822730 (w924160 a) g τ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧ ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
      m * (w924160 a (γ • τ) - w924160 a τ) = w924160 a (γ' • τ) - w924160 a τ := by
  refine ⟨(6 * k).toNat, by omega, by omega, fun γ hγ => ?_⟩
  obtain ⟨g, hg, w741465⟩ := H _ (w708934 γ hγ)
  refine ⟨g, hg, fun τ => ?_⟩
  have w911673 := w398141 hΦ hγ 6 τ
  rw [zpow_ofNat] at w911673
  have hm : (((6 * k).toNat : ℕ) : ℂ) = ((6 * k : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  change _ * w822730 (w924160 a) γ τ = w822730 (w924160 a) g τ
  rw [← w741465 τ, w911673, hm]
  push_cast
  ring

theorem w202906 : w283263 := by
  intro hE hU hH W M f a hM w904687 hC
  have ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n :=
    fun q hq => hC.w485277 hq
  have hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, w822730 (w924160 a) γ τ = w822730 (w924160 a) γ τ' :=
    fun γ hγ τ τ' => (hE M f a hM hC).2.2.1 γ hγ τ τ'
  have hΓ : Gamma1 M ≤ Gamma0 M := Gamma1_in_Gamma0 M
  obtain ⟨N, hMN, w287166, w708934⟩ : ∃ N : ℕ, M ∣ N ∧ 2 ∣ N ∧ ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N := by
    rcases Nat.even_or_odd M with w000881 | hodd
    · exact ⟨M, dvd_rfl, even_iff_two_dvd.mp w000881, fun γ hγ => Subgroup.pow_mem _ hγ 6⟩
    · exact ⟨2 * M, dvd_mul_left M 2, dvd_mul_right 2 M, fun γ hγ => w512028 hodd hγ⟩
  have w445558 := fun n => w904687.2.2 2 n Nat.prime_two
  have w158765 := fun q (hq : ‖q‖ < 1) => w364585 ha (h := 2 ^ 1) (by norm_num) hq
  set t := w083312 W 2 with ht
  by_cases hb : (2 : ℤ) ∣ W.Δ
  ·
    have w038255 : t ^ 2 ≤ 1 := by
      have := (hH W 2 Nat.prime_two).2 (by exact_mod_cast hb)
      rw [← ht] at this
      rw [this]
      split_ifs <;> norm_num
    have w802162 : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -2 by omega]
      · nlinarith [show 2 ≤ t by omega]
    have w639332 : (fun n => a (2 ^ 1 * n)) = fun n => t * a n - 0 * a n := by
      funext n
      rw [pow_one, w445558 n]
      simp [w264385, hb]
    refine w829725 hΦ w708934 (2 - t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g, hg, w741465⟩ := w344455 hU 1 ha hΦ hMN w287166 hγ
    refine ⟨g⁻¹, inv_mem hg, fun τ => ?_⟩
    have h := w741465 τ
    rw [w639332, w904049 ha ha] at h
    have hinv := w398141 hΦ (hΓ hg) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [hinv]
    push_cast at h ⊢
    linear_combination -h
  ·
    have w764235 : t ^ 2 ≤ 8 := by
      have := (hH W 2 Nat.prime_two).1 (by exact_mod_cast hb)
      rw [← ht] at this
      push_cast at this
      linarith
    have w802162 : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -3 by omega]
      · nlinarith [show 3 ≤ t by omega]
    have w639332 : (fun n => a (2 ^ 2 * n)) = fun n => t * a (2 ^ 1 * n) - 2 * a n := by
      funext n
      have h4 : 2 ^ 2 * n = 2 * (2 * n) := by ring
      rw [h4, w445558 (2 * n), pow_one]
      simp [w264385, hb]
    refine w829725 hΦ w708934 (6 - 2 * t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g₂, hg₂, w881368⟩ := w344455 hU 1 ha hΦ hMN w287166 hγ
    obtain ⟨g₄, hg₄, w707723⟩ := w344455 hU 2 ha hΦ hMN w287166 hγ
    refine ⟨g₂ ^ t * g₄⁻¹, mul_mem (zpow_mem hg₂ t) (inv_mem hg₄), fun τ => ?_⟩
    have h2 := w881368 τ
    have h4 := w707723 τ
    rw [w639332, w904049 w158765 ha, h2] at h4
    have hinv := w398141 hΦ (hΓ hg₄) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [w214587 hΦ (hΓ (zpow_mem hg₂ t)), w398141 hΦ (hΓ hg₂), hinv]
    push_cast at h4 ⊢
    linear_combination -h4

end w387988
