import Mathlib
import P.M25284
import P.M96409
import P.M72181
import P.M34209
import P.M77440
import P.M87250

set_option autoImplicit false

namespace v805736.w199456
open Matrix Complex Filter Topology w810138

variable {g : ℕ} {Δ : Subgroup (w467740 g)}

private lemma w771796 {M : ℕ} {τ τ' : w300491 g} {t : ℂ} (T : Finset (w529675 g M))
    (h : w814753 M τ' = t • w814753 M τ) : w344779 M T τ' = t ^ T.card * w344779 M T τ := by
  simp only [w344779, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma w997429 {M : ℕ} (T : Finset (w529675 g M)) (τ : w300491 g) :
    ‖w344779 M T τ‖ ≤ ‖w814753 M τ‖ ^ T.card := by
  rw [w344779, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (w814753 M τ) i

private lemma w274206 {M : ℕ} (hθ : ∀ i, w131941 fun τ : w300491 g => w814753 M τ i)
    (T : Finset (w529675 g M)) : w131941 (w344779 M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [w131941, w344779, differentiableOn_const]
  | insert i T hi ih =>
    simp only [w131941, w344779, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem v584265 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hL : w816164 g M 𝒯) {𝔩 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔩 τ₀)
    (hΔ : w415338 M (v460018 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (w300491 g), ↑E ⊆ v460018 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ w457948 𝔩 τ₀ ∧
      ∀ u, w543006 (v460018 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ v460018 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := w146316
  have h3 := w079355
  have h4 := w701404
  have w911673 := w259420
  have w376869 := w580270
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have w242663 : τ₀ ∈ w499241 g := hN.1
  have hws : v460018 𝔩 τ₀ ⊆ w499241 g := fun τ hτ => hτ.1
  obtain ⟨T, hT, w172530⟩ := hB.w344779 τ₀ w242663
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, w465708, hKc, hK⟩ := w013419 hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, w346719, w873494⟩ := hΦ.inv
  have w355875 : ∀ x ∈ D, Φ x ∈ v460018 𝔩 τ₀ := fun x hx => hΦ.w373349 ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have w446944 := (w376869 g M 𝒯 hL (v460018 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, w131941 fun τ : w300491 g => w814753 M τ i := hB.w499379
  have hwc : ContinuousOn (fun x => ‖w814753 M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (w446944 _ (hθ i)).continuousOn).norm
  have w398848 : ∀ x ∈ D, 0 < ‖w814753 M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (w355875 x hx)))
  have w615507 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.w373349]; exact w465708 hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [w873494 x hx]
    exact hx
  have w721836 : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (w346719.mono (w465708.trans hws))
  obtain ⟨C₆, w664067⟩ := w911673 _ D (Ψ '' K) _ hΦ.op w721836 w615507 hwc w398848
  refine ⟨C₆ * (4 ^ g + 1) ^ w457948 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, w721075, w146077, w636585⟩ := w664067 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact w355875 x (w721075 hx)
  · refine Finset.card_image_le.trans (w146077.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := w446944 _ ((w274206 hθ T).pow (k + 1))
  have hf2 := w365057 hΦ hu.w499379
  have w579418 : ∀ x ∈ E₀, w344779 M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have w351926 : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ v460018 𝔩 τ₀,
      ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ v460018 𝔩 τ₀, ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have w813094 : τ' ∈ Φ '' D := by rw [hΦ.w373349]; exact w465708 hτ'
      obtain ⟨x, hx, rfl⟩ := w813094
      have hxs : Φ x ∈ w499241 g := hws (w355875 x hx)
      have key : ‖w344779 M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖w814753 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        w636585 (fun y => w344779 M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) w579418
          (fun y hy => hPs (Φ y) (w355875 y hy)) x ⟨Φ x, hτ', w873494 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : w344779 M T (v089970 γ.1 (Φ x)) ^ (k + 1) * u (v089970 γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (w344779 M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [w771796 T ht,               hu.inv _ (w355875 x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖w344779 M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖w814753 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨w854751, w792005⟩ := hu.bdd
  have hP0 : ∀ τ ∈ v460018 𝔩 τ₀,
      ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ max w854751 0 * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖w344779 M T τ‖ ≤ ‖w814753 M τ‖ ^ (4 ^ g) := hcard ▸ w997429 T τ
    rw [norm_mul, norm_pow]
    calc ‖w344779 M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖w814753 M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max w854751 0 * ‖w814753 M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((w792005 τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max w854751 0 * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have w855329 : ∀ j : ℕ, ∀ τ ∈ v460018 𝔩 τ₀,
      ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ max w854751 0 / 2 ^ j * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := w351926 _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ v460018 𝔩 τ₀, w344779 M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max w854751 0 / 2 ^ j * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max w854751 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => w855329 j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.w373349]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (w355875 y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ w172530)
  · exact h x hx

end v805736.w199456
