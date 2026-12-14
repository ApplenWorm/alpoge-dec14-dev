import Mathlib
import P.M35304
import P.M00771
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem w039414 (w137321 : w740084) {w z : ℂ} (hw : w ∈ v017302) (hz : z ∈ v017302) (h : w478872 z = w478872 w) :
    ∃ g : SL(2, ℤ), z = w091073 g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : w796585 τ = w796585 τ' := by
    rw [← w018188, ← w018188]
    exact h.symm
  obtain ⟨g, hg⟩ := w137321 τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← w523531] at h2
  exact h2

theorem v537254 (w137321 : w740084) {n : ℕ} (V : w569116 n) (i : Fin n) (hi : i ∈ V.S) (A B : v129527)
    (w393929 : w278384 A B) :
    ∃ (M : ℕ+) (w236140 : ℝ), 0 ≤ w236140 ∧ ∀ w223984 : ℝ, w236140 ≤ w223984 →
      ∀ (w070244 : ℕ) (w806037 : ℂ → ℂ), DifferentiableOn ℂ w806037 (ball 0 1) →
        (∃ w488775 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖w806037 q‖ ≤ w488775) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (w806037 q).im) →
      ∃ w469781 : Finset (w558414 n),
        (∀ β ∈ w469781, β.e i = w070244 ∧ β.φ i = w806037 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ v017302) → w289926 z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          v688623 B (w221971 (u + Complex.I * w223984) ^ (M : ℕ)) ≠ 0 →
          w478872 (z i) = v688623 A (w221971 (u + Complex.I * w223984) ^ (M : ℕ)) /
            v688623 B (w221971 (u + Complex.I * w223984) ^ (M : ℕ)) →
          ∃ β ∈ w469781, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = w091073 g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ v017302 ∧ w478872 w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := w099071.J.w124687 (V.c k)
    exact ⟨τ, τ.im_pos, by rw [w018188, hτ]⟩
  choose w hwH w192477 using hw
  set F : Fin n → Polynomial v129527 := fun k => w169362 (V.w447370 i k) A B with w517647
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => w088086 w393929 (V.w619004 i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset v129527), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (w264126 (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = v688623 y s / v688623 (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := w889625 (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose w188036 w717005 hP using h2
  set w601501 : Fin n → v129527 := fun k => w444202 (w188036 k) (F k).leadingCoeff with w460151
  have w051119 : ∀ k ∈ V.S, w601501 k ≠ 0 := fun k hk =>
    w333025 _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : v129527), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : v129527),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ w279962 : ℝ, ∀ u : ℂ, w279962 ≤ u.im →
        v688623 y (w221971 u ^ ((f * m : ℕ+) : ℕ)) / v688623 (w601501 k) (w221971 u ^ ((f * m : ℕ+) : ℕ)) =
          w478872 ((e' : ℂ) * u + v688623 φ (w221971 u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := w768544 y (w601501 k) (w051119 k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL w524057 using h3
  have h4 : ∀ k (y : v129527) (m : ℕ+), ∃ (e' : ℕ) (φ : v129527) (w279962 : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, w279962 ≤ u.im →
        v688623 y (w221971 u ^ ((fL k y * m : ℕ+) : ℕ)) / v688623 (w601501 k) (w221971 u ^ ((fL k y * m : ℕ+) : ℕ)) =
          w478872 ((e' : ℂ) * u + v688623 φ (w221971 u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, w279962, h2⟩ := w524057 k y hk m
      exact ⟨e', φ, w279962, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL w856600 w856760 hL using h4
  obtain ⟨w988684, w620013⟩ : ∃ w988684 : ℕ, w988684 = (∏ k ∈ V.S, (w188036 k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (w717005 k).toFinset, ((w188036 k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have w509288 : 0 < w988684 := by
    rw [w620013]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have w590678 : ∀ k ∈ V.S, (w188036 k : ℕ) ∣ w988684 := fun k hk => by
    rw [w620013]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (w188036 k : ℕ)) hk) _
  have w330795 : ∀ k ∈ V.S, ∀ y ∈ (w717005 k).toFinset, (w188036 k : ℕ) * (fL k y : ℕ) ∣ w988684 :=
    fun k hk y hy => by
      rw [w620013]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (w188036 k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (w717005 k).toFinset, (w188036 k : ℕ) * (fL k y : ℕ)) hk)) _
  set w614456 : Fin n → ℕ := fun k => w988684 / (w188036 k : ℕ) with w464627
  have hdk : ∀ k ∈ V.S, w614456 k * (w188036 k : ℕ) = w988684 := fun k hk => Nat.div_mul_cancel (w590678 k hk)
  have w020248 : ∀ k ∈ V.S, w614456 k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → v129527 → ℕ+ := fun k y => Nat.toPNat' (w988684 / ((w188036 k : ℕ) * (fL k y : ℕ)))
    with w786545
  have w098827 : ∀ k ∈ V.S, ∀ y ∈ (w717005 k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = w614456 k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := w330795 k hk y hy
    have he : 0 < (w188036 k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : w988684 / ((w188036 k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : w614456 k = (fL k y : ℕ) * c := by
      simp only [w464627]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [w786545, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have w960514 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (w264126 (F k) ((q ^ w614456 k) ^ (w188036 k : ℕ))).IsRoot x →
        ∃ y ∈ w717005 k, x = v688623 y (q ^ w614456 k) / v688623 (F k).leadingCoeff ((q ^ w614456 k) ^ (w188036 k : ℕ))) ∧
      (∀ x y : ℂ, v688623 B (q ^ w988684) ≠ 0 → x = v688623 A (q ^ w988684) / v688623 B (q ^ w988684) →
        evalEval x y (V.w447370 i k) = 0 → (w264126 (F k) (q ^ w988684)).IsRoot y) ∧
      v688623 (w601501 k) (q ^ w614456 k) = v688623 (F k).leadingCoeff ((q ^ w614456 k) ^ (w188036 k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((w686204.w989685 (w614456 k) (w020248 k hk)).eventually (hP k hk)).and
      (((w686204.w075565 w988684 w509288.ne').eventually (w398305 (V.w447370 i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((w686204.w075565 (w614456 k) (w020248 k hk)).eventually
      (w686204.w991199 (w188036 k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp w960514)
  obtain ⟨w441833, w104686, w834269⟩ := w803120 hε
  have h5 : ∀ k (y : v129527), ∃ w910918 : ℝ, k ∈ V.S → ∀ w223984 : ℝ, w910918 ≤ w223984 →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * w223984) +
        v688623 (w856600 k y (mult k y)) ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)) (ball 0 1) ∧
      (∃ w488775 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * w223984) +
        v688623 (w856600 k y (mult k y)) ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)‖ ≤ w488775) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * w223984) +
        v688623 (w856600 k y (mult k y)) ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨w910918, w556062⟩ := w873230 (w856600 k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨w910918, fun _ => w556062⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w459300 w776505 using h5
  set w056195 : Finset v129527 := V.S.biUnion (fun k => (w717005 k).toFinset) with w416002
  obtain ⟨w461455, w099323⟩ := w096738 (V.S ×ˢ w056195)
    (fun p => max (w459300 p.1 p.2) (w856760 p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨w988684, w509288⟩, max (max w441833 0) w461455, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro w223984 hy1 w070244 w806037 w622156 w961349 w939965
  have w065877 : w441833 ≤ w223984 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have w489840 : 0 ≤ w223984 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have w286148 : ∀ k ∈ V.S, ∀ y ∈ (w717005 k).toFinset, w459300 k y ≤ w223984 ∧ w856760 k y (mult k y) ≤ w223984 := by
    intro k hk y hy
    have h := w099323 (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set w288486 : ℝ := Real.exp (-2 * Real.pi * w223984) with w175240
  set T : Fin n → Finset v129527 := fun k => if k ∈ V.S ∧ k ≠ i then (w717005 k).toFinset else {0}
    with w954161
  set w105730 : (Fin n → v129527) → Fin n → ℕ := fun σ k =>
    if k = i then w070244 else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with w147923
  set w093346 : (Fin n → v129527) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then w806037 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * w223984) + v688623 (w856600 k (σ k) (mult k (σ k))) ((w288486 : ℂ) * q)) else fun _ => w k
    with w764639
  have w621794 : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (w093346 σ k) (ball 0 1) ∧
      (∃ w488775 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖w093346 σ k q‖ ≤ w488775) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (w093346 σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [w764639, if_pos hki]
      exact ⟨w622156, w961349, w939965⟩
    · by_cases hk : k ∈ V.S
      · have w547779 : σ k ∈ (w717005 k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [w954161, if_pos (And.intro hk hki)] using this
        simp only [w764639, if_neg hki, if_pos hk]
        exact w776505 k (σ k) hk w223984 (w286148 k hk (σ k) w547779).1
      · simp only [w764639, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → v129527) → σ ∈ Fintype.piFinset T → w558414 n := fun σ hσ =>
    w415415 (w105730 σ) (w093346 σ) (fun k => (w621794 σ hσ k).1)
      (w679839 _ (fun k => (w621794 σ hσ k).2.1) (fun k => (w621794 σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, w415415, w147923], by simp [mk, w415415, w764639], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, w415415, w147923, hki, hk], w k, fun q => by
      simp [mk, w415415, w764639, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := w221971 (u + Complex.I * w223984) with w746075
    have w190203 : q0 ≠ 0 := w977888 _
    have w629658 : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact w834269 _ (by simp; linarith)
    have hE := hball w629658 (Set.mem_compl_singleton_iff.mpr w190203)
    change v688623 B (q0 ^ w988684) ≠ 0 at hB
    change w478872 (z i) = v688623 A (q0 ^ w988684) / v688623 B (q0 ^ w988684) at hA
    have hex : ∀ k, ∃ y : v129527, k ∈ V.S → k ≠ i → y ∈ w717005 k ∧
        w478872 (z k) = v688623 y (q0 ^ w614456 k) / v688623 (F k).leadingCoeff ((q0 ^ w614456 k) ^ (w188036 k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have w432456 := (hE k hk).2.1 (w478872 (z i)) (w478872 (z k)) hB hA (V.w016705 i hi k hk (w289926 z) hV)
        rw [← hdk k hk, pow_mul] at w432456
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (w478872 (z k)) w432456
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose w118748 w732630 using hex
    set σ : Fin n → v129527 := fun k => if k ∈ V.S ∧ k ≠ i then w118748 k else 0 with w978826
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [w978826, w954161, if_pos h]
        exact Multiset.mem_toFinset.mpr (w732630 k h.1 h.2).1
      · simp [w978826, w954161, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have w893207 : (mk σ hσ).β u k ∈ v017302 := w857373 _ hu k
    apply w039414 w137321 w893207 (hz k)
    by_cases hk : k ∈ V.S
    · have w547779 : σ k = w118748 k := by simp [w978826, hk, hki]
      obtain ⟨hy, hx⟩ := w732630 k hk hki
      have w726112 : w118748 k ∈ (w717005 k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (w118748 k) (mult k (w118748 k)) hk).2 (u + Complex.I * w223984) (by
        have := (w286148 k hk (w118748 k)   w726112).2
        simp
        linarith)
      rw [w098827 k hk (w118748 k) w726112, ← w746075, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, w415415, w558414.β,    w147923, w764639, if_neg hki, if_pos hk, w547779]
      rw [← w556472, ← w746075]
      ring
    · rw [show w478872 (z k) = V.c k from V.const k hk (w289926 z) hV, ← w192477 k]
      congr 1
      simp [mk, w415415, w558414.β, w147923, w764639, hki, hk]

end

end w099071.P.w171634
