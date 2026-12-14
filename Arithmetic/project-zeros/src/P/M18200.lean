module

public import P.M32793
public import P.M29092

@[expose] public section

noncomputable section

open MeasureTheory

namespace w920300.w716291

open w276905

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w893088 (E : w541013 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : w541013.w263970 L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.w368455 (E.w646443 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (w498352 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (w926297 : ∀ σ j, j < E.w646443 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v) →
      ∀ μ ∈ E.w317654 j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.w196953 ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.w646443).filter (fun j => j + k * E.m₁ < E.w646443),
          E.w348346 * E.w368455 j * (c (E.w196953 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.w368455 (E.w646443 - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.w196953 ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.w751549
  have hη : 0 < E.g.η := E.g.w890138
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have w460004 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.w982104
  have w248363 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.w348346 := by unfold w541013.w348346; nlinarith
  have w365939 : E.w348346 ≤ E.N₁ * E.g.η := by unfold w541013.w348346; nlinarith
  have w034147 : E.w348346 ≤ 1 := by have := E.w530073; linarith
  have hlen0 : 0 < E.w348346 := lt_of_lt_of_le hη hlen
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w800715 := w979537 E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with w388461
  have w044520 : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) w143865
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos w248363 hμ).ne', Real.log_mul w248363.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have w412609 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.w368455 (E.w646443 - E.m₁) := by
    intro μ hμ w713276
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => w713276 (by simp only [w388461, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => w713276 (by simp only [w388461, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have w673304 : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.w368455 (E.w646443 - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (w800715 _).le w248363.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have w507720 : 0 ≤ ∑ j ∈ (Finset.range E.w646443).filter (fun j => j + k * E.m₁ < E.w646443),
      E.w348346 * E.w368455 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (w800715 j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have w815056 : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have w616427 := E.w940696
  by_cases hM : (k + 1) * E.m₁ ≤ E.w646443
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra w713276
      obtain ⟨h1, h2⟩ := w412609 μ hμ w713276
      have hlt : E.w646443 - E.m₁ < 0 + k * E.m₁ := by
        rw [w815056] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := w053265 E hlt
      rw [w428031, w147623] at h3
      have := mul_lt_mul_of_pos_left h1 w248363
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.w646443 - (k + 1) * E.m₁ with w357003
  have hMk : M + k * E.m₁ = E.w646443 - E.m₁ := by
    have h := hM
    rw [w815056] at h
    rw [w357003, w815056]
    generalize k * E.m₁ = t at h ⊢
    omega
  have w315479 : M ≤ E.w646443 := Nat.sub_le _ _
  set X := E.w368455 M with hX
  have w966046 : 0 < X := w800715 M
  have w940141 : (E.P : ℝ) ^ k * X = E.w368455 (E.w646443 - E.m₁) := by rw [← hMk, w428031]
  have w522222 : E.w368455 (E.w646443 - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← w940141]; field_simp
  rw [w522222]
  set w724656 : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.w368455 i * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 i) < v with w935391
  set G := (Finset.range M).filter (fun j => w724656 F j ∧ w724656 τ (j + k * E.m₁)) with hG
  set w488775 := (Finset.range M).filter (fun j => ¬(w724656 F j ∧ w724656 τ (j + k * E.m₁))) with w259668
  have w706711 : ∀ j, j < M → j < E.w646443 ∧ j + k * E.m₁ < E.w646443 := by
    intro j hj
    have := Nat.sub_le E.w646443 E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have w939195 : 1 < Real.exp E.w348346 := by linarith [Real.add_one_le_exp E.w348346]
  have w790455 : (w488775.card : ℝ) ≤ 2 * J := by
    have hc : w488775.card ≤ J + J :=
      (w308131 E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (w488775.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have w344235 : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨w493926, w295084, w741465⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := w706711 j (Finset.mem_range.1 w493926)
    have hmem : ∀ i, E.w368455 i * Real.exp E.w348346 ∈ E.w317654 i := fun i => by
      rw [w490526]
      exact ⟨by have := mul_lt_mul_of_pos_left w939195 (w800715 i); linarith, le_rfl⟩
    exact ⟨by rw [← w926297 F j hj1 w295084 _ (hmem j)]; exact hgn _ _,
      by rw [← w926297 τ _ hj2 w741465 _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have w255054 : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.w368455 j ≤ E.w368455 j * Real.exp E.w348346 := fun j => by
    have := mul_le_mul_of_nonneg_left w939195.le (w800715 j).le
    linarith
  have w112245 : ∀ j, E.w368455 j * Real.exp E.w348346 ≤ E.w368455 (j + 1) := fun j => by
    rw [w942752]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (w800715 j) (Real.exp_pos E.w348346)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set w649985 : ℝ → ℝ := fun μ => ∑ j ∈ w488775, (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set w831177 : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.w368455 j * Real.exp E.w348346) (E.w368455 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with w578794
  have w639091 : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have w264161 : ∀ μ, 0 ≤ w649985 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have w938736 : ∀ μ, 0 ≤ w831177 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have w024988 : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have w998188 : Integrable w649985 := integrable_finset_sum _ fun j _ => hind _ _ _
  have w838610 : Integrable w831177 := integrable_finset_sum _ fun j _ => hind _ _ _
  have w167635 : ∀ μ, 0 < μ → f μ ≤ S1 μ + w649985 μ + w831177 μ := by
    intro μ hμ
    by_cases w713276 : f μ = 0
    · rw [w713276]; linarith [w639091 μ, w264161 μ, w938736 μ]
    obtain ⟨w484200, w508558⟩ := w412609 μ hμ w713276
    have w861717 : μ ≤ X := by
      rw [← w940141] at w508558
      exact le_of_mul_le_mul_left w508558 w248363
    have w646646 : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, w147623]
      linarith
    have hex : ∃ i, μ ≤ E.w368455 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero w646646)]; exact w861717⟩
    have hj1 : μ ≤ E.w368455 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.w368455 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, w147623]; exact w484200
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have w493926 : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.w368455 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero w646646)]; exact w861717)
      omega
    set j := Nat.find hex with w882727
    have w281387 : j ∈ Finset.range M := Finset.mem_range.2 w493926
    by_cases w660186 : μ ≤ E.w368455 j * Real.exp E.w348346
    · have hI : μ ∈ Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346) := ⟨hj0, w660186⟩
      by_cases hgd : w724656 F j ∧ w724656 τ (j + k * E.m₁)
      · have w439445 : j ∈ G := Finset.mem_filter.2 ⟨w281387, hgd⟩
        obtain ⟨w334003, w427235⟩ := w706711 j w493926
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          w926297 F j w334003 hgd.1 μ (by rw [w490526]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.w317654 (j + k * E.m₁) := by
          rw [w490526, w428031]
          exact ⟨mul_lt_mul_of_pos_left hj0 w248363, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w660186 w248363.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact w926297 τ _ w427235 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [w388461, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.w368455 i)
                  (E.w368455 i * Real.exp E.w348346)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) w439445
        linarith [w264161 μ, w938736 μ]
      · have w496850 : j ∈ w488775 := Finset.mem_filter.2 ⟨w281387, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ w649985 μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.w368455 i)
                  (E.w368455 i * Real.exp E.w348346)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) w496850
        linarith [w044520 μ, w639091 μ, w938736 μ]
    · have w268925 : μ ∈ Set.Ioc (E.w368455 j * Real.exp E.w348346) (E.w368455 (j + 1)) := ⟨lt_of_not_ge w660186, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ w831177 μ := by
        rw [w578794]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.w368455 j * Real.exp E.w348346) (E.w368455 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem w268925]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.w368455 i * Real.exp E.w348346)
                (E.w368455 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) w281387
      linarith [w044520 μ, w639091 μ, w264161 μ]

  have w029106 : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have w691372 : Integrable (fun μ => S1 μ + w649985 μ + w831177 μ) := (w024988.add w998188).add w838610
  have w586911 : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + w649985 μ + w831177 μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => w029106 μ) w691372.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => w167635 μ hμ)
  have w651658 : ∫ μ in Set.Ioi 0, (S1 μ + w649985 μ + w831177 μ) ≤ ∫ μ, (S1 μ + w649985 μ + w831177 μ) :=
    setIntegral_le_integral w691372
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + w649985 μ + w831177 μ
        linarith [w639091 μ, w264161 μ, w938736 μ])
  have hsplit : ∫ μ, (S1 μ + w649985 μ + w831177 μ) = (∫ μ, S1 μ) + (∫ μ, w649985 μ) + ∫ μ, w831177 μ := by
    have e1 := integral_add (w024988.add w998188) w838610
    have e2 := integral_add w024988 w998188
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => w255054 _ _ _ (hpe j)
  have hI2 : ∫ μ, w649985 μ = ∑ j ∈ w488775, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => w255054 _ _ _ (hpe j)
  have w568827 : ∫ μ, w831177 μ = ∑ j ∈ Finset.range M,
      (E.w368455 (j + 1) - E.w368455 j * Real.exp E.w348346) * (n : ℝ) ^ 2 := by
    simp only [w578794]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => w255054 _ _ _ (w112245 j)
  set w943200 := ∑ j ∈ Finset.range M, E.w368455 j with w898539
  have w561511 : 0 ≤ w943200 := Finset.sum_nonneg fun j _ => (w800715 j).le
  have w702938 : (Real.exp E.w348346 * Real.exp E.g.η - 1) * w943200 = X - E.g.β := w366796 E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.w348346 * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.w348346 + E.g.η = E.N₁ * E.g.η := by unfold w541013.w348346; ring
    have := Real.add_one_le_exp (E.w348346 + E.g.η)
    linarith
  have w790653 : (E.N₁ : ℝ) * E.g.η * w943200 ≤ X := by
    have := mul_le_mul_of_nonneg_right hr w561511
    linarith
  have w982261 : E.g.η * w943200 ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le w561511
    have e : E.g.η * w943200 * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * w943200 - E.g.η * w943200 := by ring
    rw [e]
    linarith
  have w054331 : Real.exp E.w348346 - 1 ≤ E.w348346 + E.w348346 ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.w348346) (by rw [abs_of_pos hlen0]; exact w034147)
    linarith [le_abs_self (Real.exp E.w348346 - 1 - E.w348346)]

  have w857782 : ∑ j ∈ G, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.w646443).filter (fun j => j + k * E.m₁ < E.w646443),
        E.w348346 * E.w368455 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.w348346 := by
    have hper : ∀ j ∈ G, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.w348346 * E.w368455 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.w348346 ^ 2 * (n : ℝ) ^ 2 * E.w368455 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := w344235 j hj
      have ha' := (w800715 j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) w143865
      have w667389 : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have w087246 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w054331 ha') w667389
      have w105579 := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.w348346) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.w646443).filter (fun j => j + k * E.m₁ < E.w646443) := by
      intro j hj
      obtain ⟨w493926, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := w706711 j (Finset.mem_range.1 w493926)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (w800715 j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have w344415 : ∑ j ∈ G, E.w368455 j ≤ w943200 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (w800715 j).le)
    have w874173 : E.w348346 ^ 2 * w943200 ≤ E.w348346 * X := by
      have a0 := mul_le_mul_of_nonneg_right w365939 w561511
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left w790653 hlen0.le
      linarith
    have w747348 := mul_le_mul_of_nonneg_left w344415 (mul_nonneg (sq_nonneg E.w348346) (sq_nonneg (n : ℝ)))
    have w583709 := mul_le_mul_of_nonneg_left w874173 (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.w348346 * E.w368455 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.w348346 ^ 2 * (n : ℝ) ^ 2 * E.w368455 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.w348346 * E.w368455 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.w348346 ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.w368455 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have w944431 : ∑ j ∈ w488775, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.w348346 * X * (n : ℝ) ^ 2) := by
    have w190203 : 0 ≤ 2 * E.w348346 * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) w966046.le) (sq_nonneg _)
    have hper : ∀ j ∈ w488775, (E.w368455 j * Real.exp E.w348346 - E.w368455 j) * (n : ℝ) ^ 2 ≤
        2 * E.w348346 * X * (n : ℝ) ^ 2 := by
      intro j hj
      have w493926 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have w606438 : E.w368455 j ≤ X := w813408 E w493926.le
      have w087246 := mul_le_mul_of_nonneg_left w054331 (w800715 j).le
      have hsq : E.w348346 ^ 2 ≤ E.w348346 := by
        have := mul_le_mul_of_nonneg_left w034147 hlen0.le
        linarith
      have w105579 : E.w368455 j * (E.w348346 + E.w348346 ^ 2) ≤ X * (2 * E.w348346) :=
        mul_le_mul w606438 (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) w966046.le
      have w358612 : E.w368455 j * Real.exp E.w348346 - E.w368455 j ≤ 2 * E.w348346 * X := by linarith
      exact mul_le_mul_of_nonneg_right w358612 (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ w488775, 2 * E.w348346 * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = w488775.card * (2 * E.w348346 * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right w790455 w190203
  have w828013 : ∑ j ∈ Finset.range M, (E.w368455 (j + 1) - E.w368455 j * Real.exp E.w348346) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.w348346 * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.w368455 (j + 1) - E.w368455 j * Real.exp E.w348346) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.w348346 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.w368455 j := by
      intro j _
      have h4 : 0 < E.w368455 j * Real.exp E.w348346 := mul_pos (w800715 j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (w770115 E.g.η) h4.le
      have q' : E.w368455 (j + 1) - E.w368455 j * Real.exp E.w348346 ≤
          E.g.η * (Real.exp E.w348346 * Real.exp E.g.η) * E.w368455 j := by
        rw [w942752]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.w348346 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.w368455 j =
        E.g.η * (Real.exp E.w348346 * Real.exp E.g.η) * (n : ℝ) ^ 2 * w943200 := by
      rw [w898539, Finset.mul_sum]
    have hrS : (Real.exp E.w348346 * Real.exp E.g.η) * w943200 ≤ w943200 + X := by linarith
    have w730797 : E.g.η * X ≤ E.w348346 * X := mul_le_mul_of_nonneg_right hlen w966046.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add w982261 w730797) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have w094685 : 0 ≤ (n : ℝ) ^ 2 * X * E.w348346 := mul_nonneg (mul_nonneg (sq_nonneg _) w966046.le) hlen0.le
  have w423175 : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg w966046.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + w649985 μ + w831177 μ) := w586911.trans w651658
    _ = _ := by rw [hsplit, hI1, hI2, w568827]
    _ ≤ _ := by rw [hq3] at w828013 w423175; linarith

end w920300.w716291
