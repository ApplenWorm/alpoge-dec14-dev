import Mathlib
import P.M00605

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.Z

open MvPowerSeries w733392.w556726 w733392.w556726.w047935

theorem w345960 : w284653 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli w299032 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have w220255 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have w383896 : ∀ γ ∈ Γ, ∀ b ∈ L, w389865 Λ u (p1 + γ) b ∈ w459961 (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (w389865 Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have w539097 : ∀ γ ∈ Γ, ∀ i ∈ J,
      w389865 Λ u (p1 + γ) (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 :=
    fun γ hγ i hi => w330278 Λ u _ i (w045451 _ _ (h2 γ hγ i hi))
  have hbase := w755126 Λ hinj J u hu hli Γ p1 w299032 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have w864562 : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      v392561 Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have w900940 : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : w704041), b ∈ L →
          v392561 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * w389865 Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := w510422 J _ _ q b hq (w593451 J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := w249438 (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (w383896 γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have w159245 : ∀ w331914 ∈ Γ, ∀ y ∈ Ideal.span (w254189 Λ u (p1 + w331914) '' L),
          v392561 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single w331914 y) := by
        intro w331914 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, w389865 Λ u (p1 + w331914) b = ↑(g i) := fun i => (g i).2
        choose w128421 w425058 w917417 using hg
        have hsplit : Pi.single w331914 y =
            ∑ i, fun γ => (Pi.single w331914 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              w389865 Λ u (p1 + γ) (w128421 i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = w331914
          · subst hγ
            simp [w917417, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact w771508 Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => w900940 _ (w128421 i) (w425058 i)
      intro t
      obtain ⟨q0, w190203, w957358⟩ := hbase t
      have w554030 : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (w254189 Λ u (p1 + γ) '' L) ∧
          z ∈ w542968 m ^ ((s + 1) * T') ∧ t γ - w389865 Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (w957358 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z w079372 using w554030
      have g1 : v392561 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => w389865 Λ u (p1 + γ) q0) :=
        ⟨q0, w544498 J (by omega) w190203, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : v392561 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ w331914 ∈ Γ, Pi.single w331914 (Y w331914)) :=
        w771508 Λ u p1 Γ J _ (wt σ T') _ Γ _ fun w331914 w528902 => w159245 w331914 w528902 (Y w331914) (w079372 w331914 w528902).1
      have w731638 : v392561 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact w943131 (wt σ T') hw1 _ (w079372 γ hγ).2.1⟩
      refine w015950 Λ u p1 Γ J _ (wt σ T') _ t _ (w052427 Λ u p1 Γ J _ (wt σ T') _ _ _
        (w052427 Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) w731638) fun γ hγ => ?_
      have hsum : (∑ w331914 ∈ Γ, Pi.single w331914 (Y w331914)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (w079372 γ hγ).2.2
      linear_combination this
  have w471838 : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have w725415 : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (w296451 σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine v708517 Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => w389865 Λ u (p1 + ↑x))
        ?_ ?_ (w301825 (w296451 σ T' k)) (w734827 _) (wt σ T') ?_ ?_
      · intro x c q
        exact w232743 Λ u _ c q
      · intro x i hi
        exact w539097 x.1 x.2 i hi
      · exact w856793 σ T' k w220255 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := w864562 (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, w320888 σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at w725415
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := w725415
  exact w773169 _ (144 * D) (K0 + 1) m (by omega) w471838
