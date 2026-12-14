import P.M62012

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w560388 w357961.w560388.w779380
open w322504 v747052

section w699377
variable {B : Type} [Fintype B]

theorem w224821 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (w799124 τ c' N') ≤ volume.real (w799124 τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let w278090 : Set (B → ℝ) := (fun x => x + e) ⁻¹' w799124 τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have w965006 : volume w278090 = volume (w799124 τ c N) := measure_preimage_add_right _ _ _
  have w223238 : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : w799124 τ c' N' ⊆ w278090 ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (w810282 τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (w278090 ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (w965006 ▸ w548577 τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (w799124 τ c' N') ≤ volume.real (w278090 ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real w278090 + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [w223238, measureReal_def, w965006, measureReal_def]

theorem w925318 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (w790592 B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have w573381 := w410910 (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end w699377

theorem w136560 (b : ℕ) : 0 ≤ w246706 b := by unfold w246706; positivity

theorem w860076 : w367117 := by
  intro B _ N s hN hs hsN
  unfold w246706
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : w790592 B (N + s) ⊆ w790592 B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (w548577 _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := w224821 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (w925318 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := w224821 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (w925318 hN hs hsN))

theorem w309361 : w350152 := by
  intro w994276 ι _ _ dep S
  have hC := w136560 (o097893 dep)
  have w055743 : (0 : ℝ) ≤ (Fintype.card (w846893.v973332 dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨w031988 (w403251.v523752 S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.w161285
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.w339360 ▸ S.w360961
  have w369194 : (Fintype.card (w846893.v973332 dep) : ℝ) / S.P.N ≤
      (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have w025991 : (Fintype.card (w846893.v973332 dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (w369194.trans (w403251.w263995 S))
    linarith
  refine (w249408 (w403251.v523752 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [w403251.w972953 (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((w994276 (w846893.v973332 dep) _ _ hN w055743 w025991).1.trans ?_) S.w926815.le
  unfold w929975
  rw [mul_assoc]
  gcongr

theorem w718229 : w434206 := by
  intro w994276 ι _ _ dep S
  have hC := w136560 (o097893 dep)
  have w055743 : (0 : ℝ) ≤ (Fintype.card (w846893.v973332 dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (w846893.v973332 dep) : ℕ) : ℝ) with w860044
  set s := 4 * b * S.P.Δ with hs
  have hN := S.w161285
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.w339360]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [w403251.w263995 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)) ≤
      volume.real (w790592 (w846893.v973332 dep) S.P.N) :=
    w345422 le_rfl (by linarith)
  refine ⟨volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)),
    w031988 (w403251.v523752 S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (w994276 (w846893.v973332 dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : w246706 (o097893 dep) * (s / (S.P.N - s)) * volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)) ≤
      w246706 (o097893 dep) * (8 * b * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N) := by gcongr
  have e : w602260 (o097893 dep) = w246706 (o097893 dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem w786023 : w438967 := by
  intro w994276 ι _ _ dep S τ c hτ
  have hC := w136560 (o097893 dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.w360961]
  have hε := S.ok.ε_pos
  have w721853 := (w994276 (w846893.v973332 dep) S.P.N (4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) S.w161285
    (by positivity) (by linarith [w602720.w179288 S, S.w161285])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (w846893.v973332 dep) * S.P.ε := by
    rw [S.ok.w339360, div_eq_iff S.w161285.ne']
    ring
  rw [ratio] at w721853
  have w836529 := mul_le_mul_of_nonneg_left w721853 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (w602720.w492189 S)
    (show 0 ≤ w246706 (o097893 dep) * (4 * Fintype.card (w846893.v973332 dep) * S.P.ε) by positivity)
  have e : w022712 (o097893 dep) = 8 * (Fintype.card (w846893.v973332 dep) : ℝ) * w246706 (o097893 dep) := rfl
  rw [e]
  unfold w602720.w830936
  linarith

theorem w178845 : w386237 := by
  intro w721853 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ w022712 (o097893 dep) := by
    unfold w022712; have := w136560 (o097893 dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.w309776
  have count := mul_le_mul_of_nonneg_right (w249408 (w := fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => w403251.v523752 S _) hτ.1 c S.P.N) (w694147.w919790 (S.v382616 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (w602720.w343460 h)).2 (measureReal_nonneg (μ := volume)
    (s := w799124 τ (c + Fintype.card (w846893.v973332 dep)) (S.P.N + Fintype.card (w846893.v973332 dep))))
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have w305471 := (w602720.w433690 S τ hc (N₁ := S.P.N + Fintype.card (w846893.v973332 dep)) (by linarith)).trans
    (w721853 dep S τ c' hτ)
  have small : w022712 (o097893 dep) * S.P.ε * S.X.w702372 S.P ≤ w022712 (o097893 dep) * 1 * S.X.w702372 S.P := by
    gcongr; exact w602720.w315521 S
  have bound : w602720.w830936 S τ (c + Fintype.card (w846893.v973332 dep))
      (S.P.N + Fintype.card (w846893.v973332 dep)) ≤ (2 + w022712 (o097893 dep)) * S.X.w702372 S.P := by
    linarith [w602720.w015842 S τ c']
  have w836529 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold w752234
  unfold w602720.w830936 w602720.w361913 w342987.w818240 at *
  rw [w230914] at count
  linarith

end w439130.E.w497490
