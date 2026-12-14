import Mathlib
import P.M84857
import P.M16718
import P.M39521

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w017986

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem w243783 (w646542 : ℕ) : Fintype.card (w998398 w646542) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem w614747 (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (w955148 J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem w898785 (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (w018422 : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have w376869 : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have w831488 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem v738330 (P : w558414 n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ w189078 : ℝ, 0 ≤ w189078 ∧ ∀ (w646542 : ℕ) (Q : w998398 w646542 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : w998398 w646542, ∃ α ∈ w118272 J'.1 d, Q J' α ≠ 0) →
      ∀ (w421579 : Finset ℂ) (T r η : ℝ), (w421579 : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ w421579, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ w189078 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ w421579, ∃ j, u ∈ W j) ∧
        ∀ j, v943885 (w430135 P d Q) r η (W j ∩ w421579) ∨ ((w421579.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, w819175⟩ := w099071.A.w455249 (v896959 S₀ E) (w983202 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (w000961 P S₀ E)
  obtain ⟨C1, w821773⟩ := w099071.A.w629366 (v896959 S₀ E) (n * E) (w983202 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (w000961 P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro w646542 Q w795580 w713276 w421579 T r η w935674 hT hr hr' hη w018422 w869464
  have hp := w243783 w646542
  have hm : ∀ J' : w998398 w646542, Fintype.card (w955148 J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => w614747 J'.1 d
  obtain ⟨w262360, hL⟩ := w898785 T η hT hη w018422
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have w646646 : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have w839736 : 0 ≤ max C0 0 := le_max_right _ _
  have w844882 : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases w869464 with h0 | w800715
  ·
    let w130284 : (J' : w998398 w646542) → ℂ → w955148 J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, w430135 P d Q J' u = w130284 J' (w221971 u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (w221971 u)) := by
        funext s
        simp [w558414.β, h0 s.1 s.2]
      simp only [w430135, w130284, hf]
    choose w hw using fun (J' : w998398 w646542) (α : w955148 J'.1 d) => w216908 P S₀ E (Q J' α.1) (w795580 J' α.1)
    have hnz : ∀ J' : w998398 w646542, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, w130284 J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := w713276 J'
      obtain ⟨u, hu, w573381⟩ := w391925 P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, w221971 u, w578932 hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact w573381
    obtain ⟨m, W, hmN, hcov, hW⟩ := w819175 (w998398 w646542) (fun J' => w955148 J'.1 d) w130284 w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη w018422
    refine ⟨m, fun j => w221971 ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (w006766 (w935674 hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ w221971, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (w421579.filter (fun u => u ∈ w221971 ⁻¹' W j)).card ≤ 3 := by
          apply w645697
          · intro u hu
            exact w935674 (Finset.mem_filter.1 hu).1
          · intro u hu v w573381
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 w573381).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : w998398 w646542) (α : w955148 J'.1 d) => w517697 P S₀ E (Q J' α.1) (w795580 J' α.1)
    have hnz : ∀ J' : w998398 w646542, ∃ α, ∃ u ∈ v017302, w430135 P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := w713276 J'
      obtain ⟨u, hu, w573381⟩ := w391925 P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, w573381⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := w821773 (w998398 w646542) (fun J' => w955148 J'.1 d) (w430135 P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη w018422 hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨w935674 hu, w800715 u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact w099071.A.w117727 (w998398 w646542) _ (w430135 P d Q) r r η η (W j) (W j ∩ w421579) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (w421579.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((w421579.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end w099071.H.w017986
