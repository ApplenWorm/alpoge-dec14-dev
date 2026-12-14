import Mathlib
import P.M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w897250

open Metric

noncomputable section

theorem w281211 {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : w214664 μ κ ρ f ζ) : w214664 μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖w046811 l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem w066100 {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : w214664 μ κ ρ f ζ) :
    w214664 μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have w000881 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have w943180 : ∀ l : ℕ, w046811 l f ζ = w046811 l f' ζ := fun l => by
    unfold w099071.w046811
    rw [w000881.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← w943180 l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← w943180 l]
  exact hb t ht

theorem w172624 {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : w046811 l f ζ = 0 := by
  have w000881 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold w099071.w046811
  rw [w000881.iteratedDeriv_eq l]
  simp

theorem w987347 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : v384309 μ κ ≤ 1 := by
  unfold v384309
  have w376869 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end w099071.A.w897250

namespace w099071.A

open Metric w099071.A.w897250

theorem w559211 (h1 : w542447) (w911673 : w456837) (hmono : w099071.w499398) (w916552 : w099071.w659911) : w907187 := by
  intro N g m p hg
  obtain ⟨μ, κ, w039027⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set w525533 := max κ 1 with w169478
  have w153385 : 1 ≤ w525533 := le_max_right _ _
  obtain ⟨w930921, w312752⟩ := w911673 μ w525533 m p
  have hθ : 0 < v384309 μ w525533 := w341088 μ w525533 w153385
  have w663229 : v384309 μ w525533 ≤ 1 := w987347 μ w525533 w153385
  have hε : 0 < v384309 μ w525533 * (1 / 8) / 2 := by positivity
  obtain ⟨t, w082701, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * w930921, ?_⟩
  intro ι _ J _ c w r η hι w513829 hc w713276 hr0 hr1 w458178 w387727
  let e := htf.toFinset.equivFin
  let w219048 : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have w829029 : ∀ j, w219048 j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    w082701 (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, w310941 c r η (ball (w219048 j) (v384309 μ w525533 * (1 / 8) / 2))
      (w930921 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have w333658 := w829029 j
    rw [mem_closedBall] at w333658
    have w604305 : ball (w219048 j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply w312752 ι J c (w219048 j) (1 / 8) r η hι w513829 (by norm_num) ?_ ?_ hr0 hr1 w458178 w387727
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have w375782 : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (w219048 j) 0
          nlinarith
        have htd := w281211 (by norm_num) (le_max_left κ 1) (w039027 (w a α) hz ζ w375782)
        refine w066100 isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at w375782
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (w604305 hz')]
        exact hz z (w604305 hz')
    · intro a
      obtain ⟨α, q, hq, w076740⟩ := w713276 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have w375782 : w219048 j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, w789970, -⟩ := w039027 (w a α) hz (w219048 j) w375782
      by_contra w264725
      push Not at w264725
      apply w789970
      refine w172624 (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (w604305 hz')]
      exact w264725 z hz'
  have hU := w916552 ι J c r η htf.toFinset.card (fun j => ball (w219048 j) (v384309 μ w525533 * (1 / 8) / 2))
    (fun _ => w930921 * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end w099071.A
