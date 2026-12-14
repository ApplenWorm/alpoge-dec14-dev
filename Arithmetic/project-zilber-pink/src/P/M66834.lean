module

public import P.M47331
import P.M38068

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] [Infinite K] {M N : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem w869702 (hM : M.v296260 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : w560912.w880964 α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : w904492.v174840 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, w560912.w746031 e.z e.z' (z v)) → w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' →
      w352155 e c (fun m => w231339 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((v090231 p T z).w467236 j' (0 : K) (w231339 p h j' 0 ϱ))
          ((w231339 p h j' 0 ϱ).w954380.w392085 ((v090231 p T z).w467236 j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((w272751 p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, w095346⟩ := eventually_atTop.1 (v687446.w834875 hM h ϱ f
    (w215214 (w143928.v254319 K p) T z f).v565840 (inv_ne_zero ((w143928.v254319 K p).w955518 f).ne') h3)
  set ξ := ((w143928.v254319 K p).Q f)⁻¹ • (w215214 (w143928.v254319 K p) T z f).v565840.w034975 (w143928.v254319 K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (w095346 j hj e c τ hτ
    (fun u hu => v687446.w025236 T z f u fun v w573381 a => hu _ (hz v w573381 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (w704508 (w231339 p h j' 0 ϱ).w954380).dist_le_mul (ξ.w467236 j (0 : K) c)
    ((v090231 p T z).w467236 j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.w467236 j' (0 : K) (w231339 p h j' 0 ϱ))
    ((w231339 p h j' 0 ϱ).w954380.w392085 (ξ.w467236 j (0 : K) c)) _).trans ?_
  linarith [w628217.w316965 (v090231 p T z) ξ j' (0 : K) (w231339 p h j' 0 ϱ), hj₁ j' hj',
    w628217.w316965 ξ (v090231 p T z) j (0 : K) c, dist_comm ξ (v090231 p T z), hf.le]

theorem w545713 (hM : M.v296260 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : w924358 α α' β β') (hβ : w560912.w880964 β' β)
    (hz : ∀ v ∈ T, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ w150348 : ℕ) : ∃ ϱ ≥ w150348, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((v090231 p T z).w467236 j' (0 : K) (w231339 p H.w542027 j' 0 ϱ))
        ((w231339 p H.w542027 j' 0 ϱ).w954380.w392085 ((v090231 p T z).w467236 j (0 : K) (w231339 p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (w560912.w880964.w584887 H.w542027 β).1 H.w990904.1
  have e₂ := (w560912.w880964.w584887 H.w542027 β').1 H.w990904.2
  obtain ⟨hV, par⟩ := w710409 H.w542027 H.w373843 e₁ e₂
  rw [w661912 β, w661912 β'] at hV par
  have l₁ := w560912.w880964.w572674 H.w373843 α
  have l₂ := w560912.w880964.w572674 H.w373843 α'
  rw [w044525 β, w044525 β α'] at e₁
  rw [w044525 β', w044525 β' α'] at e₂
  have hα := (w560912.w880964.w584887 hV α).2 (par α (w216329 H.w542027) (by unfold w478944; linarith))
  have hα' := (w560912.w880964.w584887 hV α').2
    (par α' (w216329 (w560912.w880964.symm H.w542027)).symm (by unfold w478944; linarith))
  obtain ⟨w843862, J, w513829, w305471⟩ := w488648 (p := p) hM H hβ (v090231 p T z)
    (fun t => w865830 p T z t ▸ w275538 p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := w869702 hM T z H.w542027 (max w150348 w843862) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := w305471 _ (le_max_right w150348 w843862) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, w513829⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v w573381 a => he _ (hz v w573381 a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast w513829)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((w704508 _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end w357961.w080701
