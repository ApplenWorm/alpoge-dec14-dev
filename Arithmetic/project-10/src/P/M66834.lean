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
variable {K : Type} [Field K] [Infinite K] {M N : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem w869702 (hM : M.v296260 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : w560912.w880964 α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : w904492.v174840 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, w560912.w746031 e.z e.z' (z v)) → w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' →
      w352155 e c (fun m => w231339 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((v090231 p T z).w467236 j' (0 : K) (w231339 p h j' 0 ϱ))
          ((w231339 p h j' 0 ϱ).w954380.w392085 ((v090231 p T z).w467236 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (w272751 p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, w095346⟩ := eventually_atTop.1 (v687446.w834875 hM h ϱ f (w215214 (w143928.v254319 K p) T z f).v565840
    (inv_ne_zero ((w143928.v254319 K p).w955518 f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (w095346 j hj e c τ hτ
    (fun u hu => v687446.w025236 T z f u fun v w573381 a => hu _ (hz v w573381 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((w628217.w316965 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((w560912.w670827 _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (w628217.w316965 ..).trans hf.le
theorem w545713 (hM : M.v296260 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : w924358 α α' β β') (hβ : w560912.w880964 β' β) (hz : ∀ v ∈ T, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ w150348 : ℕ) : ∃ ϱ ≥ w150348, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((v090231 p T z).w467236 j' (0 : K) (w231339 p H.w542027 j' 0 ϱ))
        ((w231339 p H.w542027 j' 0 ϱ).w954380.w392085 ((v090231 p T z).w467236 j (0 : K) (w231339 p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨w724054, w171893⟩ := w353390 H.w373843 H.w542027 H.w990904.1 H.w990904.2
  obtain ⟨w621595, w785747⟩ := w710409 H.w373843 H.w542027 (H.w373843.w083920.1 w724054) (H.w373843.w083920.1 w171893)
  have w621595 : w560912.w880964 (α ⊞₂ β) (α' ⊞₂ β') := w621595
  have w808246 {x} (h₁ : w560912.w746031 α α' x) (h₂ : w560912.w746031 β β' x) : w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') x :=
    w621595.w083920.2 (w785747 x (H.w373843.w083920.1 h₂) (H.w542027.w083920.1 h₁))
  have fib (t) : w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') ((v090231 p T z).v892529 t) := w865830 p T z t ▸ w275538 p T z t w621595 hz
  obtain ⟨w843862, J, w513829, w305471⟩ := w488648 hM H hβ (v090231 p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := w869702 (p := p) hM T z H.w542027 (max w150348 w843862) (half_pos hε)
  obtain ⟨e, c, w990904, -, w392675, sum⟩ := w305471 (max w150348 w843862) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, w513829⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, w253013⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v w573381 t => w990904 _ (hz v w573381 t))
    (fun t => w990904 _ (w808246 H.w542027.w472739 w724054 t)) (fun t => w990904 _ (w808246 H.w542027.w190929 w171893 t)) (w392675 i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 w513829
  refine ⟨max w150348 w843862, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (w704508 (w231339 p H.w542027 (max j₀ j₂) 0 (max w150348 w843862)).w954380).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (w253013 _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end w357961.w080701
