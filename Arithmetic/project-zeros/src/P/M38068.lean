module

public import P.M12266
public import P.M71103

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem w884401 {L L' : Type*} [w694147 L] [w694147 L'] {x : w560912 L} {y : w560912 L'}
    (h : x.v008408 = y.v008408) (A : ℝ≥0) :
    dist x (x.v311397 A) = dist y (y.v311397 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w560912.w387374, w560912.w387374, h]

theorem w808426 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.tov747052.w775052) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).v945542 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((w272594 T z R).v565840.step a).b q).v945542 u ≤ ((w272594 T z R).v565840.step a).b q := by
  refine (w467005 _ u fun v b => ?_).2.1 _ q
  simp only [w272594, w381057, w560912.w722726, w560912.w664324]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (v747052.Sub.w702029 u).l_bot.le]

theorem w025236 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.tov747052.w775052) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).v945542 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((w215214 (w143928.v254319 K p) T z f).v565840.step a).b q).v945542 u ≤
      ((w215214 (w143928.v254319 K p) T z f).v565840.step a).b q := by
  classical
  refine w808426 _ _ _ u (fun v w573381 b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 w573381
  rw [w560912.w927538 (w143928.w955518 _ f).ne', w143928.w463702]
  exact hu s hs _

theorem w834875 (hM : M.v296260 = 1) {α α' : M.F} (h : w560912.w880964 α α') (ϱ f : ℕ) (b : w569116 M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : w904492.v174840 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tov747052.w775052, (∀ S, w560912.w911999 e.z e.z' S → S.v945542 u ≤ S) →
        ∀ a q, ((b.step a).b q).v945542 u ≤ (b.step a).b q) →
      w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' →
      w352155 e c (fun m => w231339 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (w628217.w467236 (t • b.w034975 (w143928.v254319 K p) f) j' (0 : K) (w231339 p h j' 0 ϱ))
          ((w231339 p h j' 0 ϱ).w954380.w392085
            (w628217.w467236 (t • b.w034975 (w143928.v254319 K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.w034975 (w143928.v254319 K p) f
  obtain ⟨A, hA⟩ := ((w560912.w805022 ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    w159170 h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (w652989 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [w628217.w784212, w628217.w784212, w322504.w976979.w547964, w560912.w927538 ht, w560912.w927538 ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [w884401 (w628217.w393389 _ _ _ _) A, w884401 ((w322504.w976979.w531824 _ _).trans
    (w628217.w393389 _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end w357961.w080701.v687446
