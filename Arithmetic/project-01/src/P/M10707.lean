import P.M61363
import P.M75577
import P.M52220
import P.M30322
import P.M81747
import P.M53238

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

open w439130.w772194.w992875 w439130.w772194.w783815 w439130.w772194.w581459 w439130.w772194.w252961 w439130.w772194.w855951


private theorem v671947 {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, w578897, w053627⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem w858419 {n : ℕ} {f g : v506607 n → ℝ} {z : v506607 n} (h : f =ᶠ[𝓝 z] g) :
    w665217 f z = w665217 g z := by
  unfold w665217 w292380
  rw [h.fderiv.fderiv_eq]

private theorem w190714 {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem w134422 {n : ℕ} {f : v506607 n → ℝ} {x : v506607 n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem w296625 {n : ℕ} {f : v506607 n → ℝ} {x : v506607 n} (h : ∀ v, 0 ≤ w292380 f x v) :
    0 ≤ w665217 f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem w318136 {n : ℕ} {x y : v506607 n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem w113197 : w331952 := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, w387345⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, w299735, hC₂⟩ :=
    w082178 y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, w512983⟩ := w279300 hL hG hρ
  obtain ⟨C₄, w234392, w538917⟩ := w267422 hρ
  have hcb : ∀ (x : v506607 n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have w387574 : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top w299735)
  set B : Set (v506607 n) := ball y₀ (r / 2) with hB
  have w633376 : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have w229375 : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have w951743 : 0 < (volume B).toReal := ENNReal.toReal_pos w633376.ne' w229375
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have w951818 : 0 < Λ := by positivity
  have w803279 : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal w229375, ← ENNReal.ofReal_mul w951818.le, hΛ, div_mul_cancel₀ _ w951743.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal w387574).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with w760597
  have w385049 : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top w234392 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with w827815
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have w880922 : ∀ k, 0 < ε k := fun k => by positivity
  have w638862 : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have w003393 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => w880922 k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → v506607 n → ℝ := fun k => w314126 ρ (ε k) w with w573381
  have w182117 : ∀ k, ∀ x : v506607 n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ w292380 (v k) x u := fun k x hx =>
    w387345 (ε k) (w880922 k) x (hcb x _ _ hx (by linarith [w638862 k]))
  set f : ℕ → v506607 n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (w665217 (v k) z) with hf
  set w757149 : ℕ → Set (v506607 n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with w600060
  have w373821 : ∀ k, ENNReal.ofReal Λ * volume (w757149 k) ≤ K := by
    intro k
    refine (w707123 (f k) (w757149 k) _ _ fun y hy => hy.2).trans
      (w190714 ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => w134422 (w182117 k x hx).1) (fun x hx => ?_)
      (fun x hx => w296625 (w182117 k x hx).2.2)
    refine w521966 hρ (w880922 k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [w638862 k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (v506607 n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    w314126 ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), w665217 (w314126 ρ s w) z ≤ Λ'}
    with w281082
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ w757149 k := by
    intro y hy w986095
    have hyr : dist y y₀ < r / 2 := hy
    by_contra w000881
    rw [Filter.not_eventually] at w000881
    apply w986095
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have w450980 : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (w665217 (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine w000881.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (w665217 (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => w314126 ρ s (v k) y - v k y) atTop
          (𝓝 (w314126 ρ s w y - w y)) := by
        have h1 : (fun k => w314126 ρ s (v k) y) = fun k => w314126 ρ (ε k) (w314126 ρ s w) y :=
          funext fun k => w962147 hρ isOpen_ball hw.1.1 hb hs0 (w880922 k)
            (hcb y _ _ hyr (by linarith [w638862 k]))
        have h2 : Tendsto (fun k => w314126 ρ s (v k) y) atTop (𝓝 (w314126 ρ s w y)) := by
          rw [h1]
          refine (w599577 hρ (δ := r / 10) (by positivity) ?_).comp w003393
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (w387345 s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp w003393)
      have hle := v671947 hlim (w450980.mono fun k hk => w512983 (v k) y s Λ hs0 w951818.le
        (fun z hz => w134422 (w182117 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (w182117 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have w859294 : ∃ᶠ k in atTop, w665217 (w314126 ρ s (v k)) z ≤ Λ₂ := by
        refine w450980.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have w209202 : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := w538917 (v k) z s hs0
          (fun x hx => w134422 (w182117 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => w296625 (w182117 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (w665217 (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [w629795 y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (w665217 (w314126 ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              w190714 h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal w385049).1 ((ENNReal.mul_le_mul_iff_left hV0 w209202).1 h4)
      have hlim : Tendsto (fun k => w665217 (w314126 ρ s (v k)) z) atTop
          (𝓝 (w665217 (w314126 ρ s w) z)) := by
        have heq : ∀ k, w665217 (w314126 ρ s (v k)) z =
            w314126 ρ (ε k) (w665217 (w314126 ρ s w)) z := by
          intro k
          rw [w858419 (g := w314126 ρ (ε k) (w314126 ρ s w)) ?_,
            w502818 hρ (w880922 k) (fun x hx => w134422 (w387345 s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, w638862 k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact w962147 hρ isOpen_ball hw.1.1 hb hs0 (w880922 k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [w638862 k]))
        simp_rw [heq]
        refine (w599577 hρ (δ := r / 100) (by positivity)
          (w615206 isOpen_ball fun x hx => w134422 (w387345 s hs0 x ?_).1)).comp w003393
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (v671947 hlim w859294).trans (le_max_right _ _)
  set A : ℕ → Set (v506607 n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), w757149 k with hA
  have w175775 : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases w986095 : y ∈ G
    · exact Or.inl w986095
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy w986095)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [w175775.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (w190714 (measure_mono fun y hy => ?_) _).trans (w373821 N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro w736210
  have w896707 : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [w736210, zero_add]
  exact lt_irrefl _ (w803279.trans_le ((w190714 w896707 _).trans hUnion))


end w439130.w772194
