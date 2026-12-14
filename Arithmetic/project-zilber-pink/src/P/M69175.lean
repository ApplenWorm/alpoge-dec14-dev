import P.M29523

set_option autoImplicit false
noncomputable section
namespace w581521.w260169
open Metric Filter Topology Set

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a * τ < b :=
  ((continuous_const_mul a).continuousAt.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds

namespace w467740
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : w467740 G X e d)

def w361910 (f : X → ℂ) : Prop := ∀ (g : G) i, DifferentiableOn ℂ (fun a => f (g • S.ψ i a)) (ball 0 1)
structure w103826 (Ω : Set X) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (L : ι → Set X) (w196953 : ι → G → Prop) (f : ι → X → ℂ) : Prop where
  fr : ∀ a h, w196953 a h → ∀ x, h • x ∈ L a ↔ x ∈ S.Λ (s a)
  cls : ∀ a, ∀ x ∈ L a, ∃ h, h • S.y = x ∧ w196953 a h
  den : ∀ h : G, h • S.y ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ u ∈ S.N r, w196953 a (h * u)
  w442782 : ∀ h : G, h • S.y ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ∀ u ∈ S.N η, ∀ v ∈ S.N η, w196953 a (h * u) → w196953 b (h * v) →
    ∀ x ∈ L a ∩ L b, S.q (h • S.y) x ≤ η → ∃ x' ∈ L a ∩ L b, S.q x x' ≤ r ∧ f a x' = f b x'
  w499379 : ∀ a, S.w361910 (f a)

section
variable {S} {Ω : Set X} {η r : ℝ} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {w196953 : ι → G → Prop} {f : ι → X → ℂ}
theorem w361910.v481252 {f : X → ℂ} (hf : S.w361910 f) (h : G) : S.w361910 fun x => f (h • x) := fun g i => by
  simpa only [mul_smul] using hf (h * g) i
theorem w103826.v481252 (W : S.w103826 Ω η r s L w196953 f) (h : G) {m : X → ℂ} (hm : S.w361910 m) : S.w103826 {x | h • x ∈ Ω} η r s
    (fun a => {x | h • x ∈ L a}) (fun a g => w196953 a (h * g)) fun a x => f a (h • x) * m x where
  fr a g hg x := by rw [← W.fr a _ hg, mul_smul]; rfl
  cls a x hx := by
    obtain ⟨g, e, hg⟩ := W.cls a _ hx
    exact ⟨h⁻¹ * g, by rw [mul_smul, e, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
  den g hg i := by simpa only [mul_assoc] using W.den (h * g) (by rwa [mul_smul]) i
  w442782 g hg a b ha hb u hu v w573381 fa fb x hx hq := by
    obtain ⟨z, hz, h1, h2⟩ := W.w442782 (h * g) (by rwa [mul_smul]) a b ha hb u hu v w573381 (by rwa [mul_assoc]) (by rwa [mul_assoc])
      (h • x) hx (by rwa [mul_smul, S.w168633])
    obtain ⟨z, rfl⟩ : ∃ z', z = h • z' := ⟨h⁻¹ • z, by simp⟩
    exact ⟨z, hz, by rwa [S.w168633] at h1, by rw [h2]⟩
  w499379 a g i := (((W.w499379 a).v481252 h) g i).mul (hm g i)
theorem w103826.v749107 (W : S.w103826 Ω η r s L w196953 f) {a : ι} {g : G} (h : w196953 a g) : g • S.y ∈ L a := (W.fr a g h _).2 (S.w163581 _)
theorem w103826.v117186 (W : S.w103826 Ω η r s L w196953 f) {a : ι} {x z : X} {τ σ : ℝ} (hx : x ∈ L a) (hz : z ∈ L a) (t0 : 0 < τ) (t1 : τ ≤ 1)
    (s1 : σ < 1) (hb : ∀ w ∈ L a, S.q x w ≤ τ → ‖f a w‖ ≤ 1) (h : S.c * S.q x z ≤ σ * τ) : ‖f a z - f a x‖ ≤ 2 * σ := by
  obtain ⟨g, rfl, hg⟩ := W.cls a x hx
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  rw [S.w168633] at h
  have l : σ * τ < τ := by nlinarith
  obtain ⟨b, hb', rfl⟩ := S.w035195 _ z ((W.fr a g hg z).1 hz) (by linarith)
  have n := (S.w132914 _ b hb').2.2.1.trans h
  have := w169351 ((W.w499379 a g (s a)).mono (ball_subset_ball t1)) (M := 1) (z := b) (fun p hp => by
    obtain ⟨p1, -, -, w182631⟩ := S.w132914 _ p (ball_subset_ball t1 hp)
    exact hb _ ((W.fr a g hg _).2 p1) (by rw [S.w168633]; exact w182631.trans (mem_ball_zero_iff.1 hp).le))
    (mem_ball_zero_iff.2 (n.trans_lt l))
  rw [S.w155750, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_left n (by positivity)).trans (le_of_eq ?_))
  field_simp
end

variable [ContinuousMul G] {η : ℝ}
omit S in
theorem split {O : Set G} (h : O ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, v * w ∈ O :=
  let ⟨V, h1, h2⟩ := exists_nhds_one_split h
  ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 h1, fun v a w b => h2 v (interior_subset a) w (interior_subset b)⟩

theorem v157470 (hη : 0 < η) : ∃ C ≥ 1, ∃ N ≥ 0, ∃ ρ₀ > 0, ∀ r ρ : ℝ, 0 ≤ r → S.c * r ≤ ρ → ρ ≤ ρ₀ →
    ∀ Ω (ι : Type) s L w196953 (f : ι → X → ℂ) (ε : ℝ), S.w103826 Ω η r s L w196953 f → S.y ∈ Ω → 0 ≤ ε →
    (∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ C * ρ → S.q S.y z ≤ C * ρ → ‖f a z - f a x‖ ≤ ε) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ N * ε := by
  have c0 := S.v130047
  have c1 := S.c1
  obtain ⟨T, w744651, O, hO, hT⟩ := S.w224524
  obtain ⟨V, w626960, w844658, hV⟩ := split (inter_mem hO (S.nb.mem_of_mem hη))
  obtain ⟨r₀, w575353, hr⟩ := S.nb.mem_iff.1 (w626960.mem_nhds w844658)
  have op : ∀ κ : G, IsOpen {g | κ⁻¹ * g ∈ V} := fun κ => w626960.preimage (continuous_const_mul _)
  obtain ⟨δ, δ0, hδ⟩ := S.v762676 (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => op κ) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) hg (by simpa using w844658)
  have w067778 : IsCompact {g : G | g • S.y = S.y} := S.cp.of_isClosed_subset (by
    simpa only [S.w555943] using isClosed_le S.qc (continuous_const (y := 0))) fun g (hg : _ = _) => by simp [hg, S.v385319]
  obtain ⟨N, w314287, hN⟩ := v113546 w067778 S.cn (one_smul G S.y) (fun κ => {g | κ⁻¹ * g ∈ V}) fun κ _ =>
    (op κ).mem_nhds (by simpa using w844658)
  have C1 : 1 ≤ S.c * (2 * T + 1) := by nlinarith [mul_pos c0 w744651]
  refine ⟨_, C1, 8 + 8 * N, by positivity, min δ (min r₀ (min 1 η / (2 * T))), by positivity,
    fun r ρ h0 h1 h2 Ω ι s L w196953 f ε W hy e0 ho => ?_⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity), le_min_iff] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  have w911673 : r ≤ ρ := by nlinarith
  have h7 : ρ ≤ S.c * (2 * T + 1) * ρ := by nlinarith
  have w276485 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.w168633 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ O ∩ S.N η ∧ w196953 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨⟨a1, a2⟩, a3, w560602⟩ ⟨⟨w747348, w583709⟩, w462446, w810668⟩ w537118 w582664 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ w747348
    simp only [mul_smul, smul_left_cancel_iff, w276485 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' : S.q S.y (g • x) ≤ ρ * (2 * T) := by nlinarith
    obtain ⟨w, ⟨w247127, w187560⟩, w850106, w392929⟩ := W.w442782 κ (hκ.symm ▸ hy) a b w537118 w582664 _ a2 _ w583709 (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (w537118 ▸ hx), e ▸ (W.fr b g' w462446 z).2 (w582664 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have w705478 : S.q S.y w ≤ S.c * (2 * T + 1) * ρ := (S.w020806 _ (g • x) _ (by linarith)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w w247127 _ (W.v749107 a3) w705478 (w560602.trans h7)
    have w780697 := ho b _ (W.v749107 w462446) w w187560 (w810668.trans h7) w705478
    rw [← w392929] at w780697
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ V → P κ a g := fun p hp i => by
    obtain ⟨a, w537118, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, w537118, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (hr (S.nm (w911673.trans h3) hu)), fa, by
      rw [mul_smul, w276485 p hp]; exact (S.v787053 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with w537118 | w537118 <;> rcases two (s b) with w582664 | w582664
    · obtain ⟨o, u, w415444, h⟩ := H0 κ hκ 1
      have h := h κ (by simpa using w844658)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h w537118 w415444,
        H1 κ hκ _ _ _ _ hb h w582664 w415444, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb w537118 w582664]
    · linarith [H1 κ hκ _ _ _ _ hb ha w582664 w537118, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, w415444, h⟩ := H0 κ hκ 0
      have h := h κ (by simpa using w844658)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha w415444 w537118,
        H1 κ hκ _ _ _ _ h hb w415444 w582664, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  haveI : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have w478572 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨κ, hκ, h⟩ := mem_iUnion₂.1 (hδ g (hq.trans h2))
    have u1 := H2 κ hκ a g _ _ ⟨mul_one (κ⁻¹ * g) ▸ hV _ h _ w844658, hg, hq⟩ (hu κ hκ κ (by simpa using w844658))
    have w780697 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (by positivity) (fun κ hκ p hp =>
      H2 κ hκ _ _ _ _ (hu p hp.1 κ hp.2) (hu κ hκ κ (by simpa using w844658))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz w087246 w105579
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), w478572 a x hx w087246, w478572 b z hz w105579,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem w221518 (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ Ω (ι : Type) s L w196953 (f : ι → X → ℂ),
    S.w103826 Ω η (τ ^ 2) s L w196953 f → ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ ε := by
  have c0 := S.v130047
  have c1 := S.c1
  obtain ⟨C, C1, N, w314287, ρ₀, w873201, h⟩ := S.v157470 hη
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ < 1 ∧ N * (2 * σ) ≤ ε := by
    obtain ⟨σ, ⟨a, b⟩, c⟩ := (((small 1 one_pos).and (small (N * 2) hε)).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, by linarith, by linarith⟩
  obtain ⟨δ, ⟨d1, d2⟩, (d0 : 0 < δ)⟩ := (((small C one_pos).and (small (S.c * (S.c * (2 * C))) s0)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, d0, by nlinarith, ?_⟩
  filter_upwards [small S.c d0, small δ w873201, small 1 one_pos, self_mem_nhdsWithin] with τ t1 t2 w823203 (t0 : 0 < τ) Ω ι s L w196953 f W
    p hp hb a b x hx z hz w087246 w105579
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : C * (δ * τ) ≤ τ := by nlinarith
  have := h _ (δ * τ) (sq_nonneg τ) (by nlinarith) t2.le _ _ _ _ _ _ (2 * σ) (W.v481252 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz w087246 w105579 => by
      simp only [Pi.one_apply, mul_one]
      refine W.v117186 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.w020806 _ (g • x) _ (by rw [S.w168633]; linarith)).trans ?_)) ?_
      · rw [S.w168633]; nlinarith
      · have := S.w020806 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        have u : S.q x z ≤ S.c * (2 * C) * (δ * τ) := by nlinarith
        rw [S.w168633]
        nlinarith [mul_le_mul_of_nonneg_left u c0.le]) a b x hx z hz (S.w168633 g _ _ ▸ w087246) (S.w168633 g _ _ ▸ w105579)
  simpa using this.trans s2
end w467740
end w581521.w260169
