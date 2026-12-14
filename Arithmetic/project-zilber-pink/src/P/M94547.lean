import P.M37828

set_option autoImplicit false
noncomputable section
namespace w399838.w059462
open Metric Set w581521.w260169
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : w467740 G X e d)

structure w599178 (η N : ℝ) : Prop where
  w905775 : 4 ≤ S.c
  w382967 : e ≤ S.c
  hη : 1 ≤ S.c * η
  w314287 : 0 ≤ N
  one : 1 ∈ S.N 0
  mul : ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → ∀ u ∈ S.N r, ∀ v ∈ S.N s, u * v ∈ S.N (r + 2 * s)
  sec : ∀ s x, 0 ≤ s → s ≤ 1 → S.q S.y x ≤ s ^ 2 → ∃ g ∈ S.N (S.c * s), g • S.y = x
  w391106 : ∀ r, ∀ u ∈ S.N r, ∀ κ : G, κ • S.y = S.y → κ⁻¹ * u * κ ∈ S.N r
  w102136 : ∀ (v : G → ℂ) ε, (∀ κ p : G, κ • S.y = S.y → p • S.y = S.y → κ⁻¹ * p ∈ S.N (S.c ^ 9)⁻¹ → ‖v p - v κ‖ ≤ ε) →
    ∀ p : G, p • S.y = S.y → ‖v p - v 1‖ ≤ N * ε
  w020667 : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, S.B 0 (b 0) + S.B 1 (b 1) = a ∧ ∀ i, ‖b i‖ ≤ S.c * ‖a‖
  w523663 : ∀ i b, ‖S.B i b‖ ≤ S.c * ‖b‖

theorem w857491 {c x : ℝ} (w905775 : 4 ≤ c) (x0 : 0 ≤ x) {i j : ℕ} (h : i < j) : 4 * (c ^ i * x) ≤ c ^ j * x := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w905775 (by positivity)).trans ((pow_succ' c i).ge.trans
    (pow_le_pow_right₀ (by linarith) h))) x0
theorem w754151 {ρ ε r : ℝ} (h0 : 0 < ρ) (hρ : S.c * S.c * (4 * ρ) ≤ 1) (w575353 : 0 ≤ r) (r1 : S.c * r ≤ ρ) (r2 : S.c * (S.c * r) ≤ ε * ρ)
    {u : G} (hu : u ∈ S.N r) (i : Fin 2) : ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.v130047
  have c1 := S.c1
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, w560602⟩ := S.w132914 i a (sub ha)
    have w531508 := w560602.trans_lt (mem_ball_zero_iff.1 ha)
    have w142267 := S.w770535 r w575353 u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.w020806 S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      refine lt_of_lt_of_le ?_ hρ
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.w994276 a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left w142267 c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := w169351 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

variable {S} {η N : ℝ} (Q : w599178 S η N)
include Q
theorem w599178.w687699 : ∃ ρ > 0, ρ ≤ 1 ∧ S.c * S.c * (4 * ρ) ≤ 1 ∧ S.c ^ 3 * ρ = 1 := by
  have c0 := S.v130047
  obtain ⟨ρ, h0, h⟩ : ∃ ρ > 0, S.c ^ 3 * ρ = 1 := ⟨(S.c ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  exact ⟨ρ, h0, by linarith [w857491 Q.w905775 h0.le (show 0 < 3 by omega)], by linarith [w857491 Q.w905775 h0.le (show 2 < 3 by omega)], h⟩
theorem w599178.w224524 {r : ℝ} (w575353 : 0 ≤ r) (w376869 : S.c ^ 8 * r ≤ 1) : ∀ u ∈ S.N r, ∀ v ∈ S.N r, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ S.c ^ 4 * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := fun u mu v mv => by
  have c0 := S.v130047
  have w905775 := Q.w905775
  obtain ⟨ρ, h0, h1, h2, h3⟩ := Q.w687699
  have hr : S.c ^ 5 * r ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have p1 := w857491 w905775 w575353 (show 1 < 3 by omega)
  have w042049 := w857491 w905775 w575353 (show 3 < 4 by omega)
  have w182631 := w857491 w905775 w575353 (show 4 < 5 by omega)
  have p0 := mul_nonneg c0.le w575353
  have h := fun u (m : u ∈ S.N r) => w754151 S (ε := S.c⁻¹ / 4) h0 h2 w575353 (by linarith) (by
    rw [div_mul_eq_mul_div, le_div_iff₀ four_pos, le_inv_mul_iff₀ c0]; linarith) m
  choose b hb hb' using Q.w020667
  obtain ⟨R, hR⟩ : ∃ R : ((S.B 0).coprod (-S.B 1)).NonlinearRightInverse, (R.nnnorm : ℝ) = S.c :=
    ⟨⟨fun a => (b a 0, -b a 1), ⟨S.c, c0.le⟩, fun a => norm_prod_le_iff.2 ⟨hb' a 0, (norm_neg _).trans_le (hb' a 1)⟩,
      fun a => by simpa using hb a⟩, rfl⟩
  have hu := h u mu
  have w573381 := h v mv
  have hu' := S.v787053 w575353 mu
  have hv' := S.v787053 w575353 mv
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((w573381 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; rw [hR]; ring
  have w087246 := S.q0 S.y (u • S.y)
  have w105579 := S.q0 S.y (v • S.y)
  obtain ⟨s, hs⟩ : ∃ s, s = S.q S.y (u • S.y) + S.q S.y (v • S.y) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * S.c * S.c * s) ⊆ ball 0 ρ := closedBall_subset_ball (by
    linarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * (S.c * r) by linarith) (show 0 ≤ 2 * S.c * S.c by positivity)])
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (w573381 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.w945234 a) (S.w945234 b)).trans (le_of_eq ?_)
    rw [S.w155750, S.w155750, hs]; push_cast; rw [hR]; field_simp; ring)
  obtain ⟨p1', p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, w560602⟩ := S.w132914 0 _ (ball_subset_ball h1 p1')
  refine ⟨_, a1, _, (S.w132914 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.v308409 (hu 0 _ p1').1).2, ← (S.v308409 (w573381 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.w020806 _ (u • S.y) _ (by linarith)).trans ?_
    rw [S.w168633, ← hs, pow_succ', mul_assoc]
    have := w560602.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith [w857491 w905775 s0 (show 0 < 2 by omega), w857491 w905775 s0 (show 2 < 3 by omega)]) c0.le

variable {Ω : Set X} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {w196953 : ι → G → Prop} {f : ι → X → ℂ}
theorem w599178.v157470 {r ρ ε : ℝ} (h0 : 0 ≤ r) (h1 : S.c * r ≤ ρ) (h2 : S.c ^ 20 * ρ ≤ 1) (W : S.w103826 Ω η r s L w196953 f) (hy : S.y ∈ Ω) (e0 : 0 ≤ ε)
    (ho : ∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ S.c ^ 6 * ρ → S.q S.y z ≤ S.c ^ 6 * ρ → ‖f a z - f a x‖ ≤ ε) :
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * ε := by
  have c0 := S.v130047
  have w905775 := Q.w905775
  have hN := Q.w102136
  obtain ⟨r₁, w575353, r1⟩ : ∃ r₁ > 0, S.c ^ 9 * r₁ = 1 := ⟨(S.c ^ 9)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  rw [inv_eq_of_mul_eq_one_right r1] at hN
  have w911673 : r ≤ ρ := by nlinarith
  have w873201 := h0.trans w911673
  have w450000 := w857491 w905775 w575353.le (show 0 < 1 by omega)
  have w456038 := w857491 w905775 w575353.le (show 1 < 8 by omega)
  have w475049 := w857491 w905775 w575353.le (show 8 < 9 by omega)
  have w702372 := w857491 w905775 w873201 (show 0 < 4 by omega)
  have l1 := w857491 w905775 w873201 (show 4 < 5 by omega)
  have w079641 := w857491 w905775 w873201 (show 5 < 6 by omega)
  have w166225 := w857491 w905775 w873201 (show 6 < 9 by omega)
  have w285968 := w857491 w905775 w873201 (show 9 < 20 by omega)
  have hT := Q.w224524 (r := r₁ + 2 * r₁) (by positivity) (by linarith)
  have hη : r₁ + 2 * r₁ ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h5 : 2 * (S.c ^ 4 * ρ) ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h3 : ρ ≤ r₁ := le_of_mul_le_mul_left (show S.c ^ 9 * _ ≤ S.c ^ 9 * _ by linarith) (by positivity)
  have w844658 : ∀ κ : G, κ⁻¹ * κ ∈ S.N r₁ := fun κ => (inv_mul_cancel κ).symm ▸ S.nm w575353.le Q.one
  have hV := Q.mul r₁ r₁ w575353.le (by linarith) w575353.le
  have h7 : ρ ≤ S.c ^ 6 * ρ := by linarith
  have w276485 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.w168633 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ S.N (r₁ + 2 * r₁) ∧ w196953 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨a1, a3, w560602⟩ ⟨w747348, w462446, w810668⟩ w537118 w582664 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ w747348
    simp only [mul_smul, smul_left_cancel_iff, w276485 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (add_le_add w560602 w810668) (by positivity))
    obtain ⟨w, ⟨w247127, w187560⟩, w850106, w392929⟩ := W.w442782 κ (hκ.symm ▸ hy) a b w537118 w582664 _ (S.nm hη a1) _ (S.nm hη w747348) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (w537118 ▸ hx), e ▸ (W.fr b g' w462446 z).2 (w582664 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have w705478 : S.q S.y w ≤ S.c ^ 6 * ρ := (S.w020806 _ (g • x) _ (by linarith)).trans (by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w w247127 _ (W.v749107 a3) w705478 (w560602.trans h7)
    have w780697 := ho b _ (W.v749107 w462446) w w187560 (w810668.trans h7) w705478
    rw [← w392929] at w780697
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ S.N r₁ → P κ a g := fun p hp i => by
    obtain ⟨a, w537118, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, w537118, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (S.nm (w911673.trans h3) hu), fa, by
      rw [mul_smul, w276485 p hp]; exact (S.v787053 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with w537118 | w537118 <;> rcases two (s b) with w582664 | w582664
    · obtain ⟨o, u, w415444, h⟩ := H0 κ hκ 1
      have h := h κ (w844658 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h w537118 w415444,
        H1 κ hκ _ _ _ _ hb h w582664 w415444, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb w537118 w582664]
    · linarith [H1 κ hκ _ _ _ _ hb ha w582664 w537118, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, w415444, h⟩ := H0 κ hκ 0
      have h := h κ (w844658 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha w415444 w537118,
        H1 κ hκ _ _ _ _ h hb w415444 w582664, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  have : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have w478572 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨g', m, e⟩ := Q.sec (r₁ / S.c) _ (by positivity) ((div_le_one c0).2 (by linarith)) (hq.trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := (S.c ^ 9) ^ 2) ?_ (by positivity)
      rw [← mul_pow, r1]; linarith))
    have hκ : (g'⁻¹ * g) • S.y = S.y := by rw [mul_smul, ← e, inv_smul_smul]
    have h := Q.w391106 _ _ m _ hκ
    rw [mul_div_cancel₀ _ c0.ne', mul_assoc, mul_inv_cancel_left] at h
    generalize g'⁻¹ * g = κ at h hκ
    have u1 := H2 κ hκ a g _ _ ⟨S.nm (by linarith) h, hg, hq⟩ (hu κ hκ κ (w844658 κ))
    have w780697 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (fun κ p hκ hp m =>
      H2 κ hκ _ _ _ _ (hu p hp κ m) (hu κ hκ κ (w844658 κ))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz w087246 w105579
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), w478572 a x hx w087246, w478572 b z hz w105579,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem w599178.w221518 {δ τ : ℝ} (t0 : 0 < τ) (s1 : S.c ^ 9 * δ < 1) (t1 : S.c * τ ≤ δ) (t2 : S.c ^ 20 * τ ≤ 1)
    (W : S.w103826 Ω η (τ ^ 2) s L w196953 f) : ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) :=
    fun p hp hb a b x hx z hz w087246 w105579 => by
  have c0 := S.v130047
  have w905775 := Q.w905775
  have d0 := (mul_pos c0 t0).trans_le t1
  have w823203 := w857491 w905775 t0.le (show 0 < 20 by omega)
  have d1 := w857491 w905775 d0.le (show 0 < 6 by omega)
  have d2 := w857491 w905775 d0.le (show 6 < 9 by omega)
  have d3 := w857491 w905775 (mul_pos d0 t0).le (show 8 < 9 by omega)
  have w485701 : 0 ≤ S.c ^ 8 * (δ * τ) := by positivity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : S.c ^ 6 * (δ * τ) ≤ τ := by rw [← mul_assoc]; exact mul_le_of_le_one_left t0.le (by linarith)
  have := Q.v157470 (ρ := δ * τ) (ε := 2 * (S.c ^ 9 * δ)) (sq_nonneg τ) (by nlinarith) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    t0.le (by linarith)) (by positivity)).trans t2) (W.v481252 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz w087246 w105579 => by
      simp only [Pi.one_apply, mul_one]
      refine W.v117186 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.w020806 _ (g • x) _ (by rw [S.w168633]; linarith)).trans ?_)) ?_
      · rw [S.w168633]; nlinarith
      · have := S.w020806 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        rw [S.w168633]
        linarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add w087246 w105579) c0.le)) c0.le])
    a b x hx z hz (S.w168633 g _ _ ▸ w087246) (S.w168633 g _ _ ▸ w105579)
  simpa using this

theorem w599178.v957874 : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)), e * 2 = m ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ S.c ^ 4 * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ S.c ^ 4 ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have c0 := S.v130047
  choose b hb hb' using Q.w020667
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have n : ∀ j, ‖b' j‖ ≤ S.c := fun j => (hb' _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, rfl, fun a => ⟨?_, ?_⟩, fun w => ?_,
    fun j => ⟨(n j).trans (le_self_pow₀ S.c1 four_ne_zero), ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · rw [hT]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul (norm_le_pi_norm w j) ((Q.w523663 _ _).trans
      (mul_le_mul_of_nonneg_left (n j) c0.le)) (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    linarith [mul_le_mul_of_nonneg_right Q.w382967 (show 0 ≤ S.c ^ 2 * ‖w‖ by positivity), w857491 Q.w905775 (norm_nonneg w) (show 3 < 4 by omega),
      show 0 ≤ S.c ^ 3 * ‖w‖ by positivity]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

omit Q in
def w554120 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
variable (ap : w554120) {R B σ δ τ : ℝ} (w588463 : 1 ≤ R) (hB : B = S.c * R * (S.c ^ 4 * 2)) (s0 : 0 < σ) (hδ : δ = S.c ^ 8 * σ * B)
  (s1 : S.c ^ 9 * δ < 1) (t0 : 0 < τ) (t1 : B * τ ≤ σ ^ 2) (W : S.w103826 Ω η (τ ^ 2) s L w196953 f)
include w588463 hB s0 hδ s1 t0 t1
theorem w599178.w365333 : S.c * R ≤ B ∧ 1 ≤ B ∧ R ≤ B ∧ S.c ^ 8 * σ ≤ δ ∧ S.c ^ 17 * σ < 1 ∧ B * τ ≤ σ ∧ τ ≤ B * τ := by
  have c0 := S.v130047
  have a : R ≤ S.c * R := le_mul_of_one_le_left (by linarith) S.c1
  have b : S.c * R ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ S.c1 (n := 4)])
  have c : S.c ^ 8 * σ ≤ δ := hδ ▸ le_mul_of_one_le_right (by positivity) (by linarith)
  have d : S.c ^ 17 * σ < 1 := by linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ S.c ^ 9 by positivity)]
  exact ⟨b, by linarith, a.trans b, c, d, t1.trans (pow_le_of_le_one s0.le (by linarith [w857491 Q.w905775 s0.le (show 0 < 17 by omega)])
    two_ne_zero), le_mul_of_one_le_left t0.le (by linarith)⟩
theorem w599178.w615611 {ρ : ℝ} (w288486 : ρ ≤ 1) (w099963 : S.c ^ 3 * ρ = 1) : (0 < δ ∧ δ ≤ 2 * S.c ∧ B * τ < ρ ∧ σ ≤ 1 ∧ S.c * σ ≤ 1) ∧
    (S.c * σ + 2 * τ ^ 2 ≤ 2 * (S.c * σ) ∧ S.c * (B * τ) < 1 ∧ S.c * R * τ < 1 ∧ S.c ^ 2 * τ ≤ δ / 2) ∧ S.c * τ ≤ δ ∧
    S.c ^ 20 * τ ≤ 1 ∧ S.c * (2 * (S.c * σ)) ≤ ρ ∧ S.c * (S.c * (2 * (S.c * σ))) ≤ S.c ^ 8 * σ / 2 * ρ := by
  have c0 := S.v130047
  have w905775 := Q.w905775
  obtain ⟨a1, a2, -, a3, w560602, w531508, w142267⟩ := Q.w365333 w588463 hB s0 hδ s1 t0 t1
  have w450000 := w857491 w905775 s0.le (show 0 < 1 by omega)
  have w456038 := w857491 w905775 s0.le (show 1 < 2 by omega)
  have w475049 := w857491 w905775 s0.le (show 2 < 3 by omega)
  have w303567 := w857491 w905775 s0.le (show 3 < 5 by omega)
  have w353047 := w857491 w905775 s0.le (show 5 < 6 by omega)
  have w629055 := w857491 w905775 s0.le (show 6 < 8 by omega)
  have w670006 := w857491 w905775 s0.le (show 8 < 17 by omega)
  have w839076 : S.c ^ 3 * σ ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have d0 : 0 < δ := by linarith
  have d1 := w857491 w905775 d0.le (show 0 < 9 by omega)
  have t2 : B * τ < ρ := by linarith
  have w823203 : τ ^ 2 ≤ τ := pow_le_of_le_one t0.le (by linarith) two_ne_zero
  have w874698 := mul_le_mul_of_nonneg_left (w142267.trans w531508) (show 0 ≤ S.c ^ 2 by positivity)
  have w673434 := mul_le_mul_of_nonneg_left w531508 c0.le
  have w105799 : S.c * R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a1 t0.le]
  have t8 := mul_le_mul_of_nonneg_left (w142267.trans t1) (show 0 ≤ S.c ^ 20 by positivity)
  have t9 := mul_le_one₀ w560602.le (show 0 ≤ S.c ^ 3 * σ by positivity) (w839076.trans w288486)
  exact ⟨⟨d0, by linarith, t2, by linarith, by linarith⟩, ⟨by linarith, by linarith, w105799, by linarith⟩,
    by linarith [mul_le_mul_of_nonneg_left w142267 c0.le], by linarith, by linarith,
    by linarith [congrArg (S.c ^ 5 * σ * ·) w099963]⟩
include ap W
theorem w599178.v807956 (w976298 : ∀ x, S.q S.y x ≤ 1 → x ∈ Ω) (hf : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ S.c * (B + 2 * S.c) * τ → ‖f a x‖ ≤ 1) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ →
      ‖f a x - φ (S.A z)‖ ≤ (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) := by
  have c0 := S.v130047
  have w905775 := Q.w905775
  have w314287 := Q.w314287
  obtain ⟨m, i, b, T, T', hm, hT, w905124, hb⟩ := Q.v957874
  obtain ⟨ρ, w873201, w288486, w468430, w099963⟩ := Q.w687699
  obtain ⟨⟨d0, d1, t2, a1, a2⟩, ⟨a3, w673434, w105799, w874698⟩, w560602, w531508, w142267, a7⟩ := Q.w615611 w588463 hB s0 hδ s1 t0 t1 w288486 w099963
  have ho := Q.w221518 t0 s1 w560602 w531508 W
  rw [hm]
  have w322938 : 0 < (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) := by positivity
  generalize (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) = ω at ho w322938
  have hV := fun u (m : u ∈ S.N (2 * (S.c * σ))) => w754151 S w873201 w468430 (by positivity) w142267 a7 m
  have w564077 : 0 ≤ S.c ^ 4 := by positivity
  clear w560602 w531508 w142267 a7 w468430 w099963 s1
  generalize S.c ^ 4 = β at hB w905124 hb w564077
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have w805103 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have w044747 : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h w805103.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ w044747 _ ((w905124 w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.w806159 h).trans n⟩
  have w573381 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ ω) := fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have w007793 : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.w020806 _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, w007793 a x hx (hq.trans (mul_le_mul_of_nonneg_right d1 t0.le)), fun _ a' x' hx' hq' =>
        ho z (w976298 z (by linarith)) w007793 a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using w573381
  obtain ⟨Φ, hΦ, w763155⟩ := ap _ ω (fun w => val (S.χ (κ • T w))) (fun w => v1 _) (fun w hw j => by
    obtain ⟨w247127, w187560⟩ := hp _ (w215508 hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := Q.sec σ _ s0.le a1 (w187560.trans t1)
    obtain ⟨a, w537118, u, hu, fa⟩ := W.den g (w976298 _ (by rw [e]; linarith)) (i j)
    have mv := hV _ (S.nm a3 (Q.mul _ _ (by positivity) a2 (sq_nonneg τ) g hg u hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact w044747 _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) w564077)
    have w841755 : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.w499379 a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball w288486 (w841755 t ht), fun t ht => ?_⟩
    obtain ⟨m1, w066881⟩ := mv _ (w841755 t ht)
    obtain ⟨p1, p2⟩ := hp _ (w215508 hw j ht)
    rw [norm_sub_rev]
    refine v2 _ p2 a _ ((W.fr a _ fa _).2 (by rw [w537118]; exact (S.w132914 _ _ (ball_subset_ball w288486 (w841755 t ht))).1)) ?_
    have w894543 := w066881 0 (mem_ball_self w873201)
    have w258653 := S.w994276 (mv 0 (mem_ball_self w873201)).1 (z := g • S.y) (by rw [e]; linarith [mul_le_mul_of_nonneg_left w187560 c0.le])
    have w743280 := S.v787053 (sq_nonneg τ) hu
    rw [S.w155750] at w894543 w258653
    rw [sub_zero] at w894543
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.w168633, S.qs], e, (S.w113164 _ w247127).1] at w258653
    have w399601 : S.c ^ 8 * σ / 2 * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by rw [hδ]; ring))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.v308409 m1).2]
    refine ((S.w113164 _ p1).2 _ (S.v308409 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le w894543 w258653).trans (by
      linarith [mul_le_mul_of_nonneg_left w743280 c0.le, mul_le_mul_of_nonneg_right w874698 t0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel) w322938
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by linarith [mul_lt_mul_of_pos_left hz c0]
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 w805103), (hT _).1, (S.v308409 (h.trans w105799)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ w805103, hκ]
    exact ((hT _).2.trans (S.w945234 (h.trans w105799))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨w247127, w187560⟩ := hw z hz
  have u1 := w763155 _ w247127
  have w780697 := (hp _ (ball_subset_ball one_le_two w247127)).2
  rw [w187560] at u1 w780697
  linarith [v2 z w780697 a x hx hq, norm_sub_le_norm_sub_add_norm_sub (f a x) (val z) (Φ (κ⁻¹ • T' (S.A z)))]

theorem w599178.fin {j : G → X → ℂ} {w : X → ℝ} (J : S.v405338 j w) {V ε : ℝ} (hV : Real.exp (S.c * (S.c * (B + 2 * S.c)) ^ 2) ≤ V)
    (hε : Real.exp S.c * (2 * V * S.c * δ) + (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) * V ≤ ε) {k : ℕ}
    (hk : k * τ ^ 2 = 1) (hf : ∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) (p : G) (w976298 : ∀ x, S.q (p • S.y) x ≤ 1 → x ∈ Ω) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (p * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (p * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((p * g) • x) / j (p * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.v130047
  have c1 := S.c1
  obtain ⟨-, -, a2, a3, w560602, w531508, w142267⟩ := Q.w365333 w588463 hB s0 hδ s1 t0 t1
  have w450000 := w857491 Q.w905775 s0.le (show 0 < 1 by omega)
  have w456038 := w857491 Q.w905775 s0.le (show 1 < 8 by omega)
  have w670006 := w857491 Q.w905775 s0.le (show 8 < 17 by omega)
  have w485701 : 0 < δ := by linarith
  have d2 : S.c * δ < 1 := by linarith [w857491 Q.w905775 w485701.le (show 1 < 9 by omega), mul_pos c0 w485701]
  have w368369 : S.c * τ < δ := by linarith [mul_le_mul_of_nonneg_left (w142267.trans w531508) c0.le]
  have t2 : R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a2 t0.le]
  have w823203 : τ < 1 := by linarith
  have w105420 := (Real.exp_pos _).trans_le hV
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = V := ⟨V, Complex.norm_of_nonneg w105420.le⟩
  have w064955 := norm_pos_iff.1 (hM ▸ w105420)
  obtain ⟨φ, hφ, h⟩ := Q.v807956 ap w588463 hB s0 hδ s1 t0 t1 (W.v481252 p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.v164908 _ _)) w064955)
    (fun x hx => w976298 _ (by rwa [S.w168633])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, hM, div_le_one w105420]
      exact (J.w236842 hk hq (hf a _ hx)).trans hV
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (w976298 _ (by rw [mul_smul, S.w168633]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.v749107 fa, (S.v787053 (sq_nonneg τ) hu).trans_lt (by
      linarith [mul_lt_mul_of_pos_right w368369 t0])⟩
  have w702372 : S.c * S.q S.y x ≤ S.c * δ * τ := by linarith [mul_lt_mul_of_pos_left hq c0]
  have l1 : S.c * δ * τ < τ := mul_lt_of_lt_one_left t0 d2
  have w079641 : S.c * S.q S.y x < 1 := by linarith
  have w747348 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.w236842 (R := 1) hk (by linarith [le_mul_of_one_le_left (S.q0 S.y x) c1]) (hf a _ hx)
  refine ⟨w747348, ?_⟩
  have w583709 := w169351 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := V) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => (J.v728589 (x := g • S.χ a) (R := S.c * (B + 2 * S.c)) hk ((S.w020806 _ (g • S.y) _ (by linarith)).trans (by
      have := (S.w806159 (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.w168633, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right a2 t0.le, le_mul_of_one_le_left t0.le c1]) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.w962180]
      exact pow_le_one₀ (J.w579066 _).1.le (J.w579066 _).2.1)).trans hV) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.w945234 w079641]))
  rw [(S.v308409 w079641).2, S.w013014, sub_zero, norm_sub_rev] at w583709
  have w462446 : 2 * V / τ * ‖S.A x‖ ≤ 2 * V * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.w945234 w079641).trans w702372) (by positivity)).trans (le_of_eq (by field_simp))
  have w810668 := mul_le_mul_of_nonneg_right (h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.w168633]; exact hq.le)) (norm_nonneg M)
  rw [← norm_mul, hM] at w810668
  have w623347 := mul_le_mul w747348 (w583709.trans w462446) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at w623347
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le w623347 w810668).trans hε)
  have n1 := J.v164908 p (g • x)
  have w570428 := J.v164908 g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end w399838.w059462
