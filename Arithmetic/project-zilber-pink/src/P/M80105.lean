import P.M41895

set_option autoImplicit false
noncomputable section
namespace w399838.F.w915899
open Matrix Complex Filter Topology w581521 w581521.N w581521.w063846 w174642.B w581521.N.w019269 w581521.N.w939031 w581521.N.w082629 Metric
open w810138.v028199 (w745872)
variable {D : w063846} (w109143 : N.w781405) {x₀ : w295602 D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.w498032} {k M : ℕ} {ξ : Fin k → w295602 D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (w059429 : N.w943397) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {η : ℝ}
  (w512593 : 0 < η) {Θ : (Fin a.m → ℂ) × w295602 D.n ℂ → κ → ℂ}
  (w464246 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (w894435 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.w062698 (a.w366591 z) x y →
    w810138.w478944 (Θ (fun j => w810138.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem w736190 (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖w041377 a ℂ ((2 * M : ℂ) • z) + (2 * I) • v337716 y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : w295602 D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => w041377 a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • v337716 p.2) (Continuous.continuousOn (by
        have := (w041377 a ℂ).continuous_of_finiteDimensional
        unfold v337716
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [w911169, v337716, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include w109143 h₀ w059429 hM w512593 w464246 w894435
include hξ in
theorem w626646 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (w745872 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), w863079 (w356276 q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → w165337 D (G a ξ (P M r ζ)) x₀ y →
      w810138.w478944 (F (w745872 ζ)) (θ y) := by
  obtain ⟨ψ, r₁, w575353, hψ⟩ := v034202 w109143 h₀ hξ w059429 w512593 (a := a) w894435
  clear w894435 w059429
  refine ⟨min r₁ η, lt_min w575353 w512593, fun r w575353 r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => w553964 (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨w087246, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, w745872, sub_add_cancel]⟩
      rw [w745872, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at w087246 hu
    have l := fun i => w895328 (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨w747348, w583709, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := w402188.2 analyticAt_id
    have e' : (fun i => w553964 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => w553964 (q (Fin.natAdd a.m i))) q :=
      w402188.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      w402188.1 fun j => analyticAt_const.mul (c _)
    refine (w402188.2 ((w464246 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (w747348.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans w087246)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at w583709
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((v156606 w109143 h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * w745872 ζ (Fin.castAdd k j)) =
        fun j => w810138.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [w810138.ex, w745872, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (v132643 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => w553964 (w745872 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, w745872, sub_add_cancel] using (w895328 (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem w986721 (sl : w252701) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, v821721 θ (w744042 a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, w165337 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, w165337 D (G a ξ p) x₀ x → w165337 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, w575353, hr⟩ := w626646 w109143 h₀ hξ w059429 hM w512593 w464246 w894435
  obtain ⟨r, w575353, r1⟩ := exists_between (lt_min w575353 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, w459039, w367924⟩ := hr r w575353 r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := w736190 (a := a) hM B
  clear hr w894435 w464246 sl
  have w412269 := w667625 a w109143 h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 w575353), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    w041377 a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, w165337 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ w165337 D (G a ξ (P M r ζ)) x₀ (v749107 (G a ξ (P M r ζ)) x₀) ∧
      ‖v749107 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => w991520 a ξ (w976658 M r h).1 (w976658 M r h).2, fun _ => w412269 _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => w459039 q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, w911169, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [w890105 M r ζ (congrFun h), w726535 a ξ w109143, w345340]
    rfl
  · obtain ⟨w747348, w583709, w462446, -⟩ := box hM e w575353 r1.2.2.le ht
    exact ⟨fun j => ⟨(w747348 j).1, (w747348 j).2.trans (by linarith)⟩, fun i => (w462446 i).trans c1, hc _ t _ w583709 b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (w331979 M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => w962326 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((v156606 w109143 h₀ hξ w' _ x).1 ((v156606 w109143 h₀ hξ w _ x).2 u)) u)),
      fun y => w367924 _ _ (box hM e' w575353 r1.2.2.le ht).2.2.2 (w305471 hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e w575353 r1.2.2.le ht).1 j).1, (w305471 hM e).2⟩
  · obtain ⟨ζ, e⟩ := w441428 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (v156606 w109143 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := w971033 w109143 h₀ (w412269 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ w512593 w464246 w894435 in
theorem w885558 (sl : w252701) (w236842 : w912355) (w894435 : w268837) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.w498032) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (w295602 D.n ℝ)), (∀ i, v821721 θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := w236842 D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, v821721 θ (w744042 a B s) by
    obtain ⟨η, w512593, Θ, w464246, m⟩ := w894435 D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := w986721 w109143 (a.w115587.2 hx) w059429 hM w512593 w464246 m sl B
    exact ⟨s, nhdsWithin_mono _ a.w115587.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.w115587.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => w744042 a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end w399838.F.w915899
