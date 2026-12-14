import P.M38721

set_option autoImplicit false
noncomputable section
namespace w581521.N.w082629
open Matrix Complex Filter Topology w581521.w063846 w174642.B w581521.N.w019269 w581521.N.w939031 Metric MvPolynomial
open w810138.v028199 (w745872 v667774 w273579 v957874 Germ w239087)
open w581521.N.w593959 (v674267 v579514)
variable {D : w063846}

def v949032 (V : Set (w295602 D.n ℝ)) (p : w295602 D.n ℝ) (v : w427199 D.n ℤ) : Prop := ∃ (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
  D.w676963 y ∧ w810138.w750543 (w810138.w536605 w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ w810138.w890648 1 (w810138.w536605 w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)
def w947202 (V : Set (w295602 D.n ℝ)) (T : ℝ) (p : w295602 D.n ℝ) (v : w427199 D.n ℤ) : Prop :=
  p ∈ V ∧ D.w746031 (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def w744042 (a : D.w498032) (B : ℝ) (s : Set (w295602 D.n ℝ)) : Set (w295602 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.w062698 (a.w366591 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def v749107 (g : w427199 D.n ℂ) (x : w295602 D.n ℝ) : w295602 D.n ℝ := Classical.epsilon fun y => w165337 D g x y
theorem w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem w686792 (a : D.w498032) {k M : ℕ} {v : w427199 D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.w046811 y = D.w046811 y * v.map (Int.cast : ℤ → ℂ) → ‖v957874 (w617383 a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(w617383 a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [w307075, w945512, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [v957874, Pi.single_apply] using this

variable (w109143 : w781405) {x₀ y₁ : w295602 D.n ℝ} (h₀ : x₀ ∈ D.X)
include w109143 h₀
theorem w971033 {g : w427199 D.n ℂ} (u : v298013 D g) (t : w165337 D g x₀ y₁) : v749107 g x₀ = y₁ :=
  (((w109143 D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => w165337 D g x₀ y) ⟨_, t⟩)
theorem v888293 {v : w427199 D.n ℤ} (h : D.w746031 (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.w046811 x₀ = D.w046811 x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((w109143 D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [w307075]
  exact this

theorem w754461 (w059429 : w943397) {g : ℂ → w427199 D.n ℂ} (w464246 : w508730 (w356276 0) g) (w412269 : ∀ s, v298013 D (g s)) (t : w165337 D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (v749107 (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, w165337 D (g s) x₀ (v749107 (g s) x₀) := by
  obtain ⟨Φ, w079063, -, w322887⟩ := w059429 D _ w253539 y₁ t.1
  have i := v579514 (w412269 0)
  have w791590 : AnalyticAt ℂ (F := w523590 D.n) (fun s => g s * v674267 (g 0)) 0 := (w464246.mul (w508730.const _)).w464246
  have T : Tendsto (fun s => g s * v674267 (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact w791590.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, w165337 D (g s) x₀ (v749107 (g s) x₀) ∧ Φ (g s * v674267 (g 0)) = D.co D.y₀ (v749107 (g s) x₀) :=
    (T.eventually (w322887 _ univ_mem)).mono fun s e => by
      have u := w165106 (w412269 s) (v449048 (w412269 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((w109143 D).2.2 x₀ h₀).2.2.2 _ _ (w412269 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [w971033 w109143 h₀ (w412269 s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(w079063.comp_of_eq w791590 i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.w498032} {k M : ℕ} {ξ : Fin k → w295602 D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (w295602 D.n ℝ)}
include hξ
theorem v156606 {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : w165337 D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : w295602 D.n ℝ) :
    D.w062698 (a.w366591 z) y₁ y ↔ w165337 D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [w726535 a ξ w109143]
  exact (((w109143 D).2.2 x₀ h₀).2.2.2 _ _ (w667625 a w109143 h₀ hξ p) t).2.1 _ _ (w203867 a w109143 z)

theorem v163401 (w059429 : w943397) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : w427199 D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : w165337 D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (w165337 D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, w165337 D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.w746031 (v152324 d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : v949032 V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, w911673, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨w747348, w583709⟩ := w754461 w109143 h₀ w059429 (g := fun s => G a ξ (P M r (ζ s)))
    (w991520 a ξ (w976658 M r (w402188.2 h2)).1 (w976658 M r (w402188.2 h2)).2) (fun s => w667625 a w109143 h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := w808087 (w747348.eventually_analyticAt.and (h1.eventually_analyticAt.and (w583709.and
    ((h2.continuousAt.eventually hQ).and (w911673.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : v749107 (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact w971033 w109143 h₀ (w667625 a w109143 h₀ hξ _) t
  refine ⟨fun t => v749107 (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => v152324 (d (ρ * t)), ⟨w499379 fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    w499379 (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : v749107 (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change v152324 (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem v569334 {v : w427199 D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : v957874 (w617383 a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.w366591 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [w345340, map_smul, w945512, map_smul, ← w945512]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (w862470 a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.w366591 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [w890105 M r ζ fun i => (w552753 a v s i).symm.trans (congrFun h _), w726535 a ξ w109143, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (w203867 a w109143 _).1, mul_assoc]

variable (w059429 : w943397) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} (hV : w810138.F.v556251 D.X (w810138.F.w357546 θ) V) {η : ℝ}
  (w512593 : 0 < η) {Θ : (Fin a.m → ℂ) × w295602 D.n ℂ → κ → ℂ}
  (w464246 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (w894435 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.w062698 (a.w366591 z) x y →
    w810138.w478944 (Θ (fun j => w810138.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include w059429 w512593 in
theorem v034202 {W : Set (w295602 D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → w295602 D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, w165337 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, w079063, -, w322887⟩ := w059429 D _ w253539 x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have w262425 : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (w079063.comp_of_eq (w168052 a ξ 0) (w006941 a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, w165337 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((w016149 a ξ).comp i.continuousAt).eventually (w322887 W hW)).mono fun u e => e (w667625 a w109143 h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from w006941 a ξ] at t
  rw [(((w109143 D).2.2 x₀ h₀).2.2.2 _ _ w069774 (w005828 h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (w262425.eventually_analyticAt.and
    ((w262425.continuousAt.eventually_mem (ball_mem_nhds _ w512593)).and ev))⟩

include w059429 hM hV w512593 w464246 w894435
theorem w667821 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (w745872 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → w165337 D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (w745872 ζ) = 0) := by
  obtain ⟨ψ, r₁, w575353, hψ⟩ := v034202 w109143 h₀ hξ w059429 w512593 (a := a) w894435
  obtain ⟨n, Q, hQ⟩ := w228561 hV
  clear w894435 hV w059429
  refine ⟨min r₁ η, lt_min w575353 w512593, fun r w575353 r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => w553964 (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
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
    refine w810138.v028199.w274650 _ q (w402188.2 ((w464246 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (w747348.comp_of_eq c1 e')) rfl)) (Q i)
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
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem v807956 (h0 : w239087) (sl : w252701) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, w830823 ε (w947202 V) (v949032 V) (w744042 a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, w165337 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, w165337 D (G a ξ p) x₀ x → w165337 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, w575353, hr⟩ := w667821 w109143 h₀ hξ w059429 hM hV w512593 w464246 w894435
  obtain ⟨r, w575353, r1⟩ := exists_between (lt_min w575353 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, w459039, w367924⟩ := hr r w575353 r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := w985359 a (k := k) M hM B
  clear hr w894435 w464246 hV sl
  have w412269 := w667625 a w109143 h₀ hξ
  simp only [fun p => (inv_eq_right_inv (v579514 (w412269 p))).symm] at hR
  have w374330 : ∀ {ζ y} d, w165337 D (G a ξ (P M r ζ)) x₀ y → (v667774 R d ζ ↔ D.w746031 (v152324 d) y) := fun d t =>
    (hR d _).trans ((((w109143 D).2.2 x₀ h₀).2.2.2 _ _ (w412269 _) t).2.2 _).symm
  have hE : ∀ ζ, w273579 F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (w745872 ζ) = 0 := fun ζ => by simp [w273579]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, w165337 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ w165337 D (G a ξ (P M r ζ)) x₀ (v749107 (G a ξ (P M r ζ)) x₀) ∧
      ‖v749107 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e w575353 r1.2.2.le ht).1 j).1, (w305471 hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e w575353 r1.2.2.le ht).1) (fun q hq => w459039 q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 w575353), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => v749107 (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := w441428 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (v156606 w109143 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := w971033 w109143 h₀ (w412269 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have w776711 : ∀ (v : w427199 D.n ℤ) ζ, v667774 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.w746031 ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have w433707 : ∀ {ζ y} (v : w427199 D.n ℤ), w165337 D (G a ξ (P M r ζ)) x₀ y →
      (v667774 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.w746031 (v.map (Int.cast : ℤ → ℂ)) y) := fun v => w374330 _
  have key : ∀ v : w427199 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(w617383 a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, v957874 (w617383 a v) s = 0 → v667774 R (fun e => (v e.1 e.2 : ℂ)) ζ → v667774 R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', v667774 R (fun e => (v e.1 e.2 : ℂ)) p → ‖v957874 (w617383 a v) p‖ ≤ c * T := fun v b => by
    refine ⟨w686792 a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [w776711, v569334 w109143 h₀ hξ hs ζ, ← w776711]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e w575353 r1.2.2.le ht).2.1 (box hM e w575353 r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (v888293 w109143 w.1 ((w433707 v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (v749107 (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((w367924 _ _ (box hM e w575353 r1.2.2.le ht).2.2.2 (w305471 hM e).2 w).1 (hS2 p hp).1),
        (w433707 (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (w331979 M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', v163401 w109143 h₀ hξ w059429
    (Q := fun d ζ => w273579 F (fun i j => if i = j then 1 else 0) ζ ∧ v667774 R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => w962326 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((v156606 w109143 h₀ hξ w' _ x).1 ((v156606 w109143 h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(w367924 _ _ (box hM e' w575353 r1.2.2.le ht).2.2.2 (w305471 hM e').2 w').2 ((hE ζ).1 q.1), (w374330 _ w').1 q.2⟩⟩) hG⟩

omit w109143 h₀ w059429 hM hV w512593 w464246 w894435
theorem v655071 : w549177 := fun h0 _ w109143 w059429 sl w236842 w894435 D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := w236842 D a
  obtain ⟨C, hC⟩ := a.w115587.1.induction_on (p := fun s => w830823 ε (w947202 V) (v949032 V) (w744042 a B s))
    (w830823.v665726 fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.v005054 h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.v005054 k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, w512593, Θ, w464246, m⟩ := w894435 D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := v807956 w109143 (a.w115587.2 hx) w059429 hM hV w512593 w464246 m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.w115587.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end w581521.N.w082629
