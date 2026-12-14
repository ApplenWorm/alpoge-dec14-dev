import P.M94574

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}
namespace w702811

open Metric
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (E → F) → E → Prop}
  (congr : ∀ f f' x, L f x → f =ᶠ[𝓝 x] f' → L f' x)
  (w104601 : ∀ f f' x, L f x → L f' x → ∃ f'', (∀ y, L f' y → L f'' y) ∧ f'' =ᶠ[𝓝 x] f)
  (ident : ∀ (U : Set E) f f' x, IsPreconnected U → (∀ y ∈ U, L f y ∧ L f' y) → x ∈ U → f =ᶠ[𝓝 x] f' → ∀ y ∈ U, f =ᶠ[𝓝 y] f')
include congr w104601 ident

theorem v791119 {V G : Set E} {U : E → Set E} (hV : Convex ℝ V) (hU : ∀ y, Convex ℝ (U y))
    {f : E → F} (hf : ∀ x ∈ V, L f x) (h₁ : ∀ y ∈ G, y ∈ U y ∧ ∃ f, ∀ x ∈ U y, L f x)
    (h₂ : ∀ y ∈ G, ∀ᶠ y' in 𝓝 y, y' ∈ G ∧ y' ∈ U y ∧ (U y ∩ U y' ∩ V).Nonempty) :
    ∃ f, ∀ x ∈ G, L f x := by
  have k : ∀ y, ∃ f', y ∈ G → (∀ x ∈ U y, L f' x) ∧ ∀ x ∈ U y ∩ V, f' =ᶠ[𝓝 x] f := fun y => by
    by_cases hy : y ∈ G
    swap
    · exact ⟨f, fun a => (hy a).elim⟩
    obtain ⟨f₁, a⟩ := (h₁ y hy).2
    obtain ⟨w, ⟨b, -⟩, c⟩ := (h₂ y hy).self_of_nhds.2.2
    obtain ⟨f₂, d, e⟩ := w104601 f f₁ w (hf w c) (a w b)
    exact ⟨f₂, fun _ => ⟨fun x hx => d x (a x hx), ident _ _ _ w ((hU y).inter hV).isPreconnected
      (fun x hx => ⟨d x (a x hx.1), hf x hx.2⟩) ⟨b, c⟩ e⟩⟩
  choose u hu using k
  refine ⟨fun y => u y y, fun y hy => congr (u y) _ y ((hu y hy).1 y (h₁ y hy).1) ?_⟩
  filter_upwards [h₂ y hy] with y' ⟨a, b, w, ⟨c, d⟩, e⟩
  exact (ident _ _ _ w ((hU y).inter (hU y')).isPreconnected
    (fun x hx => ⟨(hu y hy).1 x hx.1, (hu y' a).1 x hx.2⟩) ⟨c, d⟩
    (((hu y hy).2 w ⟨c, e⟩).trans ((hu y' a).2 w ⟨d, e⟩).symm) y' ⟨b, (h₁ y' a).1⟩).self_of_nhds

theorem v569708 [ProperSpace E] (ex : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, L f y) : ∃ f, ∀ x, L f x := by
  have k : ∀ ρ : ℝ, 0 ≤ ρ → ∃ f, ∀ x ∈ ball (0 : E) ρ, L f x := fun ρ hρ => by
    choose f hf using ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : E) (ρ + 1))
      (c := fun x => interior {y | L (f x) y}) (fun _ => isOpen_interior)
      fun x _ => Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hf x)⟩
    obtain ⟨ε, ε0, w873955, w636152⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε + ε ≤ δ :=
      ⟨min 1 (δ / 2), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 2)]⟩
    have a : ∀ y : E, ‖y‖ ≤ ρ + 1 → ∃ f, ∀ x ∈ ball y (ε + ε), L f x := fun y hy =>
      (hδ y (mem_closedBall_zero_iff.2 hy)).elim fun i hi =>
        ⟨f i, fun x hx => interior_subset (hi (ball_subset_ball w636152 hx))⟩
    have b : ∀ n : ℕ, (n + 1) * ε ≤ ρ + 1 → ∃ f, ∀ x ∈ ball (0 : E) ((n + 1) * ε), L f x := by
      intro n hn
      induction n with
      | zero =>
        obtain ⟨f, hf⟩ := a 0 (by simp; linarith)
        exact ⟨f, fun x hx => hf x (ball_subset_ball (by simp [ε0.le]) hx)⟩
      | succ n ih =>
        push_cast at hn ⊢
        obtain ⟨f, hf⟩ := ih (by linarith)
        refine v791119 congr w104601 ident (convex_ball _ _) (fun y => convex_ball y (ε + ε)) hf
          (fun y hy => ⟨mem_ball_self (by positivity), a y ((mem_ball_zero_iff.1 hy).le.trans hn)⟩)
          fun y hy => ?_
        obtain ⟨w, c, d⟩ := exists_dist_lt_lt (x := y) (z := 0) ε0
          (by positivity : 0 < (n + 1 : ℝ) * ε) (by rwa [← add_one_mul])
        filter_upwards [isOpen_ball.mem_nhds hy, ball_mem_nhds y ε0] with y' e e'
        refine ⟨e, ball_subset_ball (by linarith) e', w, ⟨mem_ball'.2 (by linarith), ?_⟩, d⟩
        exact mem_ball'.2 ((dist_triangle _ y _).trans_lt (add_lt_add e' c))
    have c := Nat.floor_le (div_nonneg hρ ε0.le)
    have d := Nat.lt_floor_add_one (ρ / ε)
    rw [le_div_iff₀ ε0] at c
    rw [div_lt_iff₀ ε0] at d
    obtain ⟨f, hf⟩ := b ⌊ρ / ε⌋₊ (by linarith)
    exact ⟨f, fun x hx => hf x (ball_subset_ball d.le hx)⟩
  obtain ⟨f, hf⟩ := k 1 zero_le_one
  obtain ⟨f', h'⟩ := v791119 congr w104601 ident (G := Set.univ) (convex_ball _ _)
    (fun y => convex_ball 0 (‖y‖ + 1)) hf (fun y _ => ⟨by simp, k _ (by positivity)⟩) fun y _ => by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball 0 (‖y‖ + 1) by simp)] with y' e
      exact ⟨trivial, e, 0, ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩,
        mem_ball_self one_pos⟩
  exact ⟨f', fun x => h' x trivial⟩

end

variable {φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ} {f f' : (Fin g → ℂ) → I → ℂ}
  {x : Fin g → ℂ}

variable (R φ H) in
def Loc (f : (Fin g → ℂ) → I → ℂ) (x : Fin g → ℂ) : Prop :=
  ∃ W q, ∃ c : (Fin g → ℂ) → ℂ, R W q ∧ ∀ᶠ z in 𝓝 x, z ∈ W ∧ DifferentiableAt ℂ c z ∧ c z ≠ 0 ∧
    f z = c z • q z ∧ ‖f z‖ * Real.exp (φ W q z) = Real.exp (Real.pi / 2 * (v229546 H z z).re) * ‖q z‖

theorem Loc.ev (a : Loc R H φ f x) : ∀ᶠ y in 𝓝 x, Loc R H φ f y := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact b.eventually_nhds.mono fun y d => ⟨W, q, c, a, d⟩

theorem Loc.v164908 (h : w111766 Λ R) (a : Loc R H φ f x) : ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact (((h.w499379 W q a).2.2 x b.self_of_nhds.1).and_eventually b).mono fun y d =>
    d.2.2.2.2.1 ▸ smul_ne_zero d.2.2.2.1 d.1

theorem Loc.smul (a : Loc R H φ f x) {u : ℂ} (hu : ‖u‖ = 1) : Loc R H φ (u • f) x := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact ⟨W, q, fun z => u * c z, a, b.mono fun z d => ⟨d.1, d.2.1.const_mul u,
    mul_ne_zero (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)) d.2.2.1,
    by rw [Pi.smul_apply, d.2.2.2.1, smul_smul], by
      rw [Pi.smul_apply, norm_smul, hu, one_mul, d.2.2.2.2]⟩⟩

theorem Loc.v387518 (h : w111766 Λ R) (m : w555373 Λ R φ) (a : Loc R H φ f x) (a' : Loc R H φ f' x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u • f =ᶠ[𝓝 x] f' := by
  have e := a.ev
  obtain ⟨W, q, c, a, b⟩ := a
  obtain ⟨W', q', c', a', b'⟩ := a'
  obtain ⟨d, d₁, d₂⟩ := h.rel W q W' q' a a'
  have k : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun z => c' z * d z / c z) z ∧
      f' z = (c' z * d z / c z) • f z ∧ ‖f' z‖ = ‖f z‖ := by
    filter_upwards [b, b'] with z ⟨p₁, p₂, p₃, p₄, p₅⟩ ⟨r₁, r₂, r₃, r₄, r₅⟩
    refine ⟨(r₂.mul (d₁.differentiableAt
      (((h.w499379 W q a).1.inter (h.w499379 W' q' a').1).mem_nhds ⟨p₁, r₁⟩))).mul (p₂.inv p₃), by
      rw [p₄, r₄, d₂ z ⟨p₁, r₁⟩, smul_smul, smul_smul, div_mul_cancel₀ _ p₃], ?_⟩
    have := m.rel W q W' q' a a' 0 (zero_mem _) z p₁ (by rwa [add_zero])
    rw [add_zero] at this
    refine mul_right_cancel₀ (mul_pos (Real.exp_pos (φ W q z)) (Real.exp_pos (φ W' q' z))).ne' ?_
    linear_combination Real.exp (φ W q z) * r₅ - Real.exp (φ W' q' z) * p₅ +
      Real.exp (Real.pi / 2 * (v229546 H z z).re) * this
  have n : ∀ᶠ z in 𝓝 x, ‖c' z * d z / c z‖ = 1 := by
    filter_upwards [k.eventually_nhds, e] with z p₁ p₂
    refine tendsto_nhds_unique_of_frequently_eq p₁.self_of_nhds.1.continuousAt.norm
      tendsto_const_nhds (((p₂.v164908 h).and_eventually p₁).mono fun y r => ?_)
    have := r.2.2.2
    rwa [r.2.2.1, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 r.1)] at this
  refine ⟨_, n.self_of_nhds, ?_⟩
  filter_upwards [k, Complex.eventually_eq_of_isLocalMax_norm (k.mono fun _ p => p.1)
    (n.mono fun z p => (p.trans n.self_of_nhds.symm).le)] with z p₁ p₂
  rw [p₁.2.1, p₂, Pi.smul_apply]

theorem v867707 (h : w111766 Λ R) (m : w555373 Λ R φ) (U : Set (Fin g → ℂ)) (f f' x) (hU : IsPreconnected U)
    (a : ∀ y ∈ U, Loc R H φ f y ∧ Loc R H φ f' y) (hx : x ∈ U) (e : f =ᶠ[𝓝 x] f') :
    ∀ y ∈ U, f =ᶠ[𝓝 y] f' := by
  refine hU.subset_of_closure_inter_subset (u := {y | f =ᶠ[𝓝 y] f'})
    (isOpen_iff_mem_nhds.2 fun y b => b.eventually_nhds) ⟨x, hx, e⟩ fun y ⟨b, c⟩ => ?_
  obtain ⟨u, -, d⟩ := (a y c).1.v387518 h m (a y c).2
  obtain ⟨z, p₁, p₂, p₃⟩ := ((mem_closure_iff_frequently.1 b).and_eventually
    (d.eventually_nhds.and (a y c).1.ev)).exists
  obtain ⟨w, r₁, r₂, r₃⟩ := ((p₃.v164908 h).and_eventually (Filter.Eventually.and p₁ p₂)).exists
  obtain rfl : u = 1 := smul_left_injective ℂ r₁ (by simpa using r₃.trans r₂.symm)
  simpa using d

omit [Fintype I] in
theorem w534684 (h : H.IsHermitian) (z l : Fin g → ℂ) :
    (v229546 H (z + l) (z + l)).re = (v229546 H z z).re + 2 * (v229546 H z l + v229546 H l l / 2).re := by
  have : v229546 H l z = star (v229546 H z l) := by
    rw [v229546, v229546, star_dotProduct, star_mulVec, h.eq, dotProduct_mulVec]
  have e : v229546 H (z + l) (z + l) = v229546 H z z + v229546 H z l + v229546 H l z + v229546 H l l := by
    simp only [v229546, star_add, mulVec_add, add_dotProduct, dotProduct_add]
    ring
  rw [e, this]
  simp
  ring

end w702811

open w702811 in
theorem w111766.v384309 (h : w111766 Λ R) (k : v885827 Λ) : ∃ H ϑ, w292459 Λ H ϑ ∧ ∀ W q, R W q →
    ∀ z ∈ W, ∃ c : ℂ, c ≠ 0 ∧ ϑ z = c • q z := by
  obtain ⟨φ, H, m, hH, fl⟩ := h.flat k
  obtain ⟨ϑ, w370961⟩ := v569708 (L := Loc R H φ)
    (fun f f' x ⟨W, q, c, a, b⟩ e => ⟨W, q, c, a, (b.and e).mono fun z d => d.2 ▸ d.1⟩)
    (fun f f' x a a' => (a'.v387518 h m a).elim fun u b => ⟨_, fun y d => d.smul b.1, b.2⟩)
    (v867707 h m) fun x => by
      obtain ⟨W, q, a, b⟩ := h.ex x
      obtain ⟨f, hf⟩ := fl W q b x a
      refine ⟨fun z => Complex.exp (-f z) • q z, Loc.ev ⟨W, q, fun z => Complex.exp (-f z), b, ?_⟩⟩
      filter_upwards [hf, (h.w499379 W q b).1.mem_nhds a] with z c d
      refine ⟨d, c.1.neg.cexp, Complex.exp_ne_zero _, rfl, ?_⟩
      rw [norm_smul, Complex.norm_exp, c.2, mul_right_comm, ← Real.exp_add]
      simp
  refine ⟨H, ϑ, ⟨hH, fun x => ?_, fun l hl => ?_⟩, fun W q a z hz => ?_⟩
  · obtain ⟨W, q, c, a, b⟩ := w370961 x
    obtain ⟨d, e, -⟩ := h.w499379 W q a
    exact (b.self_of_nhds.2.1.smul (e.differentiableAt (d.mem_nhds b.self_of_nhds.1))).congr_of_eventuallyEq
      (b.mono fun z p => p.2.2.2.1)
  · have a : ∀ x, Loc R H φ (fun z => Complex.exp (-(Real.pi * (v229546 H z l + v229546 H l l / 2))) •
        ϑ (z + l)) x := fun x => by
      obtain ⟨W, q, c, a, b⟩ := w370961 (x + l)
      refine ⟨_, _, fun z => Complex.exp (-(Real.pi * (v229546 H z l + v229546 H l l / 2))) * c (z + l),
        h.w443008 l hl W q a, ?_⟩
      filter_upwards [(continuous_add_const l).continuousAt.tendsto.eventually b]
        with z ⟨p₁, p₂, p₃, p₄, p₅⟩
      refine ⟨p₁, DifferentiableAt.mul (by
        simp only [v229546, dotProduct, mulVec]
        fun_prop) (p₂.comp z (differentiableAt_id.add_const l)),
        mul_ne_zero (Complex.exp_ne_zero _) p₃, by rw [p₄, smul_smul], ?_⟩
      have := m.rel _ _ W q (h.w443008 l hl W q a) a l hl z p₁ p₁
      rw [w534684 hH, mul_add, Real.exp_add] at p₅
      rw [norm_smul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Real.exp_neg]
      by_cases e : ‖q (z + l)‖ = 0
      · rw [p₄, norm_smul, e]
        simp
      rw [mul_right_cancel₀ e this, mul_assoc, p₅, show Real.pi / 2 * (2 * (v229546 H z l + v229546 H l l / 2).re) =
        Real.pi * (v229546 H z l + v229546 H l l / 2).re by ring]
      field_simp
    obtain ⟨u, b, c⟩ := (w370961 0).v387518 h m (a 0)
    refine ⟨u, b, fun z => ?_⟩
    have := (v867707 h m Set.univ _ _ 0 isPreconnected_univ (fun y _ => ⟨(w370961 y).smul b, a y⟩) trivial c
      z trivial).self_of_nhds
    rw [mul_comm, mul_smul, ← Pi.smul_apply u ϑ z, this, smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  · obtain ⟨W', q', c, a', b⟩ := w370961 z
    obtain ⟨p₁, -, p₃, p₄, -⟩ := b.self_of_nhds
    obtain ⟨d, -, d₂⟩ := h.rel W q W' q' a a'
    obtain ⟨d', -, d₃⟩ := h.rel W' q' W q a' a
    by_cases e : q' z = 0
    · exact ⟨1, one_ne_zero, by simp [p₄, d₃ z ⟨p₁, hz⟩, e]⟩
    · exact ⟨c z * d z, mul_ne_zero p₃ (left_ne_zero_of_smul (d₂ z ⟨hz, p₁⟩ ▸ e)), by
        rw [p₄, d₂ z ⟨hz, p₁⟩, smul_smul]⟩

end w239205.T
