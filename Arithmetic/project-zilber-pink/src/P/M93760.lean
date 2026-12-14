import P.M37443

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w234091.w330145
open Matrix Complex Set MvPolynomial w581521.v568754
open w810138 (w478944)
open w810138.F (w373349)
open v805736.w446365 (w844588)
variable {D E : w063846} {κ : Type} [Fintype κ] {M j : ℕ} {θ : w295602 D.n ℝ → κ → ℂ}

theorem w564314 (lo : v568754.w025473) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (w894543 : 3 ∣ M) : ∃ k, w776886 D M (D.w499190 M) k θ := by
  obtain ⟨k, w450000, w338389⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, w894543, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (w338389 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.w729444, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.w344779 x u
  obtain ⟨c, c0, -⟩ := w382937 (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 w894543 B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem w255345 (lv : F.w249175) (m0 : v132643) {P : w494702 E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.w180751 σ z z' w →
    ∃ R : w295602 E.n ℝ → w295602 E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.w202300 σ w M x x') ∧
    ∀ W, w056596 E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : w295602 E.n ℝ → ℂ, ∃ f' ∈ E.w414667, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : w129986 P := fun M σ z z' w m1 w894543 mk W cl => by
  obtain ⟨R, w020667, h⟩ := h M σ z z' w m1 w894543 mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.w202300 σ w M x x' → x' ∈ w059429 (E.w499190 M) (w373349 (P.w202300 σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, w223984, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 w894543 y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact w341202.1 cl.2 δ d _ w223984
  have sub : w373349 (P.w202300 σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨w844588.2 ⟨sub, fun x' u n => ?_⟩, w341202.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := w020667 x' u
    obtain ⟨f, f', f1, f2, w207706, w816711⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((w816711 x x' b).2 v), fun y' v => (w020667 y' (sub v)).elim fun y c =>
      (w816711 y y' c.1).1 (w207706 y (key y y' c.2 (w828154 _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := w020667 _ (w893910 lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem w391106 {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : w478944 (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [w615984 (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem w271859 (h : ∀ i, (fun y => θ y i) ∈ D.w414667) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.w414667 :=
  w755863 (R := w457948 D) fun _ _ => w473002 fun i _ => mul_mem (w605324 _) (h i)

theorem w603763 (lv : F.w249175) (lo : v568754.w025473) (pd : v499387) (lp : w689893) (pm : w508730) (m0 : v132643) (wz : w150221) (wp : w446559) (w169351 : w681343) : w418758 :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (w964141 C) T
  refine ⟨E, e, P, p, hP, w255345 lv m0 fun M σ z z' w m1 w894543 mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := w169351 g D' ρ π s T t M m1 w894543
  have b := (C.base M m1 w894543).1
  obtain ⟨k, B⟩ := w564314 lo b m1 w894543
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 w894543 c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := v424999 lp p
  refine ⟨fun x x' => w478944 (fun i => σ (w228768 e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (w228768 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := w719374 e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', w136914⟩ := (m0 D (w964141 C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (w964141 C).tot M _ _ _ _ m1 w894543 mk' y h1
    obtain ⟨v, d, w321856⟩ := (w136914 M m1 x y).2 m
    obtain ⟨x', ⟨v', d', w605449⟩, s', w906271, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d w321856
    refine ⟨v780494 e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ w906271), _root_.funext fun I => ?_⟩,
      fun N => w283160 e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [w829196, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have w246440 : (M : ℤ) ∣ (w283160 e (v M) (v' M) - w283160 e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [w283160] using w321856 i j, by simp [w283160], by simp [w283160], by simpa [w283160] using w605449 i j]
    have := w246440.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, w207706⟩ := (w844588.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, w271985 (θ := w228768 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.w457948 (w271859 b.w499379 A I.1))
      (p2.w457948 (w271859 (fun i => (B'.w357546.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, w207706,
    fun _ _ => w391106 q σ⟩

end w581521.w234091.w330145
