import P.M73138
import P.M33038
import P.M06464
import P.M19108

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z.v921748
open w581521 w581521.Z w581521.Z.v921748 Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H w581521.Z.v080436
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.w964983 (w379299 v376252 w731612)
variable {s : ℕ} {w : w779472 s} {D : w063846} {c : w122178 D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → w427199 D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : w295602 D.n ℝ} {W : Set (w295602 D.n ℝ)}
lemma w091031 (w457948 : v783488.v824674) (cn : w731612) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : w779472 s → Fin s → w779472 s) (h : w779472 s → ℂ) (f : v327689 s i → w779472 s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → v778588 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (v327689 s i) * v778588 (w739279 s) f p)
    (tb : ∀ y ∈ W, ∃ t, w379299 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, v579169 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖v778588 A (w581994 c g P σ z) w‖ ^ 2 ≤ C * v376252 D y * x ^ e)
    (hj : ∀ t, w379299 D t → ∃ (α : w427199 D.n ℚ) (i₀ : κ), w802580 D q α ∧ (∀ j, ‖v343061 θ i₀ (v481252 D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : w779472 s → Fin s → w779472 s) (v : w779472 s → w779472 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, v579169 A i (fun w' => v343061 θ i₀ (v481252 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, v579169 A i (fun w' => v w' j - c.cd p j) w x') ∧
          w987572 D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    w976467 θ i c₁ W (w857780 θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * w284578 θ 𝒯 k (1 + 2 * T.card) y * v376252 D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, w779923, -⟩ := (cn D).2.2.2.2
  have w628987 := w384949.w628987
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x w435247 x1 w555825 j => ?_⟩
  obtain ⟨x', w870831, w359243, w236842⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x w435247 ((w628987 D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (w555825 j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (w929834 h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w w435247 analyticAt_const (w036606 (g := g) (P := P) (σ := σ) w457948 cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (w929834 h))) T.card
  have := v578396 (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * v343061 θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [v343061, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq w856118.w578830.symm))
    (w779923 _ (w929834 h)).1.le (w779923 _ (w929834 h)).2.1 w856118.w973630 (zero_le_one.trans x1) (zero_le_one.trans w870831)
    (tb z w A x' a w435247 (c.bij.1 _ h).2.symm v w870831 w359243) w236842
  refine (Eq.trans_le ?_ this).trans_eq (by unfold w284578; change _ * (w987572 D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show v778588 A (w581994 c g P σ z) w = _ from e1, w857780, mul_pow, ← pow_mul]
  congr 1; ring

lemma w512453 {F : (w779472 s → w779472 c.N) → w779472 s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : w295602 D.n ℝ → ℝ} (K : w976467 θ i c₁ W F q m e Ψ) {ν : w295602 D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    w976467 θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, w236842⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x w435247 x1 w555825 l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (w929834 o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [v343061, n, div_zero, mul_zero, norm_zero]; positivity
  have w747348 := mul_le_mul_of_nonneg_right (w236842 A x w435247 x1 w555825 c₁) (norm_nonneg (ν (c.pt (z w))))
  have w583709 := mul_le_mul_of_nonneg_right (w236842 A x w435247 x1 w555825 l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at w747348 w583709
  rw [v343061, div_self n, mul_one] at w747348
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (w747348.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) w583709
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma v708981 (pow : w896348) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (w586492 : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (w592866 : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have w236842 : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (w586492 γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (w586492 1)).trans_le (le_ciSup w236842 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (w586492 γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup w236842 γ).trans (by linarith)) (w586492 _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 w592866.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, w271445, w630743, w367541⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (w586492 _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w271445.ne'
  exact ⟨δ, j, w630743, w367541⟩
variable {C : D.v410370}
lemma w353001 (cn : w731612) (w467719 : w066017) (w357546 : ∀ i, D.w387038 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.w499190 3 → ℝ} (w592866 : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.w499190 3, v376252 D (v089970 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, w286255 D (fun y => C₀ * w284578 (C.θ 3) (C.𝒯 3) k n y * v376252 D y ^ e) e u := by
  obtain ⟨C₁, h⟩ := w467719 D _ _ _ k (w462446 C) w357546 (e + n)
  have w586492 : ∀ y, 0 ≤ v376252 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((w586492 _).trans (hu _ w964983.P.w350410 γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (w696701 n)) (w586492 y), w592866.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have w802905 := w964983.P.v207317 (v089970 δ y)
  have w538570 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k := le_add_of_nonneg_right (by unfold w964983.v376252; positivity)
  have w747348 : w284578 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖v089970 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [w284578, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ w802905 (e.le_add_right n)) (pow_le_pow_right₀ w538570 (n.le_add_left e))
      (by positivity) (by positivity)) w856118.w973630
  have w583709 := (le_mul_of_one_le_right (w696701 n) (one_le_pow₀ w802905)).trans w747348
  simp only [fun γ : D.w499190 3 => w558173 cn (w462446 C) w357546 γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left w583709 C0) (hu y m γ) (w586492 _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.w499190 3)⁻¹, fun γ => ?_⟩
  have := hu _ (w308752 d m) (γ * (⟨δ, d⟩ : D.w499190 3)⁻¹)
  rw [← w964983.P.w963817, show (γ * (⟨δ, d⟩ : D.w499190 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (w696701 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w747348 C0) (u0 _)

lemma w146871 {Ψ : w295602 D.n ℝ → ℝ} {e : ℕ} {u : D.w499190 3 → ℝ} (J : w286255 D Ψ e u) (δ : D.w499190 3) {V : ℝ} (v : 0 ≤ V) :
    (w286255 D (fun y => V * Ψ (v089970 δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (v089970 δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← w964983.P.w963817]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (w779472 s → w779472 c.N) → w779472 s → ℂ} {Ψ : w295602 D.n ℝ → ℝ}
  {u : D.w499190 3 → ℝ} {p : w295602 D.n ℝ} {U : w508236 D.n} (K : w976467 (C.θ 3) i c₁ (D.v460018 U p) F q m e' Ψ) (J : w286255 D Ψ e u)
  (L : w816164 M 𝒜) (w160042 : 𝒜 0 = 1) (w511153 : ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L w160042 w511153 p1
lemma w258717 {R : ℕ} (hR : m + i + e' ≤ R) (w620623 : w496632) (w499190 : w681056) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, w931005 c (C.θ 3) c₁ p I z →
      ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ z) (v343061 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    w013483 R (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (v576272 L C).model.w344779 p hp
  obtain ⟨Ξ, w943557⟩ : ∃ Ξ : (w779472 s → _) → w779472 s → ℂ, ∀ β w z, w925012 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ z) w :=
    ⟨fun β w => ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ (Classical.epsilon fun z => w925012 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.v584265 L w620623 (Classical.epsilon_spec (p := fun z => w925012 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        w274876 f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (w499190 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L w620623 w499190 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (w943557 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (w943557 β w z l).symm, ?_, fun A x w435247 x1 w555825 j => ?_⟩
    · obtain ⟨v, w743629, w573381⟩ := w910573 K J L w160042 w511153 p1 h l
      obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (w573381.and l)
      exact (w213369 w575353 w743629 (fun γ => w718126 f2 fun w' k => ⟨w073334 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (w533329 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (w943557 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (w929834 l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.w499190 M => (⟨γ, w912113 (v395425 L) γ.2⟩ : D.w499190 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [w943557 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (v983668 K J.1 L w160042 w511153 l w435247 x1 w555825 j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, w912113 (v395425 L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := w451891 (c := c) w620623 w499190 L w160042 hp p0 h e
  rw [w943557 β _ z l, e1]
  exact nz z b

end
end w399838.Z.v921748
