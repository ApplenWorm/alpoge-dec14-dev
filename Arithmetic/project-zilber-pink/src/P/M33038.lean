import P.M56542

set_option autoImplicit false
noncomputable section
namespace w581521.Z.v921748
open Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H w581521.Z.v080436
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.w964983 (w379299 v376252 w731612)
variable {s : ℕ} {w : w779472 s} {D : w063846} {c : w122178 D} {C : D.v410370} {k : ℕ}

variable (D) in
def w286255 (Ψ : w295602 D.n ℝ → ℝ) (e : ℕ) (u : D.w499190 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.w499190 3, Ψ (v089970 γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.w499190 3, ∀ γ : D.w499190 3, Ψ (v089970 γ.1 y) ≤ u (γ * δ)
lemma w353001 (cn : w731612) (mult : w795207) (w467719 : w066017) (w357546 : ∀ i, D.w387038 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, w286255 D (fun y => C₀ * w284578 (C.θ 3) (C.𝒯 3) k n y * v376252 D y ^ e) e u := by
  obtain ⟨e, u, w592866, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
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

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : w779472 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (w779472 s → w779472 c.N) → w779472 s → ℂ} {Ψ : w295602 D.n ℝ → ℝ}
  {u : D.w499190 3 → ℝ} {p : w295602 D.n ℝ} {U : w508236 D.n} {z : w779472 s → w779472 c.N} (K : w976467 (C.θ 3) i c₁ (D.v460018 U p) F q m e' Ψ) (J : w286255 D Ψ e u)
  (L : w816164 M 𝒜) (w160042 : 𝒜 0 = 1) (w511153 : ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L w160042 w511153 p1
lemma w910573 (h : w380327 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : w925012 c z 𝒜 c₀ β w) :
    ∃ v : D.w499190 M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.w499190 M, ‖w780666 c (D.v460018 U p) F (w678249 c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, w555825⟩ := w727048 h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have w592866 : Summable fun γ : D.w499190 M => u ⟨γ, w912113 (v395425 L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.w499190 M => (⟨γ, w912113 (v395425 L) γ.2⟩ : D.w499190 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have w236842 : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.w464246.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (w592866.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [w555825, l.eventually_nhds, h.2, w236842] with w' w555825 l y r γ
  have := v983668 K J.1 L w160042 w511153 l (A := w739279 s) analyticAt_const x1 (fun j _ => w555825 j) c₁ γ.2
  have o := w621369 y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show v066965 C M 𝒜 c₀ p _ = _ from congrFun (w313224 w160042 c₁ p) c₁, v343061, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (w739279 s w') = 1 from Matrix.ext fun a b => by simp [w739279, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (w929834 l.self_of_nhds.2.1)).1 ⟨γ, w912113 (v395425 L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma w258717 (w620623 : w496632) (w499190 : w681056) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, w931005 c (C.θ 3) c₁ p I z →
      ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ z) (v343061 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    w242878 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (v576272 L C).model.w344779 p hp
  obtain ⟨Ξ, w943557⟩ : ∃ Ξ : (w779472 s → _) → w779472 s → ℂ, ∀ β w z, w925012 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ z) w :=
    ⟨fun β w => ∑' γ : D.w499190 M, w780666 c (D.v460018 U p) F (w678249 c γ (Classical.epsilon fun z => w925012 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.v584265 L w620623 (Classical.epsilon_spec (p := fun z => w925012 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        w274876 f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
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

omit K J L w160042 w511153 p1
theorem w628929 : w061503 := by
  intro w223540 w649753 sec w589918 w457948 cn _ _ _ mult w628987 tb w467719 w636601 w620623 w511271 w706403 w499190 D C p hp c₁ p1
  obtain ⟨c, -⟩ := w589918 D
  obtain ⟨k, -, hk⟩ := (w462446 C).full
  have w357546 : ∀ i, D.w387038 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := w205055 (v343061 (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → w427199 D.n ℚ}, w816164 M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      w328365 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, w380327 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (v343061 (C.θ 3) c₁ p ∘ I) ∧ w925012 c z 𝒜 c₀ β (v343061 (C.θ 3) c₁ p ∘ I) ∧ w931005 c (C.θ 3) c₁ p I z := fun {M a 𝒜} L w160042 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((v576272 L C).model.ne p hp)
    have b : w328365 (v066965 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [w328365, show (v066965 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (w313224 w160042 c₁ p)]
      exact ⟨bas.1, fun j => ((w499190 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, w085608, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ w748587 w085608
    obtain ⟨e, z, l, r⟩ := w451891 (c := c) w620623 w499190 L w160042 hp p0 h (v.self_of_nhds w748587).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := w706403 D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, w059037⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have w622489 : z (v343061 (C.θ 3) c₁ p ∘ I) ∈ c.Ω := w059037.2.1 ▸ v1
  obtain ⟨U, w831843, w505221, den⟩ := w511271 D 3 _ _ _ three_pos dvd_rfl (w462446 C) c s _ I z c₁ p hp bas w059037.1 w059037.2.1 p1 w059037.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p w831843
  obtain ⟨i, ρ', σ, P, w579066⟩ := w649753 s c.N ρ (fun a w => D.w825404 (g a) (c.pt (z w))) z _
    (fun a => w717994 w457948 (w964983.P.w006277 cn _) w059037.1 w622489) w059037.1 (w423373 w457948 (w462446 C) hp p1 w059037) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (w462446 C).model.w344779 p hp
  obtain ⟨e, hj⟩ := w353001 cn mult w467719 w357546
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := w091031 (c₁ := c₁) w223540 w457948 cn w628987 w636601 (w462446 C) w357546 hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, w160042, L, w511153⟩ := w706403 D q q0
  have f1 := w833121 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have w118672 := fun z' (b : w931005 c (C.θ 3) c₁ p I z') γ => w308007 (W := D.v460018 U p) f1
    ((w850824 sec w620623 (w462446 C) hp p1 bas w059037 b).fun_comp fun v => c.cd (v089970 γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := v440542 (a := fun γ => w780666 c (D.v460018 U p) (w857780 (C.θ 3) g P σ T c₁ n) (w678249 c γ z) (v343061 (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) w160042
    obtain ⟨v, w743629, w573381⟩ := w910573 K J (L _ m0 dvd_rfl) w160042 w511153 p1 h l
    exact w743629.of_norm_bounded fun γ => (congrArg norm (w118672 z' b γ).symm).trans_le (w573381.self_of_nhds γ)) (by
    rw [w308007 (z := w678249 c 1 z) (z' := z) f1 ((w059037.1.continuousAt.eventually (c.op.1.mem_nhds w622489)).mono fun w h =>
      (congrArg c.cd (w964983.P.v834731 _)).trans (c.bij.1 _ h).2), w780666, if_pos w505221, w857780, w059037.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n w579066))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) w160042
  exact ⟨M, a, s, 𝒜, c₀, I, w160042, L M M0 d, p0, b, w258717 K J (L M M0 d) w160042 w511153 p1 w620623 w499190 hp p0 f1 (w923878 w457948 cn (w462446 C) n)
    fun z' b' => (tsum_congr fun γ : D.w499190 M => w118672 z' b' γ).trans_ne nz⟩

end w581521.Z.v921748
