import P.M78096
import P.M26085
import P.M12715
import P.M88707
set_option autoImplicit false
noncomputable section

namespace w581521.Z.w856118
open Matrix Complex Filter Topology Metric w581521.H
open w581521.w964983 (w731612 v376252 v930430)
open w581521.w964983.P (w963817 v834731 w893910 w733844)
open w810138 (ex w478944)
variable {D : w063846} {κ : Type} [Fintype κ] {𝒯 : Finset (Finset κ)} {u u' : κ → ℂ} {θ : w295602 D.n ℝ → κ → ℂ}

def w644468 (𝒯 : Finset (Finset κ)) (u : κ → ℂ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖u i‖ / ‖u‖
theorem w108293 (h : w478944 u u') : w644468 𝒯 u' = w644468 𝒯 u := by
  obtain ⟨s, s0, rfl⟩ := h
  simp only [w644468, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
theorem w578830 : w644468 𝒯 u = ∑ T ∈ 𝒯, ‖∏ i ∈ T, u i‖ / ‖u‖ ^ T.card := by
  simp only [w644468, Finset.prod_div_distrib, Finset.prod_const, norm_prod]
theorem w973630 : 0 ≤ w644468 𝒯 u := by unfold w644468; positivity
theorem w345525 : w644468 𝒯 u ≤ 𝒯.card := (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => (Finset.prod_le_prod₀
  (fun _ _ => by positivity) fun i _ => div_le_one_of_le₀ (norm_le_pi_norm u i) (norm_nonneg _)).trans_eq
    Finset.prod_const_one).trans_eq (nsmul_one _)
theorem w897001 (h : ∀ i, (fun y => θ y i) ∈ D.w414667) :
    ∃ (B : ℝ) (e : ℕ), 1 ≤ B ∧ ∀ y ∈ D.X, ‖θ y‖ ≤ B * (1 + ‖y‖) ^ e := by
  choose C c h using fun i => (h i).2
  exact ⟨1 + ∑ i, |C i|, ∑ i, c i, le_add_of_nonneg_right (by positivity), fun y hy =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h i y hy).trans (mul_le_mul (((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ (w964983.P.v207317 y) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))⟩
theorem w330328 {s C B y : ℝ} {e : ℕ} (h : Real.exp (-(C * (1 + y))) ≤ B * (1 + y) ^ e * s) (s0 : 0 ≤ s) (w858269 : 0 ≤ B)
    (w253539 : 0 ≤ y) : Real.exp (-((C + e + B) * (1 + y))) ≤ s := by
  refine fin (u := C * (1 + y) + e * y) ?_ s0 w858269 w253539 (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  rw [neg_add, Real.exp_add, Real.exp_neg (e * y), mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (Real.add_one_le_exp y)) e) w858269) s0)
theorem w855738 {C : ℝ} (C0 : 0 < C) (n : ℕ) : ∃ P : ℝ, ∀ x : ℝ, 0 ≤ x → Real.exp (-(x / C)) * (1 + x) ^ n ≤ P := by
  refine ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun x x0 => ?_⟩
  have := Real.pow_div_factorial_le_exp ((1 + x) / C) (by positivity) n
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact this.trans_eq (by ring)
theorem w786441 {a : D.w498032} {y : w295602 D.n ℝ} (h : y ∈ a.set) : y ∈ D.X := let ⟨_, _, _, _, t⟩ := h; t.1
theorem v905798 {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ := (((L.w229411 D M).1 γ).1 h).1

theorem w665068 (a : D.w498032) {Θ : (Fin a.m → ℂ) × w295602 D.n ℂ → κ → ℂ} (h : a.Ext 3 θ 𝒯 Θ)
    (ne : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ C : ℝ, ∀ y ∈ a.set, ∃ s : ℝ, 0 ≤ s ∧ w644468 𝒯 (θ y) ≤ C * Real.exp (-s) ∧ ‖y‖ ≤ C * (1 + s) := by
  obtain ⟨w464246, z, η, w512593, par⟩ := h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.w115587.1.image_of_continuousOn
    (((L.w172982 D).1 _ (mem_connectedComponentIn D.mem)).1.mono a.w115587.2))
  obtain ⟨ε, ε0, hε⟩ := cS.exists_forall_le' w464246.continuousOn.norm fun p hp => norm_pos_iff.2 (ne p hp)
  choose K hK using fun T : Finset κ => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS
    (f := fun p => ∏ i ∈ T, Θ p i) fun p hp =>
      let ⟨K, t, ht, l⟩ := (Finset.analyticAt_fun_prod T fun i _ =>
        analyticAt_pi_iff.1 (w464246 p hp) i).contDiffAt.exists_lipschitzOnWith
      ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨A, w160042, hA⟩ := v042171 a
  have K0 : 0 ≤ ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card := by positivity
  have c0 : (0 : ℝ) ≤ 𝒯.card := Nat.cast_nonneg _
  refine ⟨A + 𝒯.card + ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  refine ⟨‖t‖, norm_nonneg _, ?_, (hA t t0 x hx y tr).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  rcases isEmpty_or_nonempty (Fin a.m) with _ | _
  · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
    exact w345525.trans (by linarith)
  obtain ⟨j, hj⟩ := Finite.exists_max t
  rw [w108293 ((par x hx).self_of_nhdsWithin (a.w115587.2 hx) _ y (fun j => (neg_lt_zero.2 w512593).trans_le
    (by simpa using t0 j)) tr), w578830]
  have w087246 : ∀ j, ‖ex (I * t j / (2 * (3 : ℕ)))‖ ≤ Real.exp (-t j) := fun j => (w092495 3 _).trans_le (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)
    push_cast
    linarith))
  have w105579 := (w087246 j).trans (Real.exp_le_exp.2 (neg_le_neg ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i =>
    (Real.norm_of_nonneg (t0 i)).trans_le (hj i))))
  replace w087246 := fun j => (w087246 j).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))
  generalize hq : (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q
  simp only [congrFun hq] at w087246 w105579
  have m : (q, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 w087246), x, hx, rfl⟩
  have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simpa only [Function.update_of_ne n] using w087246 i]), x, hx, rfl⟩
  have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
    rcases eq_or_ne i j with rfl | n
    exacts [by simp, by simp [Function.update_of_ne n]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have := (hK T).dist_le_mul _ m _ m'
  rw [z _ m' T hT ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (d.trans w105579) (K T).2)) (pow_pos ε0 _)
    (pow_le_pow_left₀ ε0.le (hε _ m) _)

open MvPolynomial in
theorem w143007 : w850591 := by
  intro lo sys D κ _ θ 𝒯 b c
  obtain ⟨k, -, full⟩ := b.full
  obtain ⟨C₁, h₁⟩ := lo D 3 𝒯 (fun T => k * T.1.card) (fun T y => ∏ i ∈ T.1, θ y i) c three_pos
    (fun T => (full _ _).2 ⟨∏ i ∈ T.1, X i, by
      simpa using IsHomogeneous.prod T.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i, fun y _ => by simp⟩)
    fun y hy => let ⟨T, a, n⟩ := b.model.w344779 y hy; ⟨⟨T, a⟩, n⟩
  obtain ⟨B, e, w971503, hB⟩ := w897001 b.w499379
  obtain ⟨𝒞, w379032, w511153, ext⟩ := b.low
  choose! C hC using fun a ha => (ext a ha).elim fun _ h => w665068 a h.1 h.2
  obtain ⟨C₂, h₂⟩ := (w379032.image C).bddAbove
  obtain ⟨C₃, h₃⟩ := sys D c
  obtain ⟨E, w465394, e1, e2, w694113⟩ : ∃ E : ℝ, 0 < E ∧ C₁ + (e * Fintype.card κ : ℕ) + B ^ Fintype.card κ ≤ E ∧
      |C₃| * (1 + |C₂|) ≤ E ∧ |C₂| * Real.exp 1 ≤ E := ⟨max 1 (max _ (max _ _)), lt_max_of_lt_left one_pos,
    le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨E, w465394, fun y hy => ⟨(Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e1 (by positivity)))).trans
    (w330328 (s := w644468 𝒯 (θ y)) ((h₁ y hy).trans ?_) w973630 (by positivity) (norm_nonneg y)), ?_⟩⟩
  · rw [Finset.sum_coe_sort 𝒯 fun T => ‖∏ i ∈ T, θ y i‖, w578830, Finset.mul_sum, pow_mul, ← mul_pow]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← mul_div_assoc, le_div_iff₀' (pow_pos (norm_pos_iff.2 (b.model.ne y (w786441 hy))) _)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (hB y (w786441 hy)) _).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ (w964983.P.v207317 y))) T.card_le_univ)) (norm_nonneg _)
  obtain ⟨γ, g, a, ha, m⟩ := w511153 y (w786441 hy)
  obtain ⟨s, s0, s1, s2⟩ := hC a ha _ m
  have l := (h₂ ⟨a, ha, rfl⟩).trans (le_abs_self C₂)
  have := h₃ _ (w786441 m) γ⁻¹ (v905798 (inv_mem g))
  rw [← w963817, inv_mul_cancel, v834731] at this
  have w079641 : ‖y‖ / E ≤ 1 + s := (div_le_iff₀' w465394).2 ((this hy).trans ((mul_le_mul (le_abs_self C₃)
    (show _ ≤ (1 + |C₂|) * (1 + s) by nlinarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1 + s)])
      (by positivity) (abs_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right e2 (by positivity)))))
  rw [w108293 ((b.sep y (w786441 hy) _ (w786441 m)).2 ⟨γ, g, rfl⟩)] at s1
  refine s1.trans ((mul_le_mul l (Real.exp_le_exp.2 (show -s ≤ 1 + -(‖y‖ / E) by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)).trans ?_)
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right w694113 (Real.exp_pos _).le

theorem w367788 {M k : ℕ} (w357546 : ∀ i, D.w387038 M k fun y => θ y i) {γ : w473129 D.n} (g : γ ∈ D.w499190 M) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    θ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • θ y := funext fun i => (w357546 i).2 γ g y hy

theorem w010973 (w526082 : w790329) (cn : w731612) : w066017 := by
  intro D κ _ θ 𝒯 k b w357546 c
  obtain ⟨B, e, w971503, hB⟩ := w897001 b.w499379
  obtain ⟨𝒞, w379032, w511153, -⟩ := b.low
  obtain ⟨_, _, w779923, -⟩ := (cn D).2.2.2.2
  choose C C0 hC using w526082 D κ θ 𝒯 b
  choose P hP using fun a => w855738 (C0 a) ((1 + e * 2) * c)
  obtain ⟨E, hE⟩ := (w379032.image fun a => C a * (2 * B ^ 2) ^ c * P a).bddAbove
  refine ⟨E, fun y hy => ?_⟩
  obtain ⟨γ, g, a, ha, m⟩ := w511153 y hy
  refine ⟨γ, g, le_trans ?_ (hE ⟨a, ha, rfl⟩)⟩
  have x := w786441 m
  have w674330 : ‖θ y‖ ^ 2 * v376252 D y ^ k = ‖θ (v089970 γ y)‖ ^ 2 * v376252 D (v089970 γ y) ^ k := by
    rw [w367788 w357546 g hy, norm_smul, norm_pow, ← (w733844 cn (v905798 g) hy).2.2]
    ring
  have w399631 : w987572 D θ 𝒯 y = w987572 D θ 𝒯 (v089970 γ y) := (w108293 ((b.sep y hy _ x).2 ⟨γ, g, rfl⟩)).symm
  rw [w674330, w399631]
  generalize v089970 γ y = y at m x
  have w586492 := (w779923 y x).1
  have c0 := C0 a
  have w514551 : 1 + ‖θ y‖ ^ 2 * v376252 D y ^ k ≤ 2 * (B * (1 + ‖y‖) ^ e) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ (w964983.P.v207317 y))))
      ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ w586492.le (w779923 y x).2.1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hB y x) 2))
  calc _ ≤ C a * Real.exp (-(‖y‖ / C a)) * ((1 + ‖y‖) * (2 * (B * (1 + ‖y‖) ^ e) ^ 2)) ^ c :=
        mul_le_mul (hC a y m).2 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w514551 (by positivity)) c)
          (by positivity) (by positivity)
    _ = C a * (2 * B ^ 2) ^ c * (Real.exp (-(‖y‖ / C a)) * (1 + ‖y‖) ^ ((1 + e * 2) * c)) := by
        generalize 1 + ‖y‖ = w
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP a _ (norm_nonneg y)) (by positivity)

end w581521.Z.w856118
