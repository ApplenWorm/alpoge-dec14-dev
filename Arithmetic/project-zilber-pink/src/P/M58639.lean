import P.M39994

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w964983.P (w744003 w088943 v569334 w668820 w350410 w911733 v201174 E w156719 v879687)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x x' y v : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}

theorem w787345 (M : w427199 D.n ℂ) : w825663 D.L ℂ * v201174 D M = Mᴴ * w825663 D.L ℂ := mul_nonsing_inv_cancel_left _ _ w964983.P.w450018
theorem w665694 {b : w295602 D.n ℝ} (h : b ∈ Lie.v142819 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → w295602 D.n ℝ} (f : Lie.w387038 D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : v376252 D (Lie.w389865 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ w825663 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := w964983.P.v761929 (D := D)
  have e := w885815 _ D.L _ D.mem b h s t c f B hB
  have a := w911733 hB (v201174 D (Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b)) * Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b))
  rw [Matrix.mul_assoc (v201174 _ _), ← Matrix.mul_assoc _ (v201174 _ _), Matrix.mul_assoc _ _ (v201174 _ _), w787345,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [w156719, E, ((w926741 D _ w350410).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (w174642.w942788.v376252 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem w232453 {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : v708981 (e a) * v708981 (e a) = v708981 (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (v708981 (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← w174642.w942788.w507060 i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← w279043 i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem w906007 (hy : y ∈ D.X) (p : v ∈ D.pp y) : w770535 D y v = v ⬝ᵥ w825663 D.L ℝ *ᵥ v := by
  rw [w770535, show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (w925571 (w915505 hy)).1 p, mulVec_neg, neg_neg]
theorem w557112 {κ : Type} [Fintype κ] [DecidableEq κ] {A : w295602 D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.w750543 fun x => A x i j) :
    D.w750543 fun x => (A x).det := by
  simp only [det_apply']
  exact v568754.w473002 (R := v568754.w499379 D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (v568754.w755863 fun i _ => a _ _)
theorem w410702 (M : w427199 D.n ℂ) : D.w750543 (D.w825404 M) :=
  (v568754.w257646 (v568754.w405855 w764984 w926741) (v568754.w589918 w764984 w926741 (v568754.w405855 w764984 w926741)) D).1 M
theorem v424036 (hy : y ∈ D.X) : 0 < v376252 D y := w668820 w172982 w337615 hy

variable (h : w775528 D l r τ B q)
include h
theorem v034485 (hy : y ∈ w409063 D (w093127 l)) (b : w093127 l *ᵥ v = v) (p : v ∈ D.pp y) :
    w258383 r v * w040329 (τ y) = -(w040329 (τ y) * w258383 r v) ∧ w258383 r (ad D.L ℝ y *ᵥ v) = w040329 (τ y) * w258383 r v := by
  have e1 := w198630 h hy b
  have e2 := w198630 h hy (w842271 h hy.2 b)
  have j := ((w550940 g).1 _ (v458770 h hy)).1
  rw [w769347 hy.1 p, map_neg] at e2
  generalize w040329 (τ y) = J, w258383 r v = A, w258383 r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem w079544 (hx : x ∈ w409063 D (w093127 l)) (hy : y ∈ w409063 D (w093127 l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.w825404 (w595371 D y) x‖ ^ 2 = v376252 D y * v376252 D x ∧
    ‖(τ x - w199037 (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, w779527⟩ := v054334 hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (w093127 l).mulVecLin LinearMap.id) := fun u a v b => w842271 h a b
  have fb : w093127 l *ᵥ b = b := (((w764984 _ D.L y (w915505 hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, w249014⟩ := w409144 _ D.L y (w915505 hy.1) b m.1
  replace w249014 : ∀ a, w093127 l *ᵥ c a = c a := w249014 _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (w926741 D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have w450000 : ∀ a, 0 ≤ c a ⬝ᵥ w825663 D.L ℝ *ᵥ c a := fun a =>
    w906007 hy.1 (pc a) ▸ (w396750 (w915505 hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have w779923 := (congrArg (v376252 (w744003 hy.1)) e).symm.trans (w665694 (D := w744003 hy.1) m f t1)
  have w586492 := v424036 (D := w744003 hy.1) ((w088943 hy.1).ge hx.1)
  refine ⟨_, w586492, w779923.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (w450000 a)), v569334 w172982 w337615 hy.1 hx.1, ?_⟩
  have j := ((w550940 g).1 _ (v458770 h hy)).1
  have lie : ∀ u v, w093127 l *ᵥ u = u → w093127 l *ᵥ v = v → w258383 r (ad D.L ℝ u *ᵥ v) = w258383 r u * w258383 r v - w258383 r v * w258383 r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have w464246 := fun a => (v034485 h hy (w249014 a) (pc a)).1
  have r1 : ∀ a, w258383 r (ad D.L ℝ (c a) *ᵥ y) = w258383 r (c a) * w040329 (τ y) := fun a => by
    rw [w605519, map_neg, (v034485 h hy (w249014 a) (pc a)).2, w464246]
  have w802905 : ∀ a a', a ≠ a' → w258383 r (c a) * w258383 r (c a') = 0 := fun a a' d => by
    have w456038 := lie _ _ (w249014 a) (w249014 a')
    have w475049 := lie _ _ (w249014 a) (w842271 h (w249014 a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.w358304 a a' d).1, map_zero] at w456038
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.w358304 a a' d).2, map_zero, r1] at w475049
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (w475049 * w040329 (τ y) - w258383 r (c a') * w464246 a * w040329 (τ y) + w456038 * w040329 (τ y) * w040329 (τ y)) +
      w258383 r (c a) * w258383 r (c a') * j
  have w538570 : ∀ a, (4 : ℝ) • w258383 r (c a) ^ 3 = w258383 r (c a) := fun a => by
    have k := congrArg (w258383 r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (w249014 a) (w842271 h (w249014 a) (w842271 h (w249014 a) hy.2)),
      lie _ _ (w249014 a) (w842271 h (w249014 a) hy.2), r1] at k
    have := w464246 a
    generalize w040329 (τ y) = J, w258383 r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := v034485 h hy fb ((w926741 D y hy.1).2.1.le m.1)
  have w069117 : (1 + (2 : ℝ) • w258383 r b).det ^ 2 = (v376252 (w744003 hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (w040329 (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • w258383 r b).det = (1 - (2 : ℝ) • w258383 r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : w258383 r b * w258383 r b = ∑ a, t a ^ 2 • w258383 r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [w802905 _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast w586492.le, w779923, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • w258383 r b) * (1 + (2 : ℝ) • w258383 r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • w258383 r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), w232453 _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (w538570 a * w258383 r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (w258383 r (c a) * w802905 a a' d * w258383 r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← w698773, (h.w033404 y hy _ (w249014 a)).1 (pc a), w906007 hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, w247127, w187560⟩ := w754151 h hx hy
  have w253539 := (v458770 h hy).2.det_pos
  have x0 := (v458770 h hx).2.det_pos
  have v := w907786 (M := 1 + (2 : ℝ) • w258383 r b) (Eq.trans (by
    rw [w779527, Lie.w596062, map_add (w830936 r), map_smul, ← w143211, ← w143211, Lie.w059037, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, w581983,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (w648953 (v458770 h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) w247127)
  have n := congrArg (fun M => ‖det M‖) w187560
  simp only [det_mul, norm_mul, w096956, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg w253539.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) w253539) (by positivity) two_ne_zero).1 w069117,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ w253539.ne' ?_
  linear_combination ‖(τ x - w199037 (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - w199037 (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem w441061 (k : w738794) (σ : w300491 g) : ∃ f, D.w750543 f ∧ ∀ x ∈ w409063 D (w093127 l), (τ x - σ).det = f x := by
  choose f a b using w499379 h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, w557112 fun i j => sub_mem (S := Subring _) (H := v568754.w499379 D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem w110828 (k : w738794) : w193751 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (w409063 D (w093127 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (v568754.w499379 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := w441061 h k (w199037 (τ y))
  have w450000 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(v376252 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.w825404 (w595371 D y) x ^ p,
    w964983.P.w065635 ((v568754.w499379 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((v568754.w499379 D).pow_mem f1 b)) (w410702 _) w450000 p, fun x hx => ?_⟩
  obtain ⟨ρ, w873201, -, n1, w570428⟩ := w079544 h hx hy
  have w253539 := (v458770 h hy).2.det_pos
  have w586492 := v424036 hy.1
  have w456038 := norm_pos_iff.2 (w450000 x hx.1)
  replace w570428 := congrArg (· ^ b) w570428
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast w873201.le, e, Real.rpow_natCast] at n1 w570428
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.w825404 (w595371 D y) x‖ ^ 2) ^ p * w570428 - (‖(τ x - w199037 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : w738794) {𝒥 : w295602 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.w750543 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem w833129 (hx : x ∈ w409063 D (w093127 l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (v458770 h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem w455305 (hx : x ∈ w409063 D (w093127 l)) (hy : y ∈ w409063 D (w093127 l)) :
    𝒥 x * star (𝒥 y) * D.w825404 (w595371 D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - w199037 (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := w441061 h k (w199037 (τ y))
  have w450000 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have w253539 := (v458770 h hy).2.det_pos
  have w586492 := v424036 hy.1
  have n : ∀ x ∈ w409063 D (w093127 l), 𝒥 x * D.w825404 (w595371 D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.w825404 (w595371 D y) x ^ p / f x ^ b‖ ^ 2 = C * v376252 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, w873201, w288486, n1, w570428⟩ := w079544 h hx hy
      have d := w688940 h hx hy
      refine ⟨mul_ne_zero (w833129 h C0 e hx) (pow_ne_zero _ (w450000 x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, w873201, w288486, fun z => ?_, ?_⟩
      · rw [z, show ‖D.w825404 (w595371 D y) y‖ = v376252 D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos w586492 w586492).ne').1 n1
      replace w570428 := congrArg (· ^ b) w570428
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 w570428
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub w873201, Real.rpow_mul_natCast w873201.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        v376252 D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * v376252 D y ^ p * w570428
  have a1 : D.w750543 fun x => 𝒥 x * D.w825404 (w595371 D y) x ^ p := (v568754.w499379 D).mul_mem a ((v568754.w499379 D).pow_mem (w410702 _) p)
  have a2 : D.w750543 fun x => f x ^ b := (v568754.w499379 D).pow_mem f1 b
  obtain ⟨w223984, y2, _, -, -, w501625, w822701⟩ := n y hy
  rw [w501625 rfl, Real.one_rpow] at w822701
  have c : 𝒥 x * D.w825404 (w595371 D y) x ^ p / f x ^ b = 𝒥 y * D.w825404 (w595371 D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine w220534 h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, w838305, ρ, w873201, w288486, -, w023185⟩ := n x hx
      exact ⟨w838305, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (w023185 ▸ w822701 ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one w873201.le w288486 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (w220534 h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, w873201, w288486, -, w023185⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero w223984 y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (w023185 ▸ w822701 ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos w873201 w288486 z) (by positivity)))
  have w445233 := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, w096956, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c w445233 w253539
  push_cast at w445233
  rw [← mul_conj', starRingEnd_apply] at w445233
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 w253539.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - w199037 (τ y)).det ^ b * w445233

end w581521.w926680.R
