import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace w675311.w776185.w771673

section w851393
variable {A : Type} [Ring A]

theorem w171328 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem w470680 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, w171328 o z]

structure Or (p F : A) : Prop where
  w567507 : p * F = 0
  w539019 : F * p = 0
  pp : p * p = p
  w857780 : F * F = F

theorem w775305 {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
  have a : ∀ k, q k * ∑ j ∈ Finset.range k, q j = 0 := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne']
  have b : ∀ k, (∑ j ∈ Finset.range k, q j) * q k = 0 := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne]
  have c : ∀ k, q k * q k = q k := fun k => by rw [o, if_pos rfl]
  refine ⟨a k, b k, c k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih, a, b, c, add_zero, zero_add]

structure w997872 (G P F : A) : Prop where
  GP : G * P = P
  w551701 : P * G = G
  FG : F * G = F
  w259781 : G * F = G

theorem w683382 {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : w997872 G P F) (g₁ : w997872 G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.w567507, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.w551701
  have h4 : G * G₁ = G := by rw [← g.w259781, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.w259781, mul_assoc, a.w539019, mul_zero]
  have w911673 : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.w539019, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - w911673
  have w376869 : G₁ * G = G := by rw [← g.w551701, ← mul_assoc, h7]
  have w004267 : r * G = 0 := by rw [← g.w551701, ← mul_assoc, b.w567507, zero_mul]
  have w456038 : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have w475049 : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.w259781 * (1 - G) + G₁ * g.FG - w376869
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * w456038 * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * w475049 * r + r * w911673 - w004267 * r + b.pp
end w851393

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def w363707 (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem w950689 (c : A) : w363707 s 0 fun _ => c := by
  simp only [w363707, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem w363707.mul (a : w363707 s i f) (b : w363707 s j g) : w363707 s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem w363707.v510590 (c : A) (b : w363707 s j g) : w363707 s j fun t => c * g t := by simpa only [zero_add] using (w950689 c).mul b
theorem w363707.v054026 (b : w363707 s j g) (c : A) : w363707 s j fun t => g t * c := b.mul (w950689 c)
theorem w363707.add (a : w363707 s j f) (b : w363707 s j g) : w363707 s j fun t => f t + g t := IsBigO.add a b
theorem w363707.v121055 (a : w363707 s j f) (b : w363707 s j g) : w363707 s j fun t => f t - g t := IsBigO.sub a b
theorem w363707.v480196 (a : w363707 s j f) : w363707 s j fun t => -f t := IsBigO.neg_left a
theorem w363707.star (a : w363707 s j f) : w363707 s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem w363707.v105279 (a : w363707 s (j + 1) f) : w363707 s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem w363707.ev (a : w363707 s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : w363707 s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem w363707.eq (a : w363707 s j f) (h : ∀ t, g t = f t) : w363707 s j g := a.ev (.of_forall h)
theorem w363707.v078602 {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, w363707 s j (f k)) : w363707 s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem w291038 (h : f =O[𝓝 s] fun t => t - s) : w363707 s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem w363707.bound (a : w363707 s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem w098123 (σ : A) (a : w363707 s 2 fun t => f t - g t) (b : w363707 s 1 g) :
    w363707 s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : w363707 s 1 f := (a.v105279.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.v510590 σ).v054026 σ).mul c).add (((b.star.v510590 σ).v054026 σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (w833695 : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (w915672 : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (w728977 : w363707 s 1 τ) (w836701 : w363707 s 2 fun t => g t - p - τ t * p) (w276529 : w363707 s 2 fun t => G t - F - (1 - F) * τ t * F)
    (w289015 : w363707 s 1 fun t => P t - F) :
    w363707 s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have w974190 : w363707 s 1 fun t => g t - p := (w836701.v105279.add (w728977.v054026 p)).eq fun _ => (sub_add_cancel _ _).symm
  have w647082 : w363707 s 1 fun t => G t - F := (w276529.v105279.add ((w728977.v510590 (1 - F)).v054026 F)).eq fun _ => (sub_add_cancel _ _).symm
  have w012489 : w363707 s 0 g := (w974190.v105279.add (w950689 p)).eq fun _ => (sub_add_cancel _ _).symm
  have w807116 : w363707 s 1 fun t => P t * g t := (w289015.mul w012489).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have w271445 : σ * F * σ = F := by rw [cF, mul_assoc, w833695, mul_one]
  have w630743 : σ * p * σ = p := by rw [cp, mul_assoc, w833695, mul_one]
  have w567828 := (w647082.star.v510590 σ).v054026 σ
  have w509590 : w363707 s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((w276529.star.v510590 σ).v054026 σ).v054026 p).add (w567828.mul w974190)).v121055 (w567828.mul w807116)).add (w647082.mul w807116)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, w911673⟩ := h
      have w674330 : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.w539019 * σ
          + σ * w915672 t * σ + c2 t * p * σ - star (τ t) * w630743
      have w399631 : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← w911673, ← mul_assoc, ← star_mul, h4]
      have w514551 : σ * F * σ * g t = 0 := by rw [w271445, h2]
      have w532452 : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [w271445]
      have w760360 : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) w674330 - σ * w399631 + w514551 - w532452 - w760360)
  refine ((w098123 σ w836701 (w728977.v054026 p)).v121055 (w098123 σ w509590 (w728977.star.v054026 p).v480196)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, w911673⟩ := h
  have w860464 : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have w456038 : σ * p * σ * g t = p := by rw [w630743, h1]
  have w475049 : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * w860464 * σ + w630743
  have w303567 : σ * p * σ * p = p := by rw [w630743, o.pp]
  have w367541 : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - w630743 * star (τ t)
  have w030712 : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - w630743 * τ t
  have w437510 : star (P t) * σ * P t = σ * P t := by rw [w911673, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) w456038 + w475049 - w303567 + w367541 * τ t * p + σ * star (g t) * w437510 * g t - w030712 * star (τ t) * p

theorem v308409 {E H K : B → A} (w774227 : w363707 s 2 E) (w783367 : w363707 s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    w363707 s 3 fun t => K t - (1 - E t) := by
  have w802905 : w363707 s 1 fun t => 1 - H t := (w783367.v105279.add w774227).v105279.v480196.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto w802905 z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have w555039 : w363707 s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have w179563 : w363707 s (0 + 3) _ := w555039.mul ((w774227.mul w774227).v105279.v121055 (w783367.mul ((w950689 1).v121055 w774227.v105279.v105279)))
  exact w179563.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem w802749 [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : w363707 s 1 fun t => θ (t - s) :=
  w291038 ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem w021158 (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    w363707 s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s w575353) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end w675311.w776185.w771673
