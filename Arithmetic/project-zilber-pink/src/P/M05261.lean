import P.M92669

set_option autoImplicit false
noncomputable section
namespace w174642.w942788
open Matrix Complex v805736 w174642.B
open scoped ComplexOrder
open w810138 (w300491 v460876 w613553 v232593 w499241 w040329 v804937 w814766)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146)

section
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def w686899 (f : ι → X) : Prop := ∃ K, IsCompact K ∧ ∀ i, f i ∈ K
theorem w686899.map {f : ι → X} (h : w686899 f) {φ : X → Y} (c : Continuous φ) {f' : ι → Y} (e : ∀ i, f' i = φ (f i)) : w686899 f' :=
  let ⟨_, a, b⟩ := h; ⟨_, a.image c, fun i => ⟨_, b i, (e i).symm⟩⟩
theorem w686899.v227210 {f : ι → X} {f' : ι → Y} (h : w686899 f) (h' : w686899 f') : w686899 fun i => (f i, f' i) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.prod a', fun i => ⟨b i, b' i⟩⟩
theorem w686899.v361912 {α : Type} {f : ι → α → X} (h : ∀ a, w686899 fun i => f i a) : w686899 f := by
  choose K a b using h
  exact ⟨_, isCompact_univ_pi a, fun i p _ => b p i⟩
theorem w686899.le {f : ι → ℝ} (h : w686899 f) : ∃ C, ∀ i, f i ≤ C :=
  let ⟨_, a, b⟩ := h; let ⟨C, e⟩ := a.bddAbove; ⟨C, fun i => e (b i)⟩
theorem w686899.v376669 {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ι → E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : w686899 f :=
  ⟨_, isCompact_closedBall 0 C, fun i => mem_closedBall_zero_iff.2 (h i)⟩
theorem w686899.w752677 {κ : Type} [Fintype κ] {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (j : Function.Injective φ)
    {f : ι → Fin n → ℝ} (h : w686899 fun i => φ (f i)) : w686899 f := by
  obtain ⟨l, e⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  exact h.map l.continuous_of_finiteDimensional fun i => (LinearMap.congr_fun e (f i)).symm
end

theorem v832321 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {N M : E → ℝ} (cN : Continuous N)
    (w335936 : Continuous M) (hN : ∀ (t : ℝ) w, N (t • w) = t * t * N w) (hM : ∀ (t : ℝ) w, M (t • w) = t * M w)
    (p : ∀ w ≠ 0, 0 < N w) : ∃ C, ∀ w, N w ≤ M w → ‖w‖ ≤ C := by
  have p' : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < N u := fun u h => p u (Metric.ne_of_mem_sphere h one_ne_zero)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (w335936.continuousOn.div cN.continuousOn fun u h => (p' u h).ne')
  refine ⟨max C 0, fun w e => ?_⟩
  rcases (norm_nonneg w).eq_or_lt with z | z
  · exact z ▸ le_max_right _ _
  have s : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.ne']
  refine le_max_of_le_left (le_trans ((le_div_iff₀ (p' _ s)).2 ?_) (h ⟨_, s, rfl⟩))
  rw [hN, hM, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  exact mul_le_mul_of_nonneg_left e (inv_pos.2 z).le

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev w871141 : Matrix κ κ ℝ →+* Matrix κ κ ℂ := ofRealHom.mapMatrix
theorem w282857 (A : Matrix κ κ ℝ) : (w871141 A)ᴴ = w871141 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
def w544874 (q : Matrix κ κ ℂ) : Prop := ∃ R : Matrix κ κ ℂ, IsUnit R.det ∧ q = Rᴴ * R

open scoped MatrixOrder in
theorem v592540 {q : Matrix κ κ ℝ} (h : q.PosDef) : w544874 (w871141 q) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  exact ⟨w871141 B, by rw [← RingHom.map_det]; exact hB.map _, by rw [map_mul, w282857]; rfl⟩

def w511031 (q q' A : Matrix κ κ ℂ) : ℝ := (Aᴴ * (q * A * q')).trace.re

theorem w284110 {q q' : Matrix κ κ ℂ} (h : w544874 q) (h' : w544874 q') (A : Matrix κ κ ℂ) :
    0 ≤ w511031 q q' A ∧ (A ≠ 0 → 0 < w511031 q q' A) := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨R, r, rfl⟩ := h'
  have e : (Aᴴ * (Sᴴ * S * A * (Rᴴ * R))).trace = ((S * A * Rᴴ)ᴴ * (S * A * Rᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have p := nonneg_iff.1 (posSemidef_conjTranspose_mul_self (S * A * Rᴴ)).trace_nonneg
  rw [w511031, e]
  refine ⟨p.1, fun a => p.1.lt_of_ne fun z => a ?_⟩
  have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext z.symm p.2.symm)
  rwa [((isUnit_iff_isUnit_det _).2 (by rw [det_conjTranspose]; exact r.star)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 s).mul_right_eq_zero] at this

theorem w332978 {n : ℕ} (ρ : (Fin n → ℂ) →ₗ[ℂ] Matrix κ κ ℂ) (j : Function.Injective ρ) {q q' : Matrix κ κ ℂ} (h : w544874 q)
    (h' : w544874 q') (X : Matrix κ κ ℂ) : ∃ C, ∀ w, w511031 q q' (ρ w) ≤ ((ρ w)ᴴ * X).trace.re → ‖w‖ ≤ C := by
  have c := ρ.continuous_of_finiteDimensional
  refine v832321 (continuous_re.comp (c.matrix_conjTranspose.matrix_mul
    ((continuous_const.matrix_mul c).matrix_mul continuous_const)).matrix_trace)
    (continuous_re.comp (c.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace) (fun t w => ?_) (fun t w => ?_)
    fun w a => (w284110 h h' _).2 fun z => a (j (z.trans ρ.map_zero.symm))
  · simp only [w511031, LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul, mul_assoc]
  · simp only [LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul]

theorem w507060 {F : Type} [Field F] {e : Matrix κ κ F} (h : e * e = e) : e.trace = e.rank := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, p.trace]; rfl

theorem w783438 {G : Matrix κ κ ℂ} (h : G.rank = Fintype.card κ) : G.det ≠ 0 := fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  have := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← h] at this
  exact a ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (add_eq_left.1 this)) v b)

theorem v715385 {Y Y₀ A A₁ A₂ : Matrix κ κ ℂ} (s : Y * Y = -1) (s₀ : Y₀ * Y₀ = -1) (e : Y * A - A * Y = (2 : ℂ) • I • A)
    (e₁ : Y₀ * A - A * Y₀ = (2 : ℂ) • A₁) (e₂ : Y₀ * A₁ - A₁ * Y₀ = (2 : ℂ) • A₂) :
    (Y + Y₀) * A * (Y + Y₀) = (2 : ℂ) • (-A₂ - I • A₁) := by
  have a := congrArg (Y * ·) e
  have b := congrArg (· * Y) e
  have a₁ := congrArg (Y₀ * ·) e₁
  have b₁ := congrArg (· * Y₀) e₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, s, s₀, neg_mul, one_mul] at a a₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc A, s, s₀, mul_neg, mul_one] at b b₁
  have z : Y * A + A * Y = 0 := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
    show ((2 : ℂ) * I) • _ = ((2 : ℂ) * I) • _
    linear_combination (norm := module) -a - b)
  have l : Y * A = I • A := by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • z
  have r : A * Y = -(I • A) := by linear_combination (norm := module) z - l
  have y : Y * A * Y = A := by rw [eq_neg_of_add_eq_zero_left z, neg_mul, mul_assoc, s, mul_neg, mul_one, neg_neg]
  rw [add_mul, add_mul, mul_add, mul_add, y, l, mul_assoc Y₀ A Y, r, mul_neg, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) (-I) • e₁ - e₂ - (2 : ℂ)⁻¹ • a₁ + (2 : ℂ)⁻¹ • b₁

def v780494 (D : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (-(D * D) - I • D)

variable {D K : Matrix κ κ ℂ} {d : Type} {B : Matrix κ d ℂ}
theorem w950665 (h : D ^ 3 = -D) : D * v780494 D = I • v780494 D := by
  rw [pow_three] at h
  simp only [v780494, Matrix.mul_smul, mul_sub, mul_neg, h]
  match_scalars
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  · ring
theorem w051792 (h : D * B = I • B) : v780494 D * B = B := by
  simp only [v780494, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem w363392 (k : Dᴴ * K + K * D = 0) (h : D * B = I • B) : Bᴴ * K * v780494 D = Bᴴ * K := by
  have e : Bᴴ * K * D = I • (Bᴴ * K) := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right k, Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
  simp only [v780494, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem w262899 (A : Matrix κ κ ℝ) (p q : κ) : ‖A p q‖ ≤ 2 * ‖v780494 (w871141 A) p q‖ := by
  have e : A p q = -(2 * (v780494 (w871141 A) p q).im) := by
    rw [v780494, ← map_mul]; generalize A * A = M; simp
  rw [e, norm_neg, norm_mul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two
end

variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem w632451 : w871141 (w825663 L ℝ) = w825663 L ℂ := Matrix.ext fun _ _ => ofReal_intCast _
theorem w072770 : (w825663 L ℂ)ᴴ = w825663 L ℂ := by rw [← w632451, w282857, w804354]
theorem w313531 (x : Fin n → ℝ) : (w871141 (ad L ℝ x))ᴴ * w825663 L ℂ + w825663 L ℂ * w871141 (ad L ℝ x) = 0 := by
  rw [w282857, ← w632451, ← map_mul, ← map_mul, ← map_add, w650301, map_zero]
theorem w778835 {x : Fin n → ℝ} (h : x ∈ w715738 L) : w871141 (ad L ℝ x) ^ 3 = -w871141 (ad L ℝ x) := by rw [← map_pow, h.1, map_neg]

theorem v376252 {x : Fin n → ℝ} {B : w196953 L J₀} (h : w012146 L J₀ x B) : ((of B)ᴴ * w825663 L ℂ * of B).det ≠ 0 := by
  obtain ⟨R, r, e⟩ := v592540 (connectedComponentIn_subset _ _ h.1).2
  have h2 : w871141 (ad L ℝ x) * of B = I • of B := h.2.1
  have : w825663 L ℂ * of B = Rᴴ * R * of B := by
    rw [← e, map_neg, map_mul, w632451, two_smul, map_add, map_add, map_one, map_pow, sq, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg]
    congr 1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    match_scalars
    linear_combination 2 * I_mul_I
  refine w783438 ?_
  rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul,
    rank_conjTranspose_mul_self, rank_mul_eq_right_of_isUnit_det _ _ r, h.2.2, Fintype.card_fin]

theorem w561160 {B : w196953 L J₀} (h : w012146 L J₀ J₀ B) :
    v780494 (w871141 (ad L ℝ J₀)) = of B * (((of B)ᴴ * w825663 L ℂ * of B)⁻¹ * ((of B)ᴴ * w825663 L ℂ)) := by
  have p := connectedComponentIn_subset _ _ h.1
  have a := w051792 (D := w871141 _) h.2.1
  have b := w363392 (w313531 J₀) h.2.1
  have c := w051792 (w950665 (w778835 p))
  have i := nonsing_inv_mul _ (v376252 h).isUnit
  rw [← Matrix.mul_assoc] at i
  have t := w507060 (e := -(ad L ℝ J₀ * ad L ℝ J₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank ≤ (ad L ℝ J₀).rank := by rw [← mul_neg]; exact rank_mul_le_left _ _
  have w504903 : (v780494 (w871141 (ad L ℝ J₀))).trace.re = 2⁻¹ * (-(ad L ℝ J₀ * ad L ℝ J₀)).trace := by
    rw [v780494, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  generalize ((of B)ᴴ * w825663 L ℂ * of B)⁻¹ = H at *
  generalize (of B)ᴴ * w825663 L ℂ = E at *
  have u := congrArg re (w507060 (e := v780494 (w871141 (ad L ℝ J₀)) - of B * (H * E)) (by
    rw [mul_sub, sub_mul, sub_mul, c, ← Matrix.mul_assoc (v780494 _), a, Matrix.mul_assoc, Matrix.mul_assoc, b,
      Matrix.mul_assoc, ← Matrix.mul_assoc (H * E), i, Matrix.one_mul, sub_self, sub_zero]))
  rw [trace_sub, trace_mul_comm, i, trace_one, sub_re, w504903, t, Fintype.card_fin, natCast_re, natCast_re] at u
  have v : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank = 2 * ((v780494 (w871141 (ad L ℝ J₀)) - of B * (H * E)).rank + w293545 L J₀) := by
    have : ((-(ad L ℝ J₀ * ad L ℝ J₀)).rank : ℝ) = 2 * ((v780494 (w871141 (ad L ℝ J₀)) - of B * (H * E)).rank + w293545 L J₀) := by
      linarith
    exact_mod_cast this
  have w : (v780494 (w871141 (ad L ℝ J₀)) - of B * (H * E)).rank = 0 := by
    have : w293545 L J₀ = (ad L ℝ J₀).rank / 2 := rfl
    omega
  exact sub_eq_zero.1 (toLin'.injective ((LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 w)).trans (map_zero _).symm))

variable (c : v748001 L J₀ g m)

theorem w031610 (x : Fin n → ℝ) (w : Fin n → ℂ) :
    w871141 (c.v463679 x) * w258383 ℂ c w - w258383 ℂ c w * w871141 (c.v463679 x) = (2 : ℂ) • w258383 ℂ c (w871141 (ad L ℝ x) *ᵥ w) := by
  have e : w871141 (c.v463679 x) = w258383 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + w982633 ℂ c fun i => c.t i := by
    rw [map_smul, w290572]
    ext p q; simp [w258383, w982633, Fintype.linearCombination_apply, Matrix.sum_apply]
  have a : w871141 (ad L ℝ x) = w447472 L ℂ fun i => x i := by
    ext p q; simp [← w945512, ad, Matrix.sum_apply]
  have := w139012 c ((2 : ℂ) • fun i => (x i : ℂ)) w (fun i => c.t i) 0
  rwa [map_zero, add_zero, ← e, w945512, map_smul, smul_mulVec, map_smul, ← a] at this

theorem w078264 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) :
    w544874 (-(w871141 (J _ ℝ) * w871141 (w040329 τ))) ∧ w544874 (-(w871141 (w040329 τ) * w871141 (J _ ℝ))) ∧ w871141 (w040329 τ) * w871141 (w040329 τ) = -1 := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  have a := v592540 p
  rw [w814766, map_neg, map_mul] at a
  refine ⟨a, ?_, by rw [← map_mul, s, map_neg, map_one]⟩
  obtain ⟨R, r, e⟩ := a
  refine ⟨R * w871141 (J _ ℝ), by rw [det_mul, ← RingHom.map_det]; exact r.mul ((isUnit_det_J _ _).map _), ?_⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, ← e, w282857, J_transpose, map_neg, neg_mul, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc, ← map_mul w871141 (J _ ℝ), J_squared, map_neg, map_one, neg_mul, neg_mul, one_mul]

theorem v233583 (l1 : v804937) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) {w : Fin n → ℂ} (e : w871141 (ad L ℝ x) *ᵥ w = I • w) :
    w511031 (-(w871141 (J _ ℝ) * w871141 (w040329 c.τ₀))) (-(w871141 (w040329 c.τ₀) * w871141 (J _ ℝ))) (w258383 ℂ c w) ≤
      ((w258383 ℂ c w)ᴴ * (w871141 (J _ ℝ) * (4 : ℂ) • w258383 ℂ c (v780494 (w871141 (ad L ℝ J₀)) *ᵥ w) * w871141 (J _ ℝ))).trace.re := by
  obtain ⟨a, b, s⟩ := w078264 l1 h.1.1
  obtain ⟨a₀, b₀, s₀⟩ := w078264 l1 c.mem
  have f := v715385 s s₀ (A := w258383 ℂ c w) (by rw [h.2, w031610, e, map_smul]) (by rw [(w481098 c l1).2, w031610])
    (by rw [(w481098 c l1).2, w031610])
  have : (4 : ℂ) • w258383 ℂ c (v780494 (w871141 (ad L ℝ J₀)) *ᵥ w) = (w871141 (w040329 τ) + w871141 (w040329 c.τ₀)) * w258383 ℂ c w * (w871141 (w040329 τ) + w871141 (w040329 c.τ₀)) := by
    rw [f, v780494, smul_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, map_smul, map_sub, map_neg, map_smul]
    module
  have p1 := (w284110 a b (w258383 ℂ c w)).1
  have p2 := (w284110 a₀ b (w258383 ℂ c w)).1
  have w042049 := (w284110 a b₀ (w258383 ℂ c w)).1
  simp only [this, w511031, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_assoc, trace_add, add_re] at p1 p2 w042049 ⊢
  linarith

theorem w701199 (τ : w300491 g) : 1 ≤ v594492 τ ∧ ∀ p q, |w040329 τ p q| ≤ v594492 τ := by
  have e : v594492 τ = 1 + ∑ q, ∑ p, w040329 τ p q * w040329 τ p q := rfl
  have z : ∀ q ∈ Finset.univ, 0 ≤ ∑ p, w040329 τ p q * w040329 τ p q := fun q _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨e ▸ le_add_of_nonneg_right (Finset.sum_nonneg z), fun p q => ?_⟩
  have := (Finset.single_le_sum (f := fun p => w040329 τ p q * w040329 τ p q) (fun p _ => mul_self_nonneg _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum z (Finset.mem_univ q))
  rw [e, abs_le]
  constructor <;> nlinarith

variable {c} {τ : w300491 g} {x : Fin n → ℝ} {B₀ B : w196953 L J₀}

theorem inj (l1 : v804937) (f : w012146 L J₀ J₀ B₀) (h : c.w878349 τ x) {W : Matrix (Fin n) (Fin n) ℂ}
    (e : w871141 (ad L ℝ x) * W = I • W) (z : (of B₀)ᴴ * w825663 L ℂ * W = 0) : W = 0 := w307637 fun u v => by
  obtain ⟨a₀, b₀, -⟩ := w078264 l1 c.mem
  have k := v233583 c l1 h (w := W *ᵥ v) (by rw [mulVec_mulVec, e, smul_mulVec])
  rw [mulVec_mulVec, w561160 f, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ W, z, Matrix.mul_zero, Matrix.mul_zero,
    zero_mulVec, map_zero, smul_zero, mul_zero, zero_mul, mul_zero, trace_zero, zero_re] at k
  rw [zero_mulVec, w884941 c ((not_not.1 fun a => k.not_gt ((w284110 a₀ b₀ _).2 a)).trans (map_zero _).symm)]

theorem v224196 (l1 : v804937) (f₀ : w012146 L J₀ J₀ B₀) (h : c.w878349 τ x) (f : w012146 L J₀ x B)
    (e : (of B₀)ᴴ * w825663 L ℂ * of B = (of B₀)ᴴ * w825663 L ℂ * of B₀) :
    ((of B)ᴴ * w825663 L ℂ * of B).det • v780494 (w871141 (ad L ℝ x)) =
      of B * (adjugate ((of B)ᴴ * w825663 L ℂ * of B) * ((of B)ᴴ * w825663 L ℂ)) ∧
    ‖((of B)ᴴ * w825663 L ℂ * of B).det‖ * ‖(((of B₀)ᴴ * w825663 L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * w825663 L ℂ * v780494 (w871141 (ad L ℝ x))) *
      of B₀).det‖ = ‖((of B₀)ᴴ * w825663 L ℂ * of B₀).det‖ := by
  have h2 : w871141 (ad L ℝ x) * of B = I • of B := f.2.1
  have a := sub_eq_zero.1 (inj l1 f₀ h (W := v780494 (w871141 (ad L ℝ x)) - of B * (((of B₀)ᴴ * w825663 L ℂ * of B₀)⁻¹ *
    ((of B₀)ᴴ * w825663 L ℂ * v780494 (w871141 (ad L ℝ x)))))
    (by rw [mul_sub, w950665 (w778835 (connectedComponentIn_subset _ _ f.1)), ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_sub])
    (by rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (of B), e, mul_nonsing_inv_cancel_left _ _ (v376252 f₀).isUnit, sub_self]))
  generalize ((of B₀)ᴴ * w825663 L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * w825663 L ℂ * v780494 (w871141 (ad L ℝ x))) = U at a ⊢
  have b : (of B)ᴴ * w825663 L ℂ * of B * U = (of B)ᴴ * w825663 L ℂ := by rw [Matrix.mul_assoc, ← a, w363392 (w313531 x) h2]
  refine ⟨?_, ?_⟩
  · generalize (of B)ᴴ * w825663 L ℂ * of B = G at b ⊢
    rw [← b, ← Matrix.mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]
  · rw [← norm_mul, ← det_mul, ← Matrix.mul_assoc, b, ← e, ← norm_star, ← det_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, w072770, Matrix.mul_assoc]

variable (c) in
abbrev w529675 := {p : w300491 g × (Fin n → ℝ) // c.w878349 p.1 p.2}

theorem frames (l1 : v804937) (w085608 : w012146 L J₀ J₀ B₀) {F : w529675 c → w196953 L J₀} (hB : ∀ i, w012146 L J₀ i.1.2 (F i) ∧
    (of B₀)ᴴ * w825663 L ℂ * of (F i) = (of B₀)ᴴ * w825663 L ℂ * of B₀) : w686899 fun i => of (F i) := w686899.v361912 fun p => w686899.v361912 fun q => by
  obtain ⟨a₀, b₀, -⟩ := w078264 l1 c.mem
  obtain ⟨C, e⟩ := w332978 (w258383 ℂ c) (w884941 c) a₀ b₀
    (w871141 (J _ ℝ) * (4 : ℂ) • w258383 ℂ c (of B₀ *ᵥ Pi.single q 1) * w871141 (J _ ℝ))
  refine (w686899.v376669 fun i => e (of (F i) *ᵥ Pi.single q 1) ?_).map (continuous_apply p) fun i => by simp
  have k := v233583 c l1 i.2 (w := of (F i) *ᵥ Pi.single q 1)
    (by rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ _) (hB i).1.2.1)
  rwa [mulVec_mulVec, w561160 w085608, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ (of (F i)), (hB i).2,
    nonsing_inv_mul _ (v376252 w085608).isUnit, Matrix.mul_one] at k

theorem v645221 (h : J₀ ∈ w715738 L) {z : w529675 c → ℂ} (w684624 : w686899 z) (w593578 : w686899 fun i => z i • v780494 (w871141 (ad L ℝ i.1.2))) (k : ℕ) :
    ∃ C, ∀ i, ‖z i‖ ^ (k + 2) * v594492 i.1.1 ≤ C := by
  have c1 := w686899.w752677 (w447472 L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => w128633 h) (f := fun i => ‖z i‖ • i.1.2)
    (w686899.v361912 fun p => w686899.v361912 fun q => by
      obtain ⟨C, e⟩ := (w593578.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine w686899.v376669 fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (w262899 _ p q) (norm_nonneg _))
  have w351312 := w684624.map continuous_norm fun _ => rfl
  have w234395 := (w351312.v227210 c1).map (φ := fun p => (2 : ℝ) • w258383 ℝ c p.2 + p.1 • w982633 ℝ c c.t)
    ((((w258383 ℝ c).continuous_of_finiteDimensional.comp continuous_snd).const_smul (2 : ℝ)).add
      (continuous_fst.smul continuous_const)) (f' := fun i => ‖z i‖ • w040329 i.1.1) fun i => by
      dsimp only
      rw [map_smul, i.2.2, w290572]
      module
  exact ((w351312.v227210 w234395).map (φ := fun p => p.1 ^ k * (p.1 ^ 2 + (p.2ᵀ * p.2).trace)) ((continuous_fst.pow _).mul
    ((continuous_fst.pow _).add (continuous_snd.matrix_transpose.matrix_mul continuous_snd).matrix_trace)) fun i => by
      dsimp only
      rw [transpose_smul, smul_mul_smul_comm, trace_smul, v594492, smul_eq_mul]
      ring).le

theorem w504903 (τ : w300491 g) : 0 < v594492 τ := one_pos.trans_le (w701199 τ).1

theorem v388482 {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin n) ℂ) (F : Matrix (Fin n) (Fin d) ℂ) :
    ∃ C, ∀ i : w529675 c, (v594492 i.1.1)⁻¹ ^ (2 * d + 2) * ‖(H * (E * v780494 (w871141 (ad L ℝ i.1.2))) * F).det‖ ≤ C := by
  have cs : w686899 fun i : w529675 c => (v594492 i.1.1)⁻¹ := w686899.v376669 fun i =>
    (Real.norm_of_nonneg (inv_pos.2 (w504903 _)).le).trans_le (inv_le_one_of_one_le₀ (w701199 _).1)
  have w234395 : w686899 fun i : w529675 c => (v594492 i.1.1)⁻¹ • w040329 i.1.1 :=
    w686899.v361912 fun p => w686899.v361912 fun q => w686899.v376669 (C := 1) fun i => by
      rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (w504903 _)).le]
      exact (inv_mul_le_one₀ (w504903 _)).2 ((w701199 _).2 p q)
  generalize hs : (fun i : w529675 c => (v594492 i.1.1)⁻¹) = s at cs
  simp only [show ∀ i : w529675 c, (v594492 i.1.1)⁻¹ = s i from congrFun hs] at w234395 ⊢
  have c2 := w686899.w752677 (w258383 ℝ c) (w884941 c) (f := fun i => s i • i.1.2) ((cs.v227210 w234395).map
    (φ := fun p => (2 : ℝ)⁻¹ • (p.2 - p.1 • w982633 ℝ c c.t))
    ((continuous_snd.sub (continuous_fst.smul continuous_const)).const_smul (2 : ℝ)⁻¹) fun i => by
      dsimp only
      rw [map_smul, i.2.2, w290572]
      module)
  have w915672 := c2.map ((w447472 L ℝ).continuous_of_finiteDimensional.matrix_map continuous_ofReal)
    (f' := fun i => (s i : ℂ) • w871141 (ad L ℝ i.1.2)) fun i => by
      rw [map_smul]
      exact Matrix.ext fun _ _ => (ofReal_mul _ _).symm
  have w905775 := (cs.v227210 w915672).map (φ := fun p => (2 : ℂ)⁻¹ • (-(p.2 * p.2) - ((p.1 : ℂ) * I) • p.2))
    (((continuous_snd.matrix_mul continuous_snd).neg.sub (((continuous_ofReal.comp continuous_fst).mul
      continuous_const).smul continuous_snd)).const_smul (2 : ℂ)⁻¹)
    (f' := fun i => (s i : ℂ) ^ 2 • v780494 (w871141 (ad L ℝ i.1.2))) fun i => by
      dsimp only
      rw [smul_mul_smul_comm, v780494]
      module
  exact ((cs.v227210 w905775).map (φ := fun p => p.1 ^ 2 * ‖(H * (E * p.2) * F).det‖) ((continuous_fst.pow _).mul
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_snd)).matrix_mul
      continuous_const).matrix_det.norm) fun i => by
      dsimp only
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, norm_mul, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, Fintype.card_fin]
      ring).le

theorem v885041 (l1 : v804937) (hp : w188430) : w245590 := fun g n m L J₀ c h B hB => by
  have w085608 := (hB _ _ (w481098 c l1)).1
  have γ := norm_pos_iff.2 (v376252 w085608)
  have t2 := fun i : w529675 c => v224196 l1 w085608 i.2 (hB _ _ i.2).1 (hB _ _ i.2).2
  have w010438 := frames l1 w085608 fun i : w529675 c => hB _ _ i.2
  have w879939 : Continuous fun F : Matrix (Fin n) (Fin (w293545 L J₀)) ℂ => Fᴴ * w825663 L ℂ :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_const
  have cG := w879939.matrix_mul continuous_id'
  obtain ⟨C₁, e₁⟩ := v645221 h (w010438.map cG.matrix_det fun _ => rfl)
    (w010438.map (continuous_id'.matrix_mul (cG.matrix_adjugate.matrix_mul w879939)) fun i => (t2 i).1) (2 * w293545 L J₀)
  obtain ⟨C₂, e₂⟩ := v388482 (c := c) ((of (B c.τ₀))ᴴ * w825663 L ℂ * of (B c.τ₀))⁻¹ ((of (B c.τ₀))ᴴ * w825663 L ℂ) (of (B c.τ₀))
  refine ⟨max C₁ (C₂ / ‖((of (B c.τ₀))ᴴ * w825663 L ℂ * of (B c.τ₀)).det‖), 2 * w293545 L J₀ + 2, by omega, fun τ hτ => ?_⟩
  obtain ⟨x, -, o⟩ := hp g n m L J₀ c h τ hτ
  have p := norm_pos_iff.2 (v376252 (hB _ _ o).1)
  have q := pow_pos (w504903 τ) (2 * w293545 L J₀ + 2)
  refine ⟨p, ?_, le_max_of_le_left (e₁ ⟨(τ, x), o⟩)⟩
  have e := e₂ ⟨(τ, x), o⟩
  rw [inv_pow, inv_mul_le_iff₀ q] at e
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p q).le)
  rw [div_mul_eq_mul_div, one_le_div γ, mul_left_comm, mul_comm C₂]
  exact (t2 ⟨(τ, x), o⟩).2.symm.trans_le (mul_le_mul_of_nonneg_left e p.le)

end w174642.w942788
