import P.M33077
import P.M93189
import P.M93955
import P.M70550

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix Complex
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 toR w238469 w550940 w465531 w814766 w814753)
open W (w093127 w039537 w409063 w225675 v699051)
open w964983 (v376252 v930430)
open w964983.Y (grw w062362 w911380 w354353 w868153)
open w964983.P (w611667)
open R (w258383 w698773)
open H (w109143 w249891 G w146112 w277091 w820551 w425330)
open N (w165337)
open w569026.w725121 (w484330 v905798)
open scoped N.w931005
variable {D : w063846} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {𝒥 f : w295602 D.n ℝ → ℂ}
  {Γ : Subgroup (w473129 D.n)} {S : Matrix (w613553 g) (Fin g) ℝ}

abbrev w562011 (D : w063846) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => w964983.P.v207317 y.1
theorem w522077 : f ∈ D.w414667 ↔ D.w750543 f ∧ (fun y : D.X => f y) ∈ w562011 D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem w809343 {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ w562011 D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ w562011 D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (w562011 D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem w923286 {ι κ : Type} [Fintype ι] [Fintype κ] (F : w295602 D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem w091414 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem w494076 (a : D.w498032) (R : Finset (w473129 D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖v089970 δ (w277091 ((1 : ℝ) • w249891 a c) *ᵥ x)‖ ≤ ρ := by
  have w234395 : Continuous (w249891 a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have w929975 : Continuous (ad D.L ℝ) := (w581521.L.w447472 D.L ℝ).continuous_of_finiteDimensional
  have w879939 : Continuous (w277091 (D := D)) := (continuous_const.add w929975).add ((w929975.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : w295602 a.m ℝ) 6).prod a.w115587.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => v089970 δ.1 (w277091 ((1 : ℝ) • w249891 a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((w879939.comp ((w234395.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => v089970 δ.1 (w277091 ((1 : ℝ) • w249891 a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem w647953 (L : w816164 D Γ Y) (hf : w380327 D Γ 1 k f) (a : D.w498032) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, w165337 D (G a c s) x y → w225675 D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := v282031 L
  obtain ⟨ρ, hρ⟩ := w494076 a R
  obtain ⟨A, e, a0, hA⟩ := (w522077.1 (w484330.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.w115587.2 m
  obtain ⟨γ, g1, g2, w731638⟩ := w868153 w109143 a 3 fun j => ⌊s * c j / 6⌋
  have t := H.w018793 a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (w354353 w109143 hx (H.w667625 _ _ _) t (w611667 g2).1).1 ((w611667 g2).2.2 _ t.1)
  rw [show v930430 D γ * G a _ _ = G a c s by
    rw [w731638, G, G, ← (w109143 D).2.1]
    exact congrArg (fun z => D.e2 (a.w366591 z)) (funext fun j => by
      simp only [v337716, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := w964983.P.w893910 (v905798 d2) t.1
  rw [← w569026.w725121.w191001 H.v990159 (L.1 d3) t₀.1 ((w484330.1 hf).2 _ d3 _ t₀.1), ← w911380 w109143 hx (H.w667625 _ _ _) t₀,
    w911380 w109143 hx (H.w667625 _ _ _) t', ← w964983.P.w963817, inv_mul_cancel_right]
  refine (H.w847700 m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : w775528 D 1 r τ B q)
include h
theorem w440084 (u v : w295602 D.n ℝ) : w238469 (w258383 r u) ∧ w258383 r u * w258383 r v - w258383 r v * w258383 r u = w258383 r ⁅u, v⁆ := h.lie u v (w481604 u) (w481604 v)
theorem w673710 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (w613553 g) ℝ) (E : Matrix (w613553 g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * w040329 (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.w481399
  refine (w923286 ⟨⟨fun y => A * (2 : ℝ) • w258383 r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • w258383 r (c • u) * E = c • (A * (2 : ℝ) • w258383 r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (w035235 m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem w788479 (S : Matrix (w613553 g) (Fin g) ℝ) : (fun y : D.X => (w354531 (τ y) S : ℂ)) ∈ w562011 D := by
  obtain ⟨C, c0, k⟩ := w673710 h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem w216059 (a : D.w498032) (m : x ∈ a.K) (i j : Fin a.m) : w258383 r (w283547 (a.N i)) * w258383 r (w283547 (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.w481399
  obtain ⟨R, hR⟩ := a.w236842
  have k : ∀ c : w295602 a.m ℝ, (∀ j, 0 ≤ c j) → w258383 r (w249891 a c) * w258383 r (w249891 a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have w130284 := (w258383 r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : w295602 D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • w258383 r w + ζ) * w258383 r (w249891 a c) + w258383 r (w249891 a c) * ((2 : ℝ) • w258383 r w + ζ)) u v,
        (((2 : ℝ) • w258383 r w + ζ) * ((2 : ℝ) • w258383 r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(w258383 r (w249891 a c) * w258383 r (w249891 a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.w115587.2 m)
    have w456038 := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have w475049 := ((w550940 g).1 _ (w114934 h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • w249891 a c by
      simp only [w249891, Finset.smul_sum, smul_smul, H.w131990, div_mul_eq_mul_div], show (2 : ℝ) • w258383 r (y + (t / 2) • w249891 a c) + ζ =
        w040329 (τ y) + t • w258383 r (w249891 a c) by rw [(e y (w035235 hy.1)).2, map_add, map_smul, w698773]; module] at w456038
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, w475049, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at w456038
    rcases abs_cases ((w258383 r (w249891 a c) * w258383 r (w249891 a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [w456038.1.1, w456038.1.2, w456038.2.1, w456038.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : w295602 a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have w456038 := fun i => k _ (s i)
  have w475049 := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have w303567 := (w440084 h (w283547 (a.N i)) (w283547 (a.N j))).2
  rw [show w249891 a _ = w249891 a (Pi.single i 1) + w249891 a (Pi.single j 1) by simp only [w249891, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, w456038, w456038, H.w115279, H.w115279] at w475049
  rw [w114744, (a.w067924 i j i).1, show w283547 0 = 0 from map_zero (w059000 _), map_zero] at w303567
  linear_combination (norm := module) (2 : ℝ)⁻¹ • w475049 + (2 : ℝ)⁻¹ • w303567

theorem w739321 (a : D.w498032) : ∃ S, w435135 S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, w165337 D (G a c s) x y → w354531 (τ y) S = w354531 (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = w258383 r (w283547 (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, w258383, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : v460876 g ℚ →+* v460876 g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := w891608 (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (w440084 h _ 0).1 : w238469 (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((w216059 h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : w258383 r (s • w249891 a c) * S = 0 := by
    simp only [w249891, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : w295602 D.n ℝ, Sᵀ * (J (Fin g) ℝ * w258383 r ⁅s • w249891 a c, v⁆) * S = 0 := fun v => by
    rw [← (w440084 h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (w440084 h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, w814766, w814766, neg_sub_neg, ← neg_sub, ← mul_sub, R.w301269 h (w035235 t.1) (w035235 (a.w115587.2 m)),
    w964983.Y.w341187 (H.w775830 a c s ▸ t :), H.w221752, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (w456816 : w385834 D 1 τ p b 𝒥)
include w456816
theorem w115154 {𝒯 : _} (L : w810138.w816164 g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (w814753 M (τ y)) P) ∈ D.w414667 := by
  obtain ⟨C₀, c0, e⟩ := w456816.w225675
  obtain ⟨_, -, C, c1, k⟩ := w647708 L
  obtain ⟨C₁, c2, w456038⟩ := w673710 h (1 : v460876 g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, w475049⟩ := w091414 a
  obtain ⟨C₃, c, w303567, -⟩ := (H.v990159 D).2.2.2.2
  simp only [Matrix.one_mul] at w456038
  refine w522077.2 ⟨(v568754.w499379 D).mul_mem w456816.w499379.1 (w543708 h w456816 ((w810138.w146316 g M 𝒯 L).2.2.2.2.2.2.2 _ P a).w499379),
    w809343 (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (w114934 h y.2).2.det_pos
  have w586492 := w820551 y.2
  have n1 : 0 ≤ v885041 M (τ y) := by rw [v885041]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (w814753 M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖w814753 M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * v376252 D y) ^ p := by
      gcongr
      exacts [w475049 _, (w303567 y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * v885041 M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (v376252 D y), mul_comm _ (v376252 D y ^ p), mul_mul_mul_comm, e y (w035235 y.2), v885041]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (w114934 h y.2)).2 _ (by positivity) (w456038 y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem w667821 (L : w816164 D Γ Y) (hf : w380327 D Γ 1 (p * k) f) (a : D.w498032) : ∃ S C, w435135 S ∧ ∀ y ∈ a.set,
    w225675 D (p * k) f y ^ 2 * w354531 (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := w456816.w225675
  obtain ⟨S, s1, s2⟩ := w739321 h a
  obtain ⟨C, w456038⟩ := w647953 L hf a
  obtain ⟨A, c, a0, w475049⟩ := w788479 h S
  obtain ⟨ρ, w303567⟩ := a.w115587.1.isBounded.exists_norm_le
  have n := fun y m => R.w833129 h c0 e (w035235 (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖w044465 (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * w354531 (τ y) S ^ b * v376252 D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (v376252 D y ^ p), e y (w035235 m),
      norm_pow, pow_right_comm, ← w648733 (w114934 h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => w044465 (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.w414667 := w522077.2 ⟨w964983.P.w065635 ((v568754.w499379 D).pow_mem (w543708 h w456816 (u := (w044465 · S))
    (R.w886874 fun i j => by
      simp only [mul_apply, w805591, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) w456816.w499379.1 n 1, w809343 (ψ := fun y => C₀⁻¹ * w354531 (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (w562011 D).smul_mem ((w562011 D).pow_mem (w788479 h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (w323468 (w114934 h y.2) s1) b).le)
            (pow_le_one₀ (w820551 y.2).le (w425330 y.2)))⟩
  have w066881 : f * (fun y => w044465 (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.w414667 := (w964983.P.w902096 D).mul_mem (w484330.1 hf).1 ((w964983.P.w902096 D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.w115587.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, w165337 D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • v337716 t) (fun j => by simpa [v337716] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, w165337 D (G a t ζ) x y → ‖w146112 a t 0 (f * (fun y => w044465 (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (w225675 D (p * k) f y ^ 2 * w354531 (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [w146112, pow_zero, div_one, w911380 w109143 hx (H.w667625 _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.w803044]
    ring
  obtain ⟨A', e', w779923⟩ := H.w185579 (k := 0) hx u w066881
  have w669257 := (norm_nonneg _).trans (w303567 x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.w432297 (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.w899878 hx v w066881.1).differentiableAt) w779923 fun s => Real.le_sqrt_of_sq_le (by
      have v := H.w018793 a t hx s
      have := (w323468 (w114934 h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.w923726 (w456038 x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (w354531 (τ x) S : ℝ)).trans ((w475049 ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (w303567 x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h w456816
theorem w375114 (w925231 : w810138.w006228) (w293067 : w810138.w883958) (red : w883958) (sg : w149537) (up : w662510) : w675701 := fun g => (w441847 w925231 w293067 g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h w456816 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      w115154 h w456816 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := w822764 up s h one_pos
  obtain ⟨R, -, hR⟩ := v282031 (w767663 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using w667821 h w456816 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.w499190 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (w062362 w109143 (v905798 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, w450000⟩ := w647708 L₀
  obtain ⟨C₀, c1, e⟩ := w456816.w225675
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, w731638⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ w731638
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, w485701⟩ := u _ d3.2
  have w456038 := (s2 (w062362 w109143 (v905798 d2) a) (v089970 δ (v089970 γ y)) ⟨t, t0, v089970 δ x, Set.mem_image_of_mem _ a2, (w964983.Y.w073575 w109143 (v905798 d2) a _).symm.subst
    (motive := fun Z => D.w062698 Z _ _) (w964983.Y.w996399 w109143 (v905798 d2) a _ (a.w115587.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have w475049 := (w450000 _ (w850729 ε' (w114934 h m))).1 _ (s1 (w062362 w109143 (v905798 d2) a))
  rw [← w964983.P.w963817, w569026.w725121.w191001 H.v990159 (L.1 d3.1) m ((w484330.1 hf).2 _ d3.1 _ m), w485701 y m, H.w803044] at w456038
  rw [w575826 L₀ _ (w114934 h m)] at w475049
  generalize w354531 (w810138.v089970 ε'.1 (τ y)) (S (w062362 w109143 (v905798 d2) a)) = w at w456038 w475049
  haveI : Nonempty (w810138.w529675 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have w586492 := w820551 m
  have n0 := (w114934 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (v994885 (w814753 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos w586492 (p * k))
  calc _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * (v885041 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * w ^ (b * k) * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right w456038 (by rw [v885041]; positivity)
    _ = |C'| * ‖w814753 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [v885041]; ring
    _ = _ := by rw [← e y (w035235 m)]; ring⟩

end w581521.w926680.U
