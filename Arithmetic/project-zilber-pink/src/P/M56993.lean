import P.M86136
import P.M20897

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w497977
open Matrix MvPolynomial w581521.H w581521.N w581521.N.w334136
open Finsupp (degree)
open w810138.w250134 (w497977 w418758)
variable {A S : Type} [CommRing A] [Algebra ℂ A] [CommRing S] {N r j D : ℕ} {R : w580425 A N}

theorem w884314 (g : S →+* ℂ) (t : Fin r → A) (y : A) (x : ℕ × (Fin r →₀ ℕ) → S) (w : List (Fin N)) :
    R.w324956 w ((Polynomial.X ^ D + lo j D x).eval₂ (eval₂Hom ((algebraMap ℂ A).comp g) t) y) =
      R.w324956 w (y ^ D) + ∑ i ∈ w899098 r j D, g (x i) * R.w324956 w (v454453 t i.2 * y ^ i.1) := by
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, lo, Polynomial.eval₂_finsetSum, w197430, map_add, map_sum, ← w197430]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval₂_monomial, eval₂Hom_monomial, mul_assoc, RingHom.comp_apply, ← Algebra.smul_def, _root_.map_smul, ← w197430,
    smul_eq_mul]

theorem w238701 {z : Fin r → ℂ} {ρ : ℝ} (h : ∀ i, ‖z i‖ ≤ ρ) : ∀ ν, ‖v454453 z ν‖ ≤ ρ ^ degree ν :=
  v777704 (by simp) fun ν i k => by
    rw [w585104, w717339, norm_mul, pow_succ]
    exact mul_le_mul k (h i) (norm_nonneg _) ((norm_nonneg _).trans k)

theorem w135079 {x : ℕ × (Fin r →₀ ℕ) → ℤ} {v Y : ℕ} (h : ∀ i ∈ w899098 r j D, |x i| ≤ 2 ^ v) (l : (w899098 r j D).card + v ≤ Y)
    (l' : j * D ≤ Y) (e : ℕ) : w418758 ((Polynomial.X ^ D + lo j D x).coeff e) Y (2 ^ Y) := fun z ρ h1 h2 => by
  have p : (1 : ℝ) ≤ 2 ^ v * ρ ^ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)
  rw [Polynomial.coeff_add, lo, Polynomial.finsetSum_coeff, map_add, map_sum]
  refine (norm_add_le _ _).trans ((add_le_add (le_trans ?_ p) ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _
    (2 ^ v * ρ ^ Y) fun i m => ?_))).trans ?_)
  · rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  · rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast]
      exact mul_le_mul (by exact_mod_cast h i m) ((w238701 h2 _).trans (pow_le_pow_right₀ h1 ((w559419.1 m).2.trans_le
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans l')))) (norm_nonneg _) (by positivity)
    · rw [map_zero, norm_zero]
      positivity
  · rw [nsmul_eq_mul, ← one_add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ one_le_two l)) (by positivity)
    rw [pow_add, add_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self) (by positivity)

theorem w793075 {K : w870640} {M E : ℕ} (p : 0 < E) (d : 2 ^ M ∣ E) {t : Fin r → A} {y : A} (ht : ∀ i, w031389 R K M (E ^ 1) (t i))
    (hy : w031389 R K M (E ^ 1) y) (e : ℕ) : ∀ ν, w031389 R K M (E ^ (2 * e + 2 * degree ν)) (v454453 t ν * y ^ e) :=
  v777704 (by simpa using w028768 p d hy e) fun ν i k => by
    rw [w585104, w717339, mul_right_comm]
    exact (w982918 p d k (ht i)).le p (by omega)

theorem w287321 (K : w870640) [FiniteDimensional ℚ K] {ι : Type} {t : Fin r → A} {f : ι → A} {M : ℕ}
    (h : ∀ a e ν w, w.length ≤ M → R.w324956 w (v454453 t ν * f a ^ e) ∈ K) {p : Polynomial (MvPolynomial (Fin r) ℂ)} (m : w353652 j D p)
    (z : ∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) : ∃ P, w353652 j (Fintype.card (K →ₐ[ℚ] ℂ) * D) P ∧
      (∀ e ν (τ : ℂ ≃+* ℂ), τ ((P.coeff e).coeff ν) = (P.coeff e).coeff ν) ∧
      ∀ a, R.Flat M (P.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t) (f a)) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have l1 : ∀ x, ∀ y ∈ K, (l (x * y) : ℂ) = l x * y := fun x y k => by
    rw [mul_comm x, mul_comm _ y]; exact congrArg Subtype.val (l.map_smul ⟨y, k⟩ x)
  obtain ⟨q, w246276, w733864⟩ : ∃ q : Polynomial (MvPolynomial (Fin r) K), w353652 j D q ∧
      ∀ a, R.Flat M (q.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t) (f a)) := by
    refine ⟨_, w953534 fun i => l ((p.coeff i.1).coeff i.2), fun a w k => ?_⟩
    have e := w884314 (R := R) (j := j) (D := D) (RingHom.id ℂ) t (f a) (fun i => (p.coeff i.1).coeff i.2) w
    rw [← m.eq] at e
    have e' := congrArg (fun x => (K.val : K →+* ℂ) (l x)) (e.symm.trans ((congrArg (R.w324956 w) (z a)).trans ((w197430 R w 0).trans (map_zero _))))
    simp only [map_add, map_sum, map_zero] at e'
    rw [w884314, ← e']
    exact congrArg₂ (· + ·) (congrArg Subtype.val (LinearMap.congr_fun hl ⟨_, by simpa using h a D 0 w k⟩)).symm
      (Finset.sum_congr rfl fun i _ => (l1 _ _ (h a _ _ w k)).symm)
  refine ⟨_, w164291 Finset.univ fun σ : K →ₐ[ℚ] ℂ => w246276.map (σ : K →+* ℂ), fun e ν τ => ?_, fun a => ?_⟩
  · have k : (∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ))).map (MvPolynomial.map τ.toRingHom) =
        ∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ)) := by
      rw [Polynomial.map_prod]
      refine Eq.trans (Finset.prod_congr rfl fun σ _ => ?_) (Function.Bijective.prod_comp
        (e := fun σ : K →ₐ[ℚ] ℂ => τ.toRingHom.toRatAlgHom.comp σ) (Finite.injective_iff_bijective.1 fun σ σ' c =>
          AlgHom.ext fun x => τ.injective (AlgHom.congr_fun c x)) fun σ => q.map (MvPolynomial.map (σ : K →+* ℂ)))
      rw [Polynomial.map_map]
      exact congrArg (fun g => q.map g) (RingHom.ext fun x => MvPolynomial.map_map _ _ x)
    conv_rhs => rw [← k, Polynomial.coeff_map, coeff_map]
    rfl
  · obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun σ : K →ₐ[ℚ] ℂ => q.map (MvPolynomial.map (σ : K →+* ℂ))) (Finset.mem_univ K.val)
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_map, show (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t).comp
      (MvPolynomial.map (K.val : K →+* ℂ)) = eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t from RingHom.ext fun x => eval₂Hom_map_hom _ _ _ x]
    exact w126605 (w733864 a) _

theorem w453116 : w475849 := fun K r _ => by
  obtain ⟨c₀, w942729⟩ := small K
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have pm : w497977 m := by
    rw [hm]
    repeat' first | exact .v011996 | exact .const _ | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨c, hc⟩ : w497977 fun W => m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := by
    repeat' first | exact pm | exact .v011996 | exact .const _ | apply w497977.add | apply w497977.mul
  refine ⟨c + n, fun A _ _ N R ι t f j d M H p h p1 p2 w042049 w182631 => ?_⟩
  obtain ⟨D₁, w109557, D1, hD⟩ := w689697 h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have w636601 := fun a => w793075 (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, w087246, w105579, w358612⟩ := w287321 K (fun a e ν w l => (w636601 a e ν w l).1) ⟨p1, rfl, w042049⟩ w182631
  rw [hn] at w087246
  have w187560 : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ w187560).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at w087246 d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (w899098 r j D).card ≤ m W := by
    rw [hm]; exact w002451.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, w838305, w862646, w023185⟩ := w942729 _ (ι × {w : List (Fin N) // w.length ≤ M}) (w899098 r j D)
    (fun a i => R.w324956 a.2 (v454453 t i.2 * f a.1 ^ i.1)) (fun a => R.w324956 a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (w636601 a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (w636601 a.1 _ _ _ a.2.2).le p0 (by
      have := (w559419.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (w559419.1 k).1
      omega)⟩) (fun i => w105579 _ _) fun a => by
      have := w358612 a.1 _ a.2.2
      rw [w087246.eq, w884314] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y w838305 w862646
  have k := w953534 (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), w135079 (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.v362421, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast w838305) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (w862646 i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.w324956 w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.w324956 w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, w197430, _root_.map_smul, ← w197430, smul_eq_mul]
  have w330657 : Δ * R.w324956 w (f a ^ D) + ∑ i ∈ w899098 r j D, X i * R.w324956 w (v454453 t i.2 * f a ^ i.1) = 0 := w023185 (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), w884314, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← w330657, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (w559419.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring

end w581521.w624951.w497977
