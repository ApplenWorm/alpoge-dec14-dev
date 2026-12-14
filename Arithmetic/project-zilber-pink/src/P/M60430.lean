import P.M00159
import P.M36673
import P.M87801
import P.M95184
import P.M19542
import P.M63649
import P.M96409
import P.M87296
import P.M57080

set_option autoImplicit false
noncomputable section
namespace w399838.B
open Matrix Complex w581521 MvPolynomial
open w810138 (w300491 w529675 w499241 w814753 w006465 w816164 w344779 den w550940 w465531 w146316)
open v805736.w190024 (w378406 w296050 w697568 w338197)
open w926680 (w385834 w801339)
open w581521.w964983 (v930430 v376252)
variable {g M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

theorem v818318 (l : w816164 g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ w499241 g,
    1 ≤ C₁ * (‖w814753 M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖w814753 M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖w344779 M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖w814753 M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, w858269, hB⟩ := w296050 (g := g) w810138.w314442 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (w810138.w542662 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, w747348, w583709⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖w814753 M τ‖ ^ 4 * (τ.map im).det = ‖w814753 M (w810138.v089970 γ.1 τ)‖ ^ 4 * ((w810138.v089970 γ.1 τ).map im).det := by
    rw [← (w378406 (v805736.w696799.w950836 w550940) γ t).2.2, pow_mul ‖w814753 M (w810138.v089970 γ.1 τ)‖ 2 2, (w146316 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) w747348)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) w583709 r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, w097175⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := w097175 τ t
    have w617143 : ∀ i, ‖w814753 M (w810138.v089970 γ.1 τ) (π i)‖ = ‖s‖ * ‖w814753 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have w020316 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, w617143, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at w020316
    have w209388 : δ ≤ ‖s‖ * ‖w814753 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (w617143 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [w344779, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le w209388 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (w020316.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem w897563 (l : w816164 g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (w529675 g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ w499241 g, ‖eval (w814753 M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, w042049, δ0, s⟩ := v818318 l
  obtain ⟨C, hC⟩ := ((w146316 g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := w697568 δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (w814753 M τ) (∏ i ∈ T, X i) = w344779 M T τ by simp [w344779], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖w814753 M τ‖ ^ 4 ^ g * (C * ‖w814753 M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖w814753 M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : w063846} {τ : w295602 D.n ℝ → w300491 g} {p b : ℕ} {𝒥 : w295602 D.n ℝ → ℂ} (w456816 : w385834 D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ w499241 g)
theorem w035235 {y : w295602 D.n ℝ} (u : y ∈ D.X) : y ∈ W.w409063 D (W.w093127 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include w456816 m
theorem w713648 : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det :=
  w456816.w225675.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (w035235 u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem w413931 {u : w300491 g → ℂ} (h : w810138.w131941 u) : D.w750543 fun y => u (τ y) := by
  choose f a e using w456816.w499379.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (w035235 v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ w499241 g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem w498757 (l : w816164 g M 𝒯) (h3 : 3 ∣ M) (w779527 : Even b) (w841755 : w801339 g M b) {γ δ} (v : δ ∈ w006465 g M) (t : w594461 τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : w814753 M (w810138.v089970 δ.1 (τ y)) = s • w814753 M (τ y)) : s ^ (2 * b) * 𝒥 (v089970 γ y) ^ b = D.w825404 (v930430 D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : w926680.w277309 γ * 1 = 1 * w926680.w277309 γ := (mul_one _).trans (one_mul _).symm
  rw [w841755 δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.w602365 δ v with h | h
  · rw [← w456816.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (w035235 u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← w456816.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [w810138.v089970, w810138.v089970, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((w465531 g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (w035235 u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, w779527.neg_one_pow, one_pow, one_mul, mul_comm]
omit w456816 m

theorem w084376 (lv : F.w249175) {Λ} (h : w156585 τ M Λ) : Λ ≤ D.w499190 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => v568754.w648609 lv (v568754.v905798 lv v.2.1)

theorem w877883 (lv : F.w249175) : w105756 := by
  rintro w318025 D g _ c τ M 𝒯 Λ p b 𝒥 w384715 l h3 la - w277002 w779527 w841755 w456816 ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (w384715 y u).1.1
  obtain ⟨C, C0, hC⟩ := w713648 w456816 m
  obtain ⟨st, -, -, -, -, -, -, w975834⟩ := w146316 g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), w232148 D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (w814753 M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = w283547 D f := fun P hP T hT => by
    obtain ⟨k, w456038, w475049⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := w897563 l hT w475049
    have a := w975834 _ _ ((w338197 l hT).mul w475049)
    refine ((w318025 D Λ (w084376 lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (w814753 M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (v568754.w499379 D).mul_mem ((v568754.w499379 D).pow_mem (w413931 w456816 m a.w499379) _)
      ((v568754.w499379 D).pow_mem w456816.w499379.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero w277002.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (v568754.w893910 lv t.1 u)) s ((congrArg (w814753 M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (w498757 w456816 m l h3 w779527 w841755 w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (w814753 M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (w814753 M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.w344779 _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem w317965 (lv : F.w249175) (fr : v568754.w640954) (w715738 : w174642.w188430) (w676138 : w174642.w846000) : w408680 := by
  intro w318025 D g _ c τ M 𝒯 Λ p b 𝒥 w384715 l h3 la p0 w277002 w779527 w841755 w456816 k f₀ hf
  have m := fun y u => (w384715 y u).1.1
  obtain ⟨C, C0, hC⟩ := w713648 w456816 m
  obtain ⟨f, f1, f2, ⟨C₀, w207706⟩, w816711⟩ := (w318025 D Λ (w084376 lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.w750543 fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (v568754.w499379 D).mul_mem ((v568754.w499379 D).pow_mem f1 _)
    (v568754.w433509 ((v568754.w499379 D).pow_mem w456816.w499379.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, w464246, -, h⟩ := fr D
  obtain ⟨B, _, _, w747348, -, -, w583709⟩ := w676138 _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (w583709 _ _ (w384715 y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ w810138.v232593 c.v674267, ∃ y ∈ D.X, τ y = σ := fun σ u => (w715738 _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (w550940 g).2.1 (m y v.1) u.1 ((w384715 y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((w464246 _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (w747348 i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (w146316 g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := v568754.w893910 lv t.1 v
    have e2 := congrArg (· ^ k) (w498757 w456816 m l h3 w779527 w841755 w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := v818318 l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have w586492 : 0 ≤ v376252 D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((w207706 y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * v376252 D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, w816711, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 w277002).ne']
    exact (and_iff_right u).symm
end w399838.B
