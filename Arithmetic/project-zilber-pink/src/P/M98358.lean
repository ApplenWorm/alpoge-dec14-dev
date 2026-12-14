import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Set ContinuousLinearMap

namespace w585370

section
variable {X Y : Type} {C : w151962 X} {D : w151962 Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : w704041 C d f) : w704041 D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem v179057 (r : X → ℂ) {f : X → ℝ} (h : w704041 C d f) : w704041 (C.v179057 r) d f :=
  pull (C := C) (D := C.v179057 r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : w704041 C d f) : w704041 (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem w443095 (r : X → ℂ) (h : w858669 C d f) : w858669 (C.v179057 r) d f := fun l => v179057 r (h l)
theorem w958999 (h : w858669 C d f) : w858669 (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem w845165 : w858669 (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : w858669 C d f) (h' : d ≤ e := by norm_num) : w858669 C e f := fun l => (h l).mono h'
theorem w220534 (c : ℂ) : w858669 C d fun _ => c := fun _ => (w704041.const _).mono d.zero_le
theorem w811618 (h : w858669 C d f) (h' : ∀ x ∈ C.U, g x = f x) : w858669 C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : w858669 C d f) (h' : w858669 C d g) : w858669 C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem w040872 (h : w858669 C d f) (c : ℂ) : w858669 C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem w534775 (w456038 : v575289) (h : w858669 C d f) (h' : w858669 C e g) : w858669 C (d + e) fun x => f x * g x :=
  (w456038 X C).2.2.2.2.2.2 d e f g h h'
theorem self (w456038 : v575289) (r : X → ℂ) : w858669 (C.v179057 r) 1 r :=
  ((w456038 X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : w151962 ℂ} {r r' : ℂ → ℂ}

theorem v754893 {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem v811181 {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem w107538 (w456038 : v575289) (hs : ∀ z ∈ D.U, w520537 * w763186 z ≠ 0) (hN : w759782 D 10 w926555) (h : w858669 D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', w858669 D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (w520537 * w763186 z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (w520537 * w763186 z)⁻¹ * deriv r z, fun l => ((w456038 ℂ D).2.1 10 w926555 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [w926555, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem v002914 (w475049 : w207047) (hs : ∀ z ∈ D.U, w520537 * w763186 z ≠ 0) (hN : w759782 D 20 w926555)
    (h : ∀ z ∈ D.U, HasDerivAt r (w520537 * w763186 z * r' z) z) (h' : w858669 (D.v179057 r) 20 r') : w759782 (D.v179057 r) 20 w926555 :=
  (w475049.1 ℂ D 20 w926555).2.1 r hN (v811181 hN.smooth.1 h) fun e => w811618 (w040872 h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize w520537 * w763186 z = w at *
    field_simp

theorem v791119 (w484959 : w065889) (w451517 : w207047) (w670006 : w135023) (hs : ∀ z ∈ D.U, w520537 * w763186 z ≠ 0) (hN : w759782 D 20 w926555)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : w704041 (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : w858669 (D.ext ℂ) 30 A) (hB : w858669 (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, w704041 (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (w520537 * w763186 p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : w151962 X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : w759782 C 30 ξ) (h : Monotone b ∧ w763517 (C.v227210 D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      w763517 (C.v227210 (D.v179057 r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (w484959 ℂ ℂ D 20 w926555 (by norm_num) hN).2.1
  have h2 := (w451517.1 _ _ _ _).2.2 2 g h1.smooth hg ((w451517.1 _ _ _ _).1 30 (by norm_num)
    ((w484959 _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [w151962.ext]] at h2
  have h3 : ∀ {d f}, w704041 (D.ext ℂ) d f → w704041 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).v807956 g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).v807956 g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 w911673 c' μ' h7 w376869 w004267 using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), w670006 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (w520537 * w763186 p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (w376869 p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (w004267 p hp.1 hp.2 ζ).1⟩,
      fun e => w811618 (fun l => h3 (add (w040872 hA e.1) (w040872 hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (w911673 p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (w376869 p hp.1 hp.2).fderiv ▸ (w004267 p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      v754893 (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(w004267 _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem w596958 {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end w585370

open w585370

theorem w586785 : w847787 → v575289 → w849272 → w245845 → w065889 → w207047 → w135023 → w585370 := by
  rintro ⟨w271445, -⟩ w456038 - w091031 w484959 w451517 w670006 D ⟨hU, hB, hN, p2, w042049, w253539, lam, w952561, a, g, w087246, w105579, w358612, d1, d2, hg, H⟩
  replace w271445 := fun z hz => w271445 z (hU hz)
  have t0 : w520537 ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (w271445 z hz).1
  have hO := hN.smooth.1
  have w702372 := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, w590009, w916073⟩ := w107538 w456038 hs hN w087246 d1
  obtain ⟨Λ, w905631, w820663⟩ := w107538 w456038 hs hN w105579 d2
  obtain ⟨Λ', w923337, w494491⟩ := w107538 w456038 hs hN w358612 ((d2.inv w702372).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have w649985 := fun z hz => (w271445 z hz).2.2.2.2.1
  have w678882 := fun z hz => (w271445 z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (v153280 z - w253539 z) * w952561 z := ⟨_, rfl⟩
  have w575353 : ∀ z ∈ D.U, v153280 z = w253539 z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := w534775 w456038 (w443095 r w105579) (self w456038 r)
  have r2 : w858669 (D.v179057 r) 3 v153280 := w811618 (add (mono (w443095 r w087246)) r1) w575353
  have w080042 : ∀ z ∈ D.U, HasDerivAt r (w520537 * w763186 z * ((-1 / 12 * (v153280 z * v153280 z + v113116 z) + -1 * Y z) * w952561 z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((w678882 z hz).fun_sub (w916073 z hz)).fun_mul (w494491 z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (w575353 z hz)]; ring)
  have w624511 : ∀ z ∈ D.U, HasDerivAt (fun z => (w763186 z)⁻¹) (w520537 * w763186 z * (-1 / 6 * ((w763186 z)⁻¹ * v153280 z))) z :=
    fun z hz => ((w649985 z hz).fun_inv (w271445 z hz).1).congr_deriv (by have := (w271445 z hz).1; field_simp)
  have w314287 := (w451517.1 _ _ _ _).1 20 (by norm_num) hN
  have w966260 := v002914 w451517 hs w314287 w080042 (mono (add (mono (w534775 w456038 (add (mono (w040872 (add (w534775 w456038 r2 r2)
    (mono (w443095 r p2))) _)) (w040872 (w443095 r w590009) _)) (w443095 r w358612))) (w534775 w456038 r1 (w443095 r w923337))))
  have N2 := v002914 w451517 (D := D.v179057 r) hs w966260 w624511 (mono (w040872 (w534775 w456038 (self w456038 _) (w443095 _ r2)) _))
  have w447294 := v002914 w451517 (D := (D.v179057 r).v179057 fun z => (w763186 z)⁻¹) (r := id) (r' := fun z => w520537⁻¹ * (w763186 z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (w040872 (w443095 _ (self w456038 _)) _))
  have w886459 := self w456038 (C := ((D.v179057 r).v179057 fun z => (w763186 z)⁻¹).v179057 id) w763186
  have w407511 := w534775 w456038 w886459 (w443095 _ (w443095 _ (w443095 _ r2)))
  have w215507 := w443095 id (self w456038 (C := D.v179057 r) fun z => (w763186 z)⁻¹)
  have w550863 := w534775 w456038 w215507 (w534775 w456038 w215507 w215507)
  have w979360 : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((w456038 ℂ D).1 hN.smooth ℝ 2 _ (((w456038 ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (v811181 hO h).comp contDiffOn_fst fun _ h => h.1
  have w459056 : ∀ z ∈ D.U, w520537 * w763186 z * (w763186 z * v153280 z / 6) = w763186 z * (w520537 * w188036 z / 6) := fun z hz => by
    rw [v153280, mul_div_cancel₀ _ (w271445 z hz).1]; ring
  refine ⟨(((D.v179057 r).v179057 fun z => (w763186 z)⁻¹).v179057 id).v179057 w763186, rfl, (w451517.1 _ _ _ _).1 30 (by norm_num) (v002914 w451517
      hs w447294 w649985 (mono (w811618 (w040872 w407511 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (w443095 _ (self w456038 _)),
    mono (w811618 w407511 fun z hz => (mul_div_cancel₀ _ (w271445 z hz).1).symm),
    mono (w811618 (w534775 w456038 (w534775 w456038 w886459 w886459) (w443095 _ (w443095 _ (w443095 _ (w443095 _ p2))))) fun z hz => by
      have := (w271445 z hz).1; rw [v113116]; field_simp),
    mono (w811618 (w534775 w456038 (w534775 w456038 w886459 (w534775 w456038 w886459 w886459)) (w443095 _ (w443095 _ (w443095 _ (w443095 _ w042049))))) fun z hz => by
      have := (w271445 z hz).1; rw [w731638]; field_simp),
    w811618 (w443095 _ (w534775 w456038 w550863 w550863)) fun z hz => by rw [← (w271445 z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖w520537 / 12‖ ≤ 1 := by
    simp [w520537, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - w520537 / 12 * ((p.1 - a) * w763186 p.1 * lam p.1 * p.2 -
      (p.1 - a) * w763186 p.1 * (v153280 p.1 - w253539 p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (w575353 _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (w649985 z hz)).fun_mul (w820663 z hz)
  have w074002 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (w649985 z hz)).fun_mul
    ((w678882 z hz).fun_sub (w916073 z hz))
  have y2 := add (mono (w958999 w087246)) (w534775 w456038 (w958999 w105579) w845165)
  have K1 := v791119 w484959 w451517 w670006 hs w314287 (v811181 hO w080042) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((w704041.const 1).mono zero_le_two).add ((w704041.const _).mul (((w845165 Complex.reCLM).mul
      (w845165 Complex.reCLM)).add ((w845165 Complex.imCLM).mul (w845165 Complex.imCLM)))))
    (μ := fun p => w520537 / 12 * w763186 p.1 * ((1 - w520537 / 12 * ((p.1 - a) * w763186 p.1 * lam p.1 * p.2 -
      (p.1 - a) * w763186 p.1 * (v153280 p.1 - w253539 p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := w520537 / 12)).mul (cf w649985)).mul (((cf w916073).add ((cf w820663).mul contDiffOn_snd)).sub
      (cf w678882))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf w074002)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (w958999 w590009)) (mono (w534775 w456038 (w958999 w905631) w845165)))
      (mono (w040872 (add (w534775 w456038 y2 y2) (mono (w958999 p2))) 12⁻¹))) (mono (w958999 w105579)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono w845165 one_le_two Complex.reCLM) (Fin.cases (mono w845165 one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (w271445 _ h1).1
      have w911673 := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (w074002 _ h1))).const_mul (w520537 / 12)).const_sub 1
      have h7 := (F (w649985 _ h1)).const_mul (w520537 / 12)
      have w376869 := (hasDerivAt_inv h4).comp_hasFDerivAt p w911673
      have w004267 := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p w911673
      have w754179 := (h7.fun_mul (((F (w916073 _ h1)).fun_add ((F (w820663 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (w678882 _ h1)))).fun_mul w376869
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), w702372 _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, w754179, (h7.fun_mul w004267 :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - w520537 / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (w074002 _ h1).deriv, w459056 _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, w979360 _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (w596958 hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← w575353 z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := v791119 w484959 w451517 w670006 (D := D.v179057 r) hs w966260 (v811181 hO w624511) ((w704041.const 1).mono zero_le_two)
    (μ := fun p => w763186 p.1) ((contDiffOn_snd.mul (cf w649985)).sub (contDiffOn_const (c := 1)))
    (mono (w040872 (w534775 w456038 w845165 (w958999 r2)) 6⁻¹)) (w220534 1) (by norm_num) (fun i => ext (v179057 r (hg i)))
    (fun p h1 _ => ⟨(w271445 _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (w649985 _ h1))).sub_const 1, F (w649985 _ h1), fun ζ => ⟨by simp; ring, by
        simp only [w979360 _ p h1, w459056 _ h1, smul_apply, smul_eq_mul, mul_assoc (w763186 _), mul_div_cancel_left₀ _ (w271445 _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (w271445 z hz).1)⟩) hC K1
  have w513889 := v791119 w484959 w451517 w670006 (D := (D.v179057 r).v179057 fun z => (w763186 z)⁻¹) hs N2 contDiffOn_id
    ((w704041.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (w040872 (w958999 (self w456038 _)) (-w520537⁻¹))) (w220534 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have w961996 := (w091031 _ _ _ 2 ((w484959 X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((w451517.1 _ _ _ _).1 30 (by norm_num)
    w447294)).1.smooth).1 (fun p => w763186 p.2) _ ((v811181 hO w649985).comp contDiffOn_snd fun _ h => h.2)
    (add (w534775 w456038 (w958999 (f := fun p : X × ℂ => (w763186 p.2)⁻¹) fun l => pull (D := C.v227210 _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (w215507 l)) w845165)
      (w220534 (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (w271445 _ hp.2).1),
        v754893 (inv_ne_zero (w271445 _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (w763186 p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) w513889.2
  rw [show ∀ D : w151962 ℂ, C.v227210 (D.v179057 w763186) = (C.v227210 D).v179057 fun p => w763186 p.2 from fun D => congrArg (w151962.mk _)
    (Set.ext fun h => by simp [w151962.v179057, w151962.v227210, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z w512847 => (w961996 M W h V F hF Z w512847).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (w585370.up e0 e1)
  have w694113 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (w585370.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) w694113) 4).trans ?_)
    (hb ((w585370.up e0 w694113).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end w160848.K
