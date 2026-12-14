import P.M66035
import P.M76490
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005

theorem w432297 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : w063846} {x h : w295602 D.n ℝ} {f : w295602 D.n ℝ → ℂ} {k M : ℕ} {P : w473129 D.n} {T : ℝ}
theorem w315590 (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, w676976 D x P T → ∃ γ ∈ D.w499190 M, ‖v089970 γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have w064955 : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := v500975 le_rfl t (A := {p : w295602 D.n ℝ × w473129 D.n // w676976 D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ w064955.ne')).trans_le (Int.emod_lt_of_pos _ w064955).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + w221971 D.n) * ‖w007793 a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨w206181 g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : w295602 D.n ℝ × w473129 D.n // w676976 D p.1 p.2 T} => ∑ i, T ^ (D.n + w221971 D.n) * ‖w007793 a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (w877969 ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (w007793 a.1.2).sum_repr (v089970 _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (w957068 x i)).trans_le (w085426 t (s.w074208 le_rfl ((w544884 (L.w915505 s.1)).trans (w548571 le_rfl t)) i) le_rfl)
theorem w509580 (h : D.w387038 M k f) {γ} (i : γ ∈ D.w499190 M) (m : x ∈ D.X) : w225675 D k f (v089970 γ x) = w225675 D k f x :=
  w191001 (w206181 i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem w812794 (T : ℝ) (M0 : 0 < M) (h : D.w387038 M k f) : ∃ C, ∀ x P, w676976 D x P T → w225675 D k f x ≤ C := by
  obtain ⟨R, r⟩ := w315590 (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := w964983.P.w893910 (w206181 i) s.1
  exact (w509580 h i s.1).ge.trans ((w847700 m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem w362792 (s : w676976 D x P T) {Z : w295602 D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : w277091 Z *ᵥ x ∈ D.X) :
    w676976 D (w277091 Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := w130284 s.1
  have w873201 := (C.w374192 Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have w450000 := w544884 (L.w915505 s.1)
  have w456038 := (C.v840495 Z x).trans (mul_le_mul z w450000 (C.w374192 x) w873201)
  have w475049 := (C.v840495 Z _).trans (mul_le_mul z w456038 (C.w374192 _) w873201)
  have w303567 := C.w639026 (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← w221752, N.A.w857025] at w303567
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (v387518 C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.w374192 _)
    (by positivity))⟩
  linarith [C.w639026 x ⁅Z, x⁆, mul_nonneg w873201 n0, mul_nonneg w873201 (mul_nonneg w873201 n0)]
theorem w426219 (T ρ : ℝ) (M0 : 0 < M) (h : D.w387038 M k f) : ∃ C, ∀ x P (a : D.w498032) c (s : ℝ), w676976 D x P T →
    (∀ j, 𝐐[D, x] (w283547 (a.N j)) (w283547 (a.N j)) ≤ ρ) → ‖w146112 a c k f x s‖ ^ 2 * v376252 D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := w812794 ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have w064955 : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, w731638⟩ := w868153 w109143 a M fun j => ⌊s * c j / (2 * M)⌋
  have t := w018793 a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (w354353 w109143 S.1 (w667625 _ _ _) t (w611667 g2).1).1 ((w611667 g2).2.2 _ t.1)
  rw [show v930430 D γ * G a _ _ = G a c s by
    rw [w731638, G, G, ← (w109143 D).2.1]
    exact congrArg (fun z => D.e2 (a.w366591 z)) (funext fun j => by simp only [v337716, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := w568782 (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, w971189, w509580 h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ w923726 (b _ P (w362792 S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((w130284 S.1).w647654 (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.w857025]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ w064955) (Int.sub_floor_div_mul_lt _ w064955).le 2)
    ((q j).trans (le_abs_self ρ)) ((w130284 S.1).w374192 _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem w185579 {a : D.w498032} {c : w295602 a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, w165337 D (G a c ζ) x y) (hf : f ∈ D.w414667) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖w146112 a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (v990159 D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ w350410).2.2.2.2
  obtain ⟨B, b, w858269, hB⟩ := w964983.Y.w354482 a v990159
  have w586492 := w820551 hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖v337716 c‖) ^ b) ^ 2 / v376252 D x) ^ e / v376252 D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have w456038 := w287314 hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, w971189] at w456038
  have w475049 : ‖w146112 a c k f x ζ‖ * v376252 D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← w568782 hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ w586492.le (w425330 hx)) two_ne_zero).trans
      (pow_le_pow_left₀ w586492.le w456038 k)) (sq_nonneg _)) w923726).2.trans (w847700 t.1)
  have w303567 := (hB (ζ • v337716 c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • v337716 c‖ ≤ (1 + ‖v337716 c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (v337716 c)]) b) w858269)
  have w824431 : ‖y‖ ≤ C * (B * (1 + ‖v337716 c‖) ^ b) ^ 2 / v376252 D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w586492, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left w456038 (norm_nonneg y)).trans ?_
    rw [← w915672 hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) w303567 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact w475049.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem w038768 (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → w295602 D.n ℝ) (Y : w295602 D.n ℝ), Lie.w387038 D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.w062698 (I • v337716 Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.w062698 (I • v337716 (σ • Y)) x y := by
  obtain ⟨s, e, l, -, w823203, o', t2⟩ := w221325 D x hx h m
  have p := w915505 hx
  have o : w835098 D.L x e := ⟨o'.w067924, o'.w433116, o'.sl2⟩
  obtain rfl : h = w357067 D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [v054026, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => v054026 D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(w823203 a).1, fun z => (w823203 a).2 ?_,
    w763981.2 (w811835 p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.v452230 a, z, w611040, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.w670830 p, mulVec_sub, o.v452230, o.w586272 p, mulVec_sub, mulVec_neg, o.v452230,
      o.w586272 p, neg_neg]
  · have := o.v674267 p (Pi.single a 1) (Pi.single a' 1)
    rwa [w633345, w633345] at this
  · rw [Lie.w059037, Lie.w059037, o.w670830 p, mulVec_sub, o.v799816 d, o.w860665 p d, sub_self]
  · have := o.w281521 p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [w357067, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.v501544 fun _ => 1
    simp only [w357067, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := w240553 (w396750 p) ((w434698 (e := e) p l).sym p)
    have a := o.v987712 p _ c Real.exp
    simp only [← (w623490 c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert w712743 D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, w253539, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.w456816 D x = w178655 D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, w712743 D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (w823203 i).1.le))]⟩
omit hx

theorem w173253 (w036286 : w767859) : w944365 := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, w036286⟩ := w036286 D.n
  obtain ⟨C, b⟩ := w426219 T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := w659545 S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := w038768 hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (w036286 D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, w249891 a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : w165337 D (G a c I) x y := by rw [G, w345340, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, w165337 D (G a c ζ) x y := fun ζ z => w005637 hx (by
    rw [G, w345340, show (I * ζ.im) • v337716 (w249891 a c) = I • v337716 (ζ.im • w249891 a c) from funext fun i => by simp [v337716, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := w185579 (k := k) hx u hf.1
  have w586492 := w820551 hx
  have w450000 := fun s => b x P a c s K fun j => w564210 x _ ▸ a2 j
  have w456038 := pow_le_pow_left₀ (norm_nonneg _) (w432297 (M := √(C / v376252 D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (w899878 hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (w450000 s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (w450000 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at w456038
  have w475049 := w810220 hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at w475049
  have w303567 := w256488 hx t
  have w575353 : 0 ≤ w687699 D y x := div_nonneg (mul_pos (w820551 t.1) w586492).le (sq_nonneg _)
  have w824431 : ‖w495851 a c x (I * (2 * I.im : ℝ))‖ * w687699 D y x ≤ v376252 D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, w303567, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w475049 2) w586492.le) (pow_pos (norm_pos_iff.2 (w061174 hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← w568782 hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w824431 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right w456038 (by positivity)

end w581521.w926680.H
