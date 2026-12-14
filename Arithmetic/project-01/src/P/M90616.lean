import P.M18148
import P.M77072
set_option autoImplicit false

open MvPolynomial NumberField w341306

namespace w675311
namespace w314480
open w341306.w493630 w406144

attribute [local irreducible] w141595 w770926 w547636

theorem v187697 (w582664 : w800738) (gg : w202802) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K]
    (x : w141595 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (w951349 : ¬ w371974 n d a b (w770926 x)) :
    ∃ u : MvPolynomial (w141595 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : w141595 s N d → F),
      (∀ P : MvPolynomial (w141595 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ w371974 n d a b (w770926 y) := by
  let f : MvPolynomial (w141595 s N d) ℚ →+* K := (aeval x : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (w770926 fun α => Ideal.Quotient.mk _ (X α))
    ((w582664 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ w684624 y h ne p => w951349 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne (by
    rw [w187845]
    exact (congrArg (fun t : w141595 s N d → F => w371974 n d a b (w770926 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [w187845] at r
  exact (congrArg (fun t : w141595 s N d → K => w371974 n d a b (w770926 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem w067924 {K ι : Type} [Field K] [CharZero K] {p : ℕ} {x : ι → K} (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (τ : Fin p → K) :
    ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ ∀ a, aeval x (w a) = aeval x u * τ a := by
  have h : ∀ a, ∃ P Q : MvPolynomial ι ℚ, aeval x Q ≠ 0 ∧ aeval x P = aeval x Q * τ a := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (τ a)).1 (top.ge trivial)
    by_cases z : aeval x Q = 0
    · exact ⟨0, 1, by simp, by rw [e, z, div_zero, mul_zero, map_zero]⟩
    · exact ⟨P, Q, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose P Q q0 e using h
  refine ⟨∏ a, Q a, fun a => P a * ∏ i ∈ Finset.univ.erase a, Q i, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => q0 a
  · rw [← Finset.mul_prod_erase _ Q (Finset.mem_univ a), map_mul, map_mul, e, mul_right_comm]

theorem v840495 (sh : w144199) {F : Type} [Field F] [NumberField F] {S : ℝ} (S1 : 1 ≤ S) {y : F} (h : v074912 S y) :
    Height.logHeight₁ y ≤ 3 * Module.finrank ℚ F * Real.log S := by
  obtain ⟨⟨b, w277002, w826752, i⟩, c⟩ := h
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have n : ∀ ι : F →+* ℂ, ‖ι (b : F)‖ ≤ S := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have h1 := (sh F b).2.1 S S1 ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)), n⟩
  have h2 := (sh F (b * y)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (n ι) (c ι) (norm_nonneg _) (zero_le_one.trans S1)⟩
  have h3 := Height.logHeight₁_mul_le (b : F)⁻¹ (b * y)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 w277002.ne'), Height.logHeight₁_inv] at h3
  rw [Real.log_mul S0 S0] at h2
  linarith

theorem v558972 {T b : ℕ} {H : ℝ} (H1 : 1 ≤ H) : 1 ≤ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ∧ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ^ b ≤ H := by
  have l := Real.log_nonneg H1
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le H1), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end w314480
open w406144 w341306.w493630

theorem w918961 : v119115 → w230302 → w068365 → w391719 := by
  intro o fb w456816 s N n d a b r J a0 w277002
  have w582664 := o.w547636
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, w113447⟩ := elim w582664 o.w561891 s N (N - (n + 1)) d
  obtain ⟨c, hc⟩ := o.w208809 (w141595 s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → w371974 n d a b (w770926 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → w966096 (N - (n + 1)) d O (w770926 y)) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, v074912 (H ^ J c₀) ((w770926 y).coeff α)) → w216535 c₀ (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c * H) (w770926 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨c₀, w702372, h⟩ := h hr M M0 p go
      refine ⟨c₀, w702372.trans le, fun H H1 sz => ?_⟩
      obtain ⟨L, _, _, _, γ, l, z⟩ := h H H1 sz
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l, fun α => w097175 (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (zero_le_one.trans H1)) (z α)⟩) (by
    intro K _ _ x top
    by_cases w322294 : w371974 n d a b (w770926 x)
    swap
    · obtain ⟨u, u0, h⟩ := w314480.v187697 w582664 o.w532098 x top w322294
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, w654060]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, v509008 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, π, g, ind, w085608, al, fr⟩ := fb s N n d a b K (w770926 x) _ a0 w277002 w322294 ((Set.toFinite _).image _) fun T u O o v => ⟨w770926 x, 1,
      (w113447 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (w582664 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw⟩ := w314480.w067924 top τ
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := o.w809924 s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (w141595 s N d) * (3 * r * J b') := ⟨_, rfl⟩
    obtain ⟨u', a', w780697, h1⟩ := w456816 K _ q p m x ψ τ π top ind w085608 (fun O o => by simpa only [tt O o] using fr O o) u₀ w r (T * b') hw
    obtain ⟨c, w756057, h3⟩ := v952775 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 w780697) u0, fun F _ _ y h ne hr M M0 _ go => ⟨b', w756057, fun H H1 sz => ?_⟩⟩
    rw [map_mul, map_mul] at ne
    obtain ⟨H', H2, l1, w079641⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨e1, e2⟩ := w314480.v558972 (T := T) (b := b') H1
    have w942729 : ∑ i, Height.logHeight₁ (y i) ≤ T * Real.log H := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * r * Real.log (H ^ J b')) fun i _ => ?_).trans (le_of_eq ?_)
      · have := w314480.v840495 o.w988942 (one_le_pow₀ H1) (sz i.1)
        rwa [((w582664 s N F 0).2.2.2.2.1 d y).2 i, hr] at this
      · rw [hT, Real.log_pow, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y _ hr (one_le_mul_of_one_le_of_one_le H2 e1) h
      (by rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne)) fun j => w097175 (by
        have k := (h1 F y M hr M0 h (by rw [map_mul]; exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))
          (fun O v => (w113447 F O y).1 (go O v)) j).trans (add_le_add le_rfl (div_le_div_of_nonneg_right w942729 (by positivity)))
        have w475049 := l1 _ (sub_le_iff_le_add.2 k)
        rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at w475049) (o.w988942 F _).1
    refine ⟨L, _, ‹_›, _, g', rk, fun α => w097175 ?_ (z' α)⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul w079641 e2 (by positivity) (by positivity))
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : w141595 s N d → K, w770926 y = F := ⟨_, ((w582664 s N K F).2.2.2.1 d p.w248965).2.2.2⟩
  exact hc K y hr M M0 p go
end w675311
