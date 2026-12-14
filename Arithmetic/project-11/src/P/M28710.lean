import P.M62208
import P.M97179

section

noncomputable section
namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 w439130.V.w704960.w018697

namespace w360650

theorem w338091 {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem w734921 {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    w578634 e v (MvPolynomial.C k * f) = (k : A) * w578634 e v f := by
  unfold w578634
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem w187198 {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    w578634 y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [w179356.w018697.w533547.w905610]
  simp only [w734921, w179356.w018697.w533547.w123898]

theorem w165132 {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem w005326 {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end w360650

open w360650 in
theorem w555655 : w360650 := by
  intro w050328 w050904 w083506 w910960 B c d n m Φ π z ξ hnB hc w557112 hz hd v w573381
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have w633376 : 0 < B := by omega
  have w541066 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero w541066.ne' (pow_ne_zero _ w633376.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have w459184 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, w959335, hinj, hsplit⟩ := w083506 (z 0) d w459184 hd
  obtain ⟨zc, w100591⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (w959335 a) := ⟨_, rfl⟩
  have w831698 : ∀ a, zc a = τ (w959335 a) := fun a => by rw [w100591]
  have w475855 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have w979665 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← w979665, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, w831698]
  have w488666 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, w475855]
    exact w179356.w018697.w533547.w569602 zc a
  have w379563 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply w179356.w018697.w533547.w018775
    rw [← w475855, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io w152338 using w379563
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (w488666 a)
  choose w555825 w246939 using hcz
  have w679872 : Function.Injective zc := by rw [w100591]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective w555825 := fun a a' h => w679872 (by rw [← w246939, ← w246939, h])
    simpa using Fintype.card_le_of_injective w555825 this
  have w600512 : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible w459184).separable
  obtain ⟨R, hR⟩ := w050904 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have w633161 : w117464 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc w475855
  have w061127 : v716576 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [v716576]
    rw [← w475855, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have w633948 : v716576 w959335 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [v716576]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have w419629 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, w152338]
  set w := NormedField.toAbsoluteValue ℂ with w381514
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have w123776 : w733139 w B (1 / B) := (w050328 B w633376).1
  set Λ : ℝ := 1 / c with w629838
  have hΛ : 0 ≤ Λ := by positivity
  have w283885 : Λ < 1 := by rw [w629838, div_lt_one (by linarith)]; exact hcR
  have w036682 : ∀ i, w (w578634 (v716576 zc) (w117464 zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (v716576 zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := w573381 i
    have e₁ : w578634 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((w578634 (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := w179356.w018697.w533547.w392118 (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            w179356.w018697.w533547.v713420 (Rat.castHom ℂ) _ (ξ i)
    rw [w061127, w633161, e₁, e₂, hw, hw, w179356.w018697.w533547.v538907,
        w179356.w018697.w533547.v538907]
    have h₂ : ((c : ℚ) : ℝ) * |((w578634 (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [w629838, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have w423081 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with w821520
    have w605702 : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [w821520, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have w107972 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [w338091, w821520, ← w165132 S io zc]
      simp only [w152338]
      exact hz.fibre a'
    have w789970 : w578634 zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [w187198, w821520, ← w165132 S io β]
    by_contra w713276
    rw [← w789970] at w713276
    have h₁ := w557112.2 lam w605702 ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / w578634 zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) w123776 w679872 hΛ w036682
      (by rw [w107972, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ w713276, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast w633376.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have w217862 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have w605702 : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [w338091, w005326, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← w246939 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (w555825 a)
    have h₁ := w557112.2 (fun b => if b = a then (1 : ℤ) else 0) w605702 ℂ w
        (1 / B) Λ zc β _ w123776 w679872 hΛ w036682 hle
    rw [w187198, w005326, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, w152338 0⟩
  have w369606 : ∀ b, IsIntegral ℤ (w959335 b) := by
    intro b
    have w512847 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (w959335 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact w179356.w018697.w533547.w569602 w959335 b
    rw [hP, w512847, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have w062432 : w290609.w795069 m (τ (w959335 a₀)) := by rw [← w831698, ha₀]; exact hz.radical
  have w800877 : w613172 B 1 ξ := ⟨w557112.1, fun lam hl => w557112.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := w910960 B d m F Φ τ w959335 R
      (fun i : Fin d => P.coeff i) v a₀ ξ w600512 w800877 hinj w369606 w062432 w633948
    (hR F w959335 hsplit) fun i => (w573381 i).2
  have w784561 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have w140992 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [w784561, ← ha₀, w831698]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, w179356.w018697.w533547.w830640]
  have w652203 : w290609.w185045 π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [w784561, ← Finset.mul_sum, ← w419629, w423081 a', mul_zero]
  have w977205 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have w860707 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [w784561, norm_mul, Complex.norm_natCast, w419629]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (w217862 _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [w629838]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr w860707) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ w140992 w652203 w977205
  rw [w784561, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (w488666 a)
  funext i
  have := congrFun w633161 i
  rw [hβ₀, w179356.w018697.w533547.w296019, Pi.zero_apply] at this
  exact_mod_cast this.symm

end w403962.w179356.v298554
