import P.M88220
import P.M41329

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open w439130.V.w618655

namespace w533547

theorem v713420 {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w392118 {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : w578634 (φ ∘ e) (φ ∘ v) f = φ (w578634 e v f) := by
  simp only [w578634, map_sum, map_mul, v713420, Function.comp_apply]

theorem w123898 {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    w578634 e v (MvPolynomial.X j) = v j := by
  unfold w578634
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem w905610 {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : w578634 e v (∑ i ∈ s, f i) = ∑ i ∈ s, w578634 e v (f i) := by
  simp only [w578634, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem w354837 {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : w385166 M e v f) (hM : M' ∣ M) : w385166 M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem w414049 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.v073861 (i := 1) (show g + 2 ≤ G^[1] g from h.w188650 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.v904578 (h.v435866 h₁) (h.v049081 h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.v269580 (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem w018775 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem w569602 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem w830640 {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem v538907 (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem w296019 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : w018697.w117464 z 0 = 0 := by
  funext i
  simp [w018697.w117464]

end w533547

open w533547 in
theorem w424420 : w018697.w533547 := by
  intro w727006 w050328 w050904 w083506 G G' hG w268477 w910960 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v w573381
  set B := G (g + 2) with hB
  obtain ⟨w896707, w037285⟩ := w414049 hG g
  have w633376 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.w188650 (g + 2))
  have w089657 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.w188650 (g + 2); omega) w896707
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have w459184 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, w959335, hinj, hsplit⟩ := w083506 (z 0) d w459184 rfl
  obtain ⟨zc, w100591⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (w959335 a) := ⟨_, rfl⟩
  have w831698 : ∀ a, zc a = τ (w959335 a) := fun a => by rw [w100591]
  have w475855 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have w979665 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← w979665, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, w831698]
  have w488666 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, w475855]
    exact w569602 zc a
  have w379563 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply w018775
    rw [← w475855, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io w152338 using w379563
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (w488666 a)
  choose w555825 w246939 using hcz
  have w679872 : Function.Injective zc := by rw [w100591]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective w555825 := fun a a' h => w679872 (by rw [← w246939, ← w246939, h])
    simpa using Fintype.card_le_of_injective w555825 this
  have w375690 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible w459184).separable
  obtain ⟨R, hR⟩ := w050904 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have w633161 : w018697.w117464 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc w475855
  have w061127 : w018697.v716576 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [w018697.v716576]
    rw [← w475855, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have w633948 : w018697.v716576 w959335 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [w018697.v716576]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have w419629 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, w152338]
  set w := NormedField.toAbsoluteValue ℂ with w381514
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have w123776 : w018697.w733139 w B (1 / B) := (w050328 B w633376).1
  set Λ : ℝ := 1 / G' g with w629838
  have hΛ : 0 ≤ Λ := by positivity
  have w283885 : Λ < 1 := by rw [w629838, div_lt_one (by linarith)]; exact w089657
  have w036682 : ∀ f, v992012 B f →
      w (w578634 (w018697.v716576 zc) (w018697.w117464 zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (w018697.v716576 zc) f) := by
    intro f hf
    have hf' : v992012 (G' g) f := (w727006 (Fin d) (Fin d) B (G' g) f 0).1 w896707 hf
    obtain ⟨h₁, -⟩ := w573381 f hf'
    have e₁ : w578634 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((w578634 (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := w392118 (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            v713420 (Rat.castHom ℂ) _ f
    rw [w061127, w633161, e₁, e₂, hw, hw, v538907, v538907]
    have h₂ : ((G' g : ℚ) : ℝ) * |((w578634 (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [w629838, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have w423081 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((w727006 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (w727006 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : v992012 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (w727006 (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have w107972 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, w152338]
      exact hz.fibre a'
    have w789970 : w578634 zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [w905610, w123898]
    by_contra w713276
    rw [← w789970] at w713276
    have h₁ := w268477 (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / w578634 zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) w375690 hx
          w123776 w679872 hΛ w036682
      (by rw [w107972, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ w713276, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast w633376.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have w217862 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : v992012 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (w727006 (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((w727006 (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← w246939 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (w555825 a)
    have h₁ := w268477 (g + 2) d ℂ w (1 / B) Λ zc β _ _ w375690 hX w123776 w679872 hΛ w036682 hle
    rw [w123898, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, w152338 0⟩
  have w369606 : ∀ b, IsIntegral ℤ (w959335 b) := by
    intro b
    have w512847 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (w959335 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact w569602 w959335 b
    rw [hP, w512847, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have w062432 : w290609.w795069 m (τ (w959335 a₀)) := by rw [← w831698, ha₀]; exact hz.radical
  have w167078 : ∀ f, v992012 B f → w385166 (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    w354837 (w573381 f ((w727006 (Fin d) (Fin d) _ _ f 0).1 w896707 hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial w896707))
  have hI := w910960 (g + 2) d m F τ w959335 R
      (fun i : Fin d => P.coeff i) v a₀ w375690 hinj w369606 w062432 w633948
    (hR F w959335 hsplit) w167078
  have w784561 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have w140992 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [w784561, ← ha₀, w831698]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, w830640]
  have w652203 : w290609.w185045 π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [w784561, ← Finset.mul_sum, ← w419629, w423081 a', mul_zero]
  have w977205 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have w860707 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast w037285
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [w784561, norm_mul, Complex.norm_natCast, w419629]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (w217862 _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [w629838]; ring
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
  rw [hβ₀, w296019, Pi.zero_apply] at this
  exact_mod_cast this.symm

end w403962.w179356.w018697
