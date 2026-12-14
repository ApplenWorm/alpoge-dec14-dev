import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w982570

lemma w635371 {m : ℕ} (ξ : v506607 m) : 0 ≤ w142498 ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma w885205 {m : ℕ} (ξ : v506607 m) (i : Fin m) : ‖ξ i‖ ≤ 1 + w142498 ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ w142498 ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma w843863 {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : v506607 m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + w142498 ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + w142498 ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, w966260, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, w966260 + N2, by linarith, fun ξ ζ d hd w110546 hζ => ?_⟩
    obtain ⟨a1, w747348⟩ := h1 ξ ζ d hd w110546 hζ
    obtain ⟨a2, w583709⟩ := h2 ξ ζ d hd w110546 hζ
    have ht : 1 ≤ 1 + w142498 ξ := by linarith [w635371 ξ]
    have e1 : (1 + w142498 ξ) ^ w966260 ≤ (1 + w142498 ξ) ^ (w966260 + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + w142498 ξ) ^ N2 ≤ (1 + w142498 ξ) ^ (w966260 + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + w142498 ξ) ^ w966260 := by positivity
    have w570428 : 0 ≤ (1 + w142498 ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + w142498 ξ) ^ (w966260 + N2) + K2 * (1 + w142498 ξ) ^ (w966260 + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + w142498 ξ) ^ (w966260 + N2) * d + K2 * (1 + w142498 ξ) ^ (w966260 + N2) * d := by
          gcongr
          · exact w747348.trans (by gcongr)
          · exact w583709.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, w966260, hK1, h1⟩ := hp
    refine ⟨3 * K1, w966260 + 1, by linarith, fun ξ ζ d hd w110546 hζ => ?_⟩
    obtain ⟨a1, w747348⟩ := h1 ξ ζ d hd w110546 hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + w142498 ξ := by linarith [w635371 ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + w142498 ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [w885205 ξ i, hζ i]
    have hu : 0 ≤ (1 + w142498 ξ) ^ w966260 := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + w142498 ξ) ^ w966260) * (2 * (1 + w142498 ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + w142498 ξ) ^ w966260 * (1 + w142498 ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + w142498 ξ) ^ w966260 * d) * (2 * (1 + w142498 ξ)) +
            (K1 * (1 + w142498 ξ) ^ w966260) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + w142498 ξ) ^ w966260 * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : v506607 (n + 1)) (w : ℂ) : v506607 (n + 1) := ξ + w • Pi.single 0 1

lemma w175786 {n : ℕ} (ξ : v506607 (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma w805719 {n : ℕ} (ξ : v506607 (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma w277672 {n : ℕ} (ξ : v506607 (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma w639500 {n : ℕ} (ξ : v506607 (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma w554644 {n : ℕ} (ξ : v506607 (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma w531968 {n : ℕ} (ξ : v506607 (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + w142498 (shift ξ w) ≤ 3 * (1 + w142498 ξ) := by
  unfold w142498
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [w175786, w805719]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def w085744 {X : Type} {n : ℕ} (U : w166840 X n) (x : X) : ℝ :=
  Real.log (w439130.w705092.v728589 (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma w835847 {X : Type} {n : ℕ} (U : w166840 X n) (x : X) :
    w085744 U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [w085744, w439130.w705092.v728589, w142498, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma w936109 {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n) (hU : U.w169128)
    (hQ : U.w418478 fun x => MvPolynomial.eval (U.p x) U.Δ) : U.w026923 (w085744 U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [w439130.w705092.v728589, w142498, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end w982570

theorem w982570 : w145585 := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have w398641 : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.w998366 (n + 1) X U hU
  obtain ⟨-, A, w171972, hA⟩ := hT φ hφ
  obtain ⟨-, -, w291618, -⟩ := L.w793227 (n + 1) X U hU
  obtain ⟨K, N, hK, w724196⟩ := w982570.w843863 U.Δ
  have w541066 : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have w057036 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • w982570.w085744 U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (w982570.w936109 U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, w821773⟩ := hE φ w398641 (U.v489398 a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + w171972 +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + w142498 ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have w082940 : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have w038255 : 1 ≤ t := by rw [ht]; linarith [w982570.w635371 ξ]
  have w217079 : 0 < t := by linarith
  have w187204 : 1 ≤ t ^ N := one_le_pow₀ w038255
  have w649866 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (w724196 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have w157310 : 0 < R := by rw [hR]; positivity
  have w551013 : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have w886360 : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (w724196 ξ ζ R w157310.le (by linarith) hd).2
    have w205450 : K * (1 + w142498 ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := w291618 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [w886360 ζ hζ]))
  have hxf : x ∈ U.v288850 ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self w157310)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → w982570.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, w982570.w639500]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (w982570.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (w982570.w554644 ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, w083854, w887066, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨w914869, w545813⟩ : ∃ w914869 : ℝ, w914869 = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have w259668 : 0 < max C1 1 * Real.exp (K1 + w914869) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have w825584 : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (w982570.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + w914869) := by
    intro w hw
    have w826106 : w982570.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨w635256, hpy⟩ := hs.2.2 _ w826106
    have w365541 : U.v489398 a (σ i (w982570.shift ξ w)) = w - cc := by
      simp only [w166840.v489398, hpy, w982570.w175786, w982570.w805719, hcc]
      ring
    have hDz := w886360 _ w826106
    have w164261 : R / 8 ≤ ‖U.v489398 a (σ i (w982570.shift ξ w))‖ := by rw [w365541]; exact hρ w hw
    have w225169 : U.α (σ i (w982570.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := w982570.w531968 ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + w142498 (U.p (σ i (w982570.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [w982570.w635371 (w982570.shift ξ w)]) h3
    have w162481 := hA _ w635256
    simp only at w162481
    rw [hpy, ← hK0] at w162481
    have w099918 := w821773 _ w635256
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at w099918
    set w094225 := ‖MvPolynomial.eval (w982570.shift ξ w) U.Δ‖ with w243617
    set F := ‖U.v489398 a (σ i (w982570.shift ξ w))‖ with w517647
    set G := ‖g (σ i (w982570.shift ξ w))‖ with w281082
    set w088184 := U.α (σ i (w982570.shift ξ w)) with w563992
    set w400888 := φ (σ i (w982570.shift ξ w)) with w857008
    have w239942 : Real.log (δ / 2) ≤ Real.log w094225 := Real.log_le_log (by positivity) hDz
    have w667311 : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div w082940.ne' two_ne_zero
    have w491648 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div w082940.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) w541066.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * w088184) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * w088184 ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log w094225 := by gcongr
    have key : w400888 + c * w088184 ≤ K1 + w914869 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, w545813, hM, hLr, w491648]
      rw [w667311] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ w094225 ^ (2 * E) * F ^ 2 := by gcongr
    have w694113 : C1 * Real.exp (w400888 + c * w088184) ≤
        max C1 1 * Real.exp (K1 + w914869 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + w914869), e1] at w694113
    have hP : 0 < w094225 ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < w094225 := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (w094225 ^ (2 * E) * F ^ 2) = (w094225 ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (w400888 + c * w088184) := w099918
      _ ≤ _ := w694113
      _ ≤ max C1 1 * Real.exp (K1 + w914869) * (w094225 ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have w401770 : ρ ≠ 0 := w083854.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (w982570.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ w401770]; exact closedBall_subset_ball w887066)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + w914869))) (fun z hz => by
      rw [frontier_ball _ w401770, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) w259668.le).2 (w825584 z hz))
    (subset_closure (mem_ball_self w083854))
  simp only [w982570.w277672, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt w259668.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • w982570.w085744 U) x = w914869 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w982570.w835847, w545813, ht, hδ,
      hξ]
    unfold w166840.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end w439130.w705092.v028199
