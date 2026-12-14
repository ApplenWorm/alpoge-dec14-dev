module

public import P.M06834
public import P.M11857
public import P.M74262
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w357961 w357961.v746865 w357961.w904492 w903466

theorem w311264 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) {ϱ : ℝ} (w041845 : ∀ v, w225675 (F.E.z v) ≤ ϱ) :
    F.w931005 ≤ (k * ϱ - w225675 (F.E.v565840.v892529 ((1 : ℚ), 0))) * w225675 (F.E.v565840.v892529 ((1 : ℚ), 0)) +
      (k * ϱ - w225675 (F.E.v565840.v892529 ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have w053627 : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have w306636 : (0 : ℝ) < k := by linarith
  have w423081 : ∀ s : ℚ, w225675 (F.E.v565840.v892529 (s, 1)) = w225675 (F.E.v565840.v892529 ((1 : ℚ), 0)) := fun s => by
    rw [F.E.v565840.w693819 (p := (s, 1)) (by simp), F.E.v565840.w693819 (p := ((1 : ℚ), 0)) (by simp)]
  have w477050 : F.E.v565840.w545985 F.E.v565840 = w225675 (F.E.v565840.v892529 ((1 : ℚ), 0)) ^ 2 :=
    F.E.v565840.w439138 (p := ((1 : ℚ), 0)) (by simp)
  set η' := w225675 (F.E.v565840.v892529 ((1 : ℚ), 0)) with w018422
  have w458178 : 0 ≤ η' := w603083 _
  have w333658 : ∀ v, 0 ≤ w225675 (F.E.z v) := fun v => w603083 _
  have hip : ∀ v, w530770 (F.E.z v) (F.E.v565840.v892529 ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((w248048 _ _).trans ?_)
    rw [w423081]
    exact mul_le_mul_of_nonneg_right (w041845 v) w458178
  have hsq : ∀ v, w225675 (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (w333658 v) (w041845 v) 2
  have hs1 : ∑ v, w530770 (F.E.z v) (F.E.v565840.v892529 ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have w344415 : ∑ v, w225675 (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one w306636]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, w225675 (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have w759487 : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [w403676.w831772.w931005]
  rw [w477050]
  linarith

theorem w595661 {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (w605702 : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (w717890 : P' ≤ P)
    (w371426 : 0 ≤ E₁) (w463963 : 0 ≤ E₂) (w458178 : 0 ≤ η') (w705177 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have w928189 : 0 ≤ P' := by linarith
  have w464893 : 0 ≤ lam * P := mul_nonneg w605702 hP0
  have w532320 : 0 < 2 * k := by linarith
  have w037248 : (2 * k) ≠ 0 := w532320.ne'
  set E := E₁ + E₂ with hE
  have w076856 : 0 ≤ E := by linarith
  have w623877 : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) w928189) (div_nonneg (sq_nonneg _) w532320.le))
  have w203611 : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg w076856 (by linarith)
  by_cases w117673 : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have w691230 : K ≤ 2 * m := hK.trans w117673
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) w532320.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with w341762
    have w579870 : 0 ≤ K - m := by linarith
    have w811978 : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right w811978 hm0
    have w624511 : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ w579870 w811978 2) w532320.le
    have hD0 : 0 ≤ D₀ := w579870.trans w811978
    have w886459 : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg w605702 (by linarith))) w076856) (sq_nonneg E)
    have w407511 : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [w341762]; ring
    have w215507 : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have w550863 : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have w228407 : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [w341762]; ring
    have w380798 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have w497446 : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at w117673
    have w754532 : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' w605702
    have w156710 : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := w458178.trans w705177
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have w823203 : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end w920300.w502244.w767491
