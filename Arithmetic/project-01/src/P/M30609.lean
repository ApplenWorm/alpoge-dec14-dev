import Mathlib
import P.M94773
import P.M05009

set_option autoImplicit false

namespace w810138

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private def w614517 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => if p i ∧ p j then Q i j else if i = j then χ i else 0

private lemma w196849 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ)
    (χ m : κ → ℝ) (i : κ) :
    (w614517 p Q χ *ᵥ m) i =
      if p i then (Q *ᵥ fun j => if p j then m j else 0) i else χ i * m i := by
  simp only [w614517, mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : p i
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j
    · simp [hi, hj]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · rw [ite_eq_right hi]
    simp [hi, ite_mul]

private lemma w713927 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ m : κ → ℝ) :
    m ⬝ᵥ w614517 p Q χ *ᵥ m =
      (fun j => if p j then m j else 0) ⬝ᵥ Q *ᵥ (fun j => if p j then m j else 0) +
        ∑ i, if p i then 0 else χ i * m i ^ 2 := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w196849]
  by_cases hi : p i
  · simp only [hi, ite_true]
    ring
  · simp only [hi, ite_false]
    ring

private lemma w894818 {c : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (hW : w654877 c Q χ)
    (p : κ → Prop) [DecidablePred p] : w654877 (min c 1) (w614517 p Q χ) χ := by
  obtain ⟨hs, hχ, w023342, hq⟩ := hW
  have h1 : min c 1 ≤ c := min_le_left _ _
  have h2 : min c 1 ≤ 1 := min_le_right _ _
  refine ⟨?_, hχ, fun i j => ?_, fun m => ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [w614517, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, hij, hji, hs.apply]
  · simp only [w614517, Matrix.of_apply]
    split_ifs with h h'
    · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (w023342 i j)
    · rw [abs_of_pos (hχ i)]
      exact mul_le_of_le_one_left (hχ i).le h2
    · rw [abs_zero, mul_zero]
      exact (hχ i).le
  · rw [w713927]
    have hL := hq (fun j => if p j then m j else 0)
    beta_reduce at hL
    have hsplit : min c 1 * ∑ i, χ i * m i ^ 2 ≤
        c * ∑ i, χ i * (if p i then m i else 0) ^ 2 + ∑ i, if p i then 0 else χ i * m i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx : 0 ≤ χ i * m i ^ 2 := mul_nonneg (hχ i).le (sq_nonneg _)
      by_cases hi : p i
      · simp only [hi, ite_true, add_zero]
        exact mul_le_mul_of_nonneg_right h1 hx
      · simp only [hi, ite_false]
        rw [zero_pow two_ne_zero, mul_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left hx h2
    linarith

theorem w132194 : w824895 := by
  intro κ _ c hc R₀ hR hκ hcR
  classical
  obtain ⟨c', w747348, hc', hS⟩ := w389975 κ (min c 1) (lt_min hc one_pos) R₀ hR hκ (w299695.w626886 hcR hR.v959750)
  refine ⟨(((Fintype.card κ : ℝ) ^ 2 / (c * c')) ^ 2 + 1) / c, w299695.w117147 (k := 1) hR (by have := w299695.w718892 1 hκ; have := w299695.w003310 1 hcR; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), ?_⟩
  clear w747348 hcR hκ hR
  intro Q χ v T ν hW hT w573381 w579418 i
  obtain ⟨-, hχ, w023342, hq⟩ := id hW
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hsum : 0 ≤ ∑ j, χ j * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j).le (sq_nonneg _)
  have w841737 : c * ∑ j, χ j * v j ^ 2 ≤ ν := (hq v).trans w573381
  have hν : 0 ≤ ν := (mul_nonneg hc.le hsum).trans w841737
  have hB : 0 ≤ ν * T / c := div_nonneg (mul_nonneg hν hT.le) hc.le
  have w619423 : ∀ k, ¬ T * χ k < 1 → v k ^ 2 ≤ ν * T / c := by
    intro k hk
    push Not at hk
    have h1 : c * (χ k * v k ^ 2) ≤ ν :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun j _ => mul_nonneg (hχ j).le (sq_nonneg (v j))) (Finset.mem_univ k)) hc.le).trans w841737
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg (v k)) hc.le),
      mul_le_mul_of_nonneg_left h1 hT.le]
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, ∀ j, u j = if T * χ j < 1 then v j else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix κ κ ℝ, P = w614517 (fun j => T * χ j < 1) Q χ := ⟨_, rfl⟩
  have w755951 : w654877 (min c 1) P χ := hP ▸ w894818 hW _
  obtain ⟨w883164, hAs, -, w732465, -⟩ := hS P χ w755951
  have w577635 : ∀ j, (P *ᵥ u) j = if T * χ j < 1 then -(Q *ᵥ (v - u)) j else 0 := by
    intro j
    have w391890 : (fun k => if T * χ k < 1 then u k else 0) = u := by
      funext k
      rw [hu k]
      split_ifs <;> rfl
    rw [hP, w196849]
    rw [w391890]
    by_cases hj : T * χ j < 1
    · rw [ite_eq_left hj, ite_eq_left hj, mulVec_sub, Pi.sub_apply, w579418 j hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, hu j, ite_eq_right hj, mul_zero]
  have w557112 : IsUnit P.det := isUnit_iff_ne_zero.mpr w883164.det_pos.ne'
  have hrec : u = P⁻¹ *ᵥ (P *ᵥ u) := by
    rw [mulVec_mulVec, nonsing_inv_mul P w557112, one_mulVec]
  set S : ℝ := Real.sqrt (ν * T / c) with w677583
  have hhk : ∀ k, |(v - u) k| ≤ S := by
    intro k
    rw [Pi.sub_apply, hu k]
    by_cases hk : T * χ k < 1
    · rw [ite_eq_left hk, sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · rw [ite_eq_right hk, sub_zero]
      exact Real.abs_le_sqrt (w619423 k hk)
  have w286148 : ∀ j k, |P⁻¹ i j| * |Q j k| ≤ 1 / (c * c') := by
    intro j k
    have hA : c' * |P⁻¹ i j| ≤ (χ j)⁻¹ := by
      rw [← hAs.apply i j]
      exact w732465 j i
    have hQ : c * |Q j k| ≤ χ j := w023342 j k
    have w728137 : (c' * |P⁻¹ i j|) * (c * |Q j k|) ≤ (χ j)⁻¹ * χ j :=
      mul_le_mul hA hQ (mul_nonneg hc.le (abs_nonneg _)) (inv_nonneg.mpr (hχ j).le)
    rw [inv_mul_cancel₀ (hχ j).ne'] at w728137
    rw [le_div_iff₀ (mul_pos hc hc')]
    linarith [w728137]
  have w220495 : ∀ j k, |P⁻¹ i j| * (|Q j k| * |(v - u) k|) ≤ 1 / (c * c') * S := by
    intro j k
    rw [← mul_assoc]
    exact mul_le_mul (w286148 j k) (hhk k) (abs_nonneg _)
      (div_nonneg zero_le_one (mul_pos hc hc').le)
  have w908846 : ∀ j, |(P *ᵥ u) j| ≤ ∑ k, |Q j k| * |(v - u) k| := by
    intro j
    rw [w577635 j]
    split_ifs
    · rw [abs_neg, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hui : |u i| ≤ n ^ 2 / (c * c') * S := by
    have h1 : |u i| ≤ ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| := by
      conv_lhs => rw [hrec, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    have h2 : ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| ≤ ∑ j : κ, ∑ k : κ, 1 / (c * c') * S := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (w908846 j) (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => w220495 j k
    have h3 : ∑ j : κ, ∑ k : κ, 1 / (c * c') * S = n ^ 2 / (c * c') * S := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      ring
    linarith
  have hK : 0 ≤ (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) :=
    mul_nonneg (sq_nonneg _) hB
  have hgoal : (((n ^ 2 / (c * c')) ^ 2 + 1) / c) * ν * T =
      (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) + ν * T / c := by
    ring
  rw [hgoal]
  by_cases hi : T * χ i < 1
  · have hvu : v i = u i := by rw [hu i, ite_eq_left hi]
    have hsq : u i ^ 2 ≤ (n ^ 2 / (c * c') * S) ^ 2 := by
      rw [← sq_abs (u i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hui 2
    rw [mul_pow, w677583, Real.sq_sqrt hB] at hsq
    rw [hvu]
    linarith
  · linarith [w619423 i hi]

end w810138

