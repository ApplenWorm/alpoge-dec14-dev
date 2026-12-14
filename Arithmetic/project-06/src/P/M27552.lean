module
public import P.M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 MvPolynomial
open w357961.w560388.w574028 (ex)

namespace w790259

variable {R : Type} [CommRing R]

theorem w435202 (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    w011551 R r G = rename ![w667447.w136368, w667447.v198511] G := by
  rw [w011551, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem w010534 {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (w011551 R r G).totalDegree ≤ q := by
  rw [w435202]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem w533942 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem w264410 (r : ℕ) : (w737894 R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem w590755 (r : ℕ) : (w314870 R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem w230066 {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end w790259

open w790259 in
theorem w742928 : w790259 := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := w010534 r hG
  have hS := w533942 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have w807921 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * w011551 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X w667447.beta ^ r * X w667447.v537254 : MvPolynomial (w667447 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow w667447.beta r).mul (isHomogeneous_X R w667447.v537254)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * w011551 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (w737894 R r * X w667447.w433116).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((w264410 r).mul (isHomogeneous_X R w667447.w433116)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((w230066 _ _).trans (by omega))
  ·
    have hL : (X w667447.lead : MvPolynomial (w667447 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R w667447.lead).totalDegree_le
    have hP : (X w667447.w136368 ^ K' * w314870 R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow w667447.w136368 K').mul (w590755 r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (w230066 _ _).trans (by omega)
    · exact (w230066 _ _).trans (by omega)

end w439130.w000119
