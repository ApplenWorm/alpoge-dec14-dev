import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

private theorem w315522 (i : Fin 2) (G : (w387038 F)[X]) (n : ℕ) :
    (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [w269440, Polynomial.coeff_monomial, h]

private theorem w493598 (i : Fin 2) (G H : (w387038 F)[X]) : w269440 i (G + H) = w269440 i G + w269440 i H := by
  ext1 n
  simp [w315522]

private theorem w837436 (i : Fin 2) (G H : (w387038 F)[X]) : w269440 i (G * H) = w269440 i G * H + G * w269440 i H := by
  ext1 n
  simp only [w315522, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w396567 (i : Fin 2) (a : w387038 F) : w269440 i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [w315522, Polynomial.coeff_C, hn]

private theorem w724294 (i : Fin 2) : w269440 i (Polynomial.X : (w387038 F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [w315522, Polynomial.coeff_X, hn, eq_comm]

private theorem v113546 (u v : F) (δ : (w387038 F)[X] → (w387038 F)[X]) (w081924 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (w667821 u v Q) =
      ∑ j, w667821 u v (MvPolynomial.pderiv j Q) * δ (w667821 u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, w081924, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem w210992 (u v : F) :
    w667821 u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [w667821]

private theorem w108519 (u v : F) : w667821 u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [w667821]

private theorem w095466 (u v : F) :
    w667821 u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [w667821]

private theorem w826669 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    w269440 0 (w667821 u v Q) = w667821 u v (MvPolynomial.pderiv 0 Q) := by
  rw [v113546 u v (w269440 0) (w493598 0) (w837436 0) (fun c => by simp [w396567]),
    Fin.sum_univ_three, w210992, w108519, w095466]
  simp [w493598, w837436, w396567, w724294, MvPolynomial.pderiv_X]

private theorem w994243 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    w269440 1 (w667821 u v Q) = w667821 u v (MvPolynomial.pderiv 2 Q) := by
  rw [v113546 u v (w269440 1) (w493598 1) (w837436 1) (fun c => by simp [w396567]),
    Fin.sum_univ_three, w210992, w108519, w095466]
  simp [w493598, w837436, w396567, w724294, MvPolynomial.pderiv_X]

private theorem w500567 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (w667821 u v Q) = Polynomial.C (MvPolynomial.C u) * w667821 u v
        (MvPolynomial.pderiv 0 Q) +
      w667821 u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * w667821 u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [v113546 u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, w210992, w108519, w095466]
  simp
  ring

private theorem w795549 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    v080867 (lift L (w667821 u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold v080867 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [w667821, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [w667821]

private theorem w218825 (L : Type) [Field L] [Algebra F L] (k : F) (H : (w387038 F)[X])
    (x y z : L) :
    v080867 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * v080867 (lift L H) x y z := by
  unfold v080867 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem w502641 (L : Type) [Field L] [Algebra F L] (A B : (w387038 F)[X]) (x y z : L) :
    v080867 (lift L (A + B)) x y z = v080867 (lift L A) x y z + v080867 (lift L B) x y z := by
  unfold v080867 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem w271712 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : v374654 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    v080867 (lift _ (w269440 0 (w043798 G u v))) x y z ≠ 0 ∨ v080867 (lift _ (w269440 1 (w043798 G u v))) x y z ≠ 0 ∨
      v080867 (lift _ (derivative (w043798 G u v))) x y z ≠ 0 := by
  obtain ⟨P, w799076⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have w672845 : ∀ i : Fin 2, w269440 i (w043798 G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * w269440 i (w667821 u v G) := by
    intro i
    rw [w043798, w837436, w396567, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [w799076] using congrFun h 1
    have hx : x = 0 := by simpa [w799076, hy] using congrFun h 0
    have hz : z = 0 := by simpa [w799076, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra w713276
  simp only [not_or, not_not] at w713276
  obtain ⟨e0, e1, e2⟩ := w713276
  rw [w672845, w218825, w826669, w795549, ← w799076, mul_eq_zero,
      or_iff_right hk] at e0
  rw [w672845, w218825, w994243, w795549, ← w799076, mul_eq_zero,
      or_iff_right hk] at e1
  rw [w043798, derivative_mul, derivative_C, zero_mul, zero_add, w218825, w500567,
    w502641, w502641, w218825, w218825, w795549,
        w795549,
    w795549, ← w799076, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have w264725 : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (w264725 i)

end w403962.w180618.w683542
