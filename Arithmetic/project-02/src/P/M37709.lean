import P.M58238

noncomputable section

namespace w439130.w285463.v861911




namespace v479796

open MvPolynomial

theorem v113546 {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def v152324 (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem w011550 (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (w094155 P.relation q) = (v152324 P q).det := by
  rw [w094155]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem v667196 (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (v152324 P p).updateRow 0 v = (v152324 P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, v152324]

theorem v179057 (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (v152324 P p).adjugate k 0 = (v152324 P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, v667196]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, v152324 P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [v152324, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [v113546]
  · simp only [v152324, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← v113546, P.aeval_val_relation, map_zero]

theorem v233583 (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (v152324 P p).det • d (P.val j) = (v152324 P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((v152324 P p).adjugate * v152324 P p) j k = ((v152324 P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (v152324 P p).det • d (P.val j)
      = ∑ k, ((v152324 P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((v152324 P p).adjugate j i * v152324 P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (v152324 P p).adjugate j i • ∑ k, v152324 P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end v479796

theorem w047854 : w769760 := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, v479796.w011550, v479796.w011550, v479796.v113546 d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (v479796.v152324 P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, v479796.v233583, v479796.v179057 P q p, ← mul_smul]
  simp [v479796.v152324]

end w439130.w285463.v861911
