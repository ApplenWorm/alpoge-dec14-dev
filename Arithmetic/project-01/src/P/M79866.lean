import P.M73263
import P.M47031
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial E291425
variable {κ : Type} [Field κ]

def w824981 : Prop := v191352 fun _ _ f => ∀ q c k, Prime q → w042895 q → f.pull q = C c * q ^ f.d → ¬ Associated f.v511422 (q ^ k)

set_option maxHeartbeats 400000 in
theorem w278798 (w073250 : w811773) (w069397 : w326087) : w824981 := fun κ _ _ _ f d2 q c k hq w733864 h ⟨u, hu⟩ => by
  obtain ⟨w059037, hb⟩ : ∃ w059037 : w704041 κ 2 → w704041 κ 2 → w704041 κ 2 → w704041 κ 2, ∀ Q A B, w059037 Q A B =
    (Matrix.of ![fun a => pderiv a Q, fun a => pderiv a A, fun a => pderiv a B]).det := ⟨_, fun _ _ _ => rfl⟩
  have hb' : ∀ Q A B, w059037 Q A B = (pderiv 1 Q * pderiv 2 A - pderiv 2 Q * pderiv 1 A) * pderiv 0 B + (pderiv 2 Q * pderiv 0 A -
      pderiv 0 Q * pderiv 2 A) * pderiv 1 B + (pderiv 0 Q * pderiv 1 A - pderiv 1 Q * pderiv 0 A) * pderiv 2 B := fun Q A B => by
    refine (hb _ _ _).trans ((Matrix.det_fin_three _).trans ?_)
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have c0 : c * f.d ≠ 0 := mul_ne_zero (fun e => (f.w047498 w733864).1.1 (by simp [h, e])) (Nat.cast_ne_zero.2 f.d_pos.ne')
  have key : ∀ i j, q ^ (f.d - 1) * (w059037 q (f.F i) (f.F j) * (C (c * f.d) * (u : w704041 κ 2))) =
      q ^ k * (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j => by
    have : w059037 (f.pull q) (f.F i) (f.F j) = (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det * f.v511422 := by
      refine (hb _ _ _).trans (.trans (congrArg _ (Matrix.ext fun a b => ?_)) (Matrix.det_mul _ _))
      fin_cases a
      exacts [f.w035606 q b, ((single_dotProduct (fun l => pderiv b (f.F l)) 1 i).trans (one_mul _)).symm,
        ((single_dotProduct (fun l => pderiv b (f.F l)) 1 j).trans (one_mul _)).symm]
    rw [← hu, mul_right_comm, mul_comm f.v511422, ← this, h, hb', hb', map_mul, map_natCast]
    simp only [pderiv_C_mul, pderiv_pow]
    ring
  obtain ⟨b, nb⟩ := w006135 hq hq.squarefree dvd_rfl
  rcases lt_trichotomy k (f.d - 1) with l | l | l
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
    have w269440 : ∀ i j, q ∣ (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j =>
      ⟨_, mul_left_cancel₀ (pow_ne_zero k hq.ne_zero) (by rw [← key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
    obtain ⟨q', a1, -, a2⟩ := (w073250.1 κ 2 f).1 q hq
    refine nb ((a1.associated_of_dvd hq ((a2 q).1 (h ▸ (dvd_pow_self q f.d_pos.ne').mul_left _))).symm.dvd.trans ((a2 _).1 ?_))
    fin_cases b
    exacts [by simpa [Matrix.det_fin_three] using w269440 1 2, by simpa [Matrix.det_fin_three] using w269440 2 0,
      by simpa [Matrix.det_fin_three] using w269440 0 1]
  · obtain ⟨c', -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    have := (w733864.2.pow k).inj_right (by rw [← hu, hc, mul_comm]; exact f.w854214.C_mul c') (pow_ne_zero k hq.ne_zero)
    exact w069397 κ f d2 q c hq ((Nat.eq_of_mul_eq_mul_right (by omega) (l ▸ this) : q.totalDegree = 3) ▸ w733864.2) h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
  have w269440 : ∀ i j, q ∣ w059037 q (f.F i) (f.F j) := fun i j => ((c0.isUnit.map C).mul u.isUnit).dvd_mul_right.1
    ⟨_, mul_left_cancel₀ (pow_ne_zero (f.d - 1) hq.ne_zero) (by rw [key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
  have := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  obtain ⟨K, _, _, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (ψ : w704041 κ 2 →ₐ[κ] K), ∀ A, ψ A = 0 ↔ q ∣ A :=
    ⟨FractionRing (w704041 κ 2 ⧸ Ideal.span {q}), inferInstance, inferInstance, (IsScalarTower.toAlgHom κ (w704041 κ 2 ⧸ Ideal.span {q}) _).comp
      (Ideal.Quotient.mkₐ κ (Ideal.span {q})), fun A => ((IsFractionRing.to_map_eq_zero_iff (R := w704041 κ 2 ⧸ Ideal.span {q})).trans
        Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton⟩
  have := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have lb : ∀ A B B', w059037 q A (B * B') = B * w059037 q A B' + B' * w059037 q A B := fun A B B' => by simp only [hb', pderiv_mul]; ring
  have mem : ∀ A, ψ (f.pull A) ∈ Algebra.adjoin κ (ψ '' Set.range f.F) := fun A => by
    rw [← Set.range_comp, Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, (comp_aeval_apply f.F ψ A).symm⟩
  have z : ∀ i a, q ∣ w059037 q (f.F i) (X a) := fun i a => by
    let D : w704041 κ 2 →ₗ[κ] w704041 κ 2 := ⟨⟨w059037 q (f.F i), fun A B => by simp only [hb', map_add]; ring⟩, fun t A => by
      simp only [hb', RingHom.id_apply, smul_eq_C_mul, pderiv_C_mul]; ring⟩
    have w757690 : ∀ A, (ψ.toLinearMap ∘ₗ D) A = ψ (w059037 q (f.F i) A) := fun A => rfl
    rw [← hψ, ← w757690]
    refine w955610.v855993.w836126 ψ (ψ.toLinearMap ∘ₗ D) (fun A B => ?_) (fun A e => ?_) (Set.range f.F)
      (Set.forall_mem_range.2 fun j => ?_) ?_
    · simp only [w757690]
      rw [lb, map_add, map_mul, map_mul]
    · rw [w757690]
      refine (hψ _).2 ?_
      obtain ⟨w, rfl⟩ := (hψ A).1 e
      exact ⟨w059037 q (f.F i) w, (lb _ _ _).trans (by rw [hb' q _ q]; ring)⟩
    · rw [w757690]
      exact (hψ _).2 (w269440 i j)
    · obtain ⟨p, hp, hp'⟩ := f.w979025 (X a)
      refine IsIntegral.isAlgebraic ⟨p.map ((ψ.comp f.pull).codRestrict _ mem).toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ p f.pull.toRingHom ψ.toRingHom (X a)).symm.trans ((congrArg _ hp').trans (map_zero _))
  have w253539 : (fun a => ψ (X a)) = 0 := by_contra fun e => f.w585018 e (funext fun i => by
    refine (comp_aeval_apply X ψ _).symm.trans ((hψ _).2 ?_)
    rw [aeval_X_left_apply]
    refine (((Nat.cast_ne_zero (R := κ)).2 f.d_pos.ne').isUnit.map C).dvd_mul_left.1 ((hq.dvd_or_dvd ?_).resolve_left nb)
    obtain ⟨w579066, z0⟩ := z i 0
    obtain ⟨w247127, w617143⟩ := z i 1
    obtain ⟨w187560, w020316⟩ := z i 2
    have e1 := (Fin.sum_univ_three _).symm.trans (f.hom i).sum_X_mul_pderiv
    have e2 := (Fin.sum_univ_three _).symm.trans w733864.2.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at e1 e2
    simp [hb'] at z0 w617143 w020316
    rw [map_natCast, ← e1]
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    exacts [⟨(q.totalDegree : w704041 κ 2) * pderiv 0 (f.F i) + X 1 * w187560 - X 2 * w247127, by
      linear_combination pderiv 0 (f.F i) * e2 + X 1 * w020316 - X 2 * w617143⟩, ⟨(q.totalDegree : w704041 κ 2) * pderiv 1 (f.F i) + X 2 * w579066 - X 0 * w187560, by
      linear_combination pderiv 1 (f.F i) * e2 + X 2 * z0 - X 0 * w020316⟩, ⟨(q.totalDegree : w704041 κ 2) * pderiv 2 (f.F i) + X 0 * w247127 - X 1 * w579066, by
      linear_combination pderiv 2 (f.F i) * e2 + X 0 * w617143 - X 1 * z0⟩])
  obtain ⟨w, hw⟩ := (hq.associated_of_dvd X_prime ((hψ _).1 (congrFun w253539 0))).symm.dvd.trans ((hψ _).1 (congrFun w253539 1))
  simpa using congrArg (eval (Pi.single 1 1)) hw

end w901613.w546555
