import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w796606 {A : Type} [CommRing A] {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) :
    w094155 (MvPolynomial.rename e.symm ∘ f) (MvPolynomial.rename e.symm p) =
      MvPolynomial.rename e.symm
        (((Equiv.Perm.sign e : ℤ) : MvPolynomial (Fin (n + 1)) A) * w094155 f p) := by
  unfold w094155
  have hM : (Matrix.of fun i j => MvPolynomial.pderiv j
      (Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1)) A) (MvPolynomial.rename e.symm p)
        (MvPolynomial.rename e.symm ∘ f) i)) =
      ((Matrix.of fun i j => MvPolynomial.pderiv j
        (Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1)) A) p f i)).submatrix id e).map
        (MvPolynomial.rename e.symm) := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using (MvPolynomial.pderiv_rename e.symm.injective (e j) p)
    · simpa using (MvPolynomial.pderiv_rename e.symm.injective (e j) (f k))
  rw [hM, ← Matrix.det_permute' e]
  exact (AlgHom.map_det (MvPolynomial.rename e.symm) _).symm

theorem w257028 : w030595 := by
  intro _ A B _ _ _ δ n x e ⟨P, hPx, hP⟩
  let Q := P.reindex e (Equiv.refl _)
  have w715335 : Q.val = x ∘ e := by rw [← hPx]; rfl
  have hQ : ∀ q, MvPolynomial.aeval Q.val (w094155 Q.relation q) =
      ((Equiv.Perm.sign e : ℤ) : B) * δ (MvPolynomial.aeval Q.val q) := by
    intro q
    have hq : q = MvPolynomial.rename e.symm (MvPolynomial.rename e q) := by
      simp [MvPolynomial.rename_rename]
    have hrel : Q.relation = MvPolynomial.rename e.symm ∘ P.relation := rfl
    have w107972 : Q.val = P.val ∘ e := rfl
    rw [hrel, hq, w796606, w107972, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_rename, map_mul, map_intCast]
    have hc : (P.val ∘ e) ∘ e.symm = P.val := by ext; simp
    rw [hc, hP]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
  · exact Or.inl ⟨Q, w715335, fun q => by rw [hQ, h]; simp⟩
  · exact Or.inr ⟨Q, w715335, fun q => by rw [hQ, h]; simp⟩

end w439130.w285463.v861911
