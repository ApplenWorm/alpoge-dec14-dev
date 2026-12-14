module
public import P.M58536

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w738292 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem w251517 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (w738292 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem w354489 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem w057426 (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (w738292 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [w738292, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem w662543 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (w738292 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (w738292 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [w251517 hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem w051364 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (w738292 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [w057426]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := w354489 hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem w263773 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : w738292 R F = w738292 R G) : F = G := by
  rw [← w251517 hF, ← w251517 hG, h]

theorem w089076 (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ w738292 R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem w428813 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm w713276
    have h := w354489 hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply w713276
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem w028091 {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    w738292 S (MvPolynomial.map φ F) = (w738292 R F).map φ := by
  have h : (w738292 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (w738292 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w738292]
    · intro i
      fin_cases i <;> simp [w738292]
  exact RingHom.congr_fun h F

theorem w175216 {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (w738292 K F) := by
  have hF' := w251517 hF
  have w029106 : w738292 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact w029106 (by simpa using hgh)
  have w767044 : h ≠ 0 := by
    rintro rfl
    exact w029106 (by simpa using hgh)
  have w795580 : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := w051364 hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) w767044,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have w728137 : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, w728137⟩).map (w738292 K)
  rwa [show w738292 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end w439130.v447140
