module
public import P.M36968
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655

namespace w006047

section Bounded
variable {σ : Type}

theorem w814784 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := (w951798 σ σ g g 0 0).2.1

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w191211 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) := (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem w975226 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w244046 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : w596923 g (optionEquivLeft ℤ σ R)) : v992012 (2 * g + 1) R :=
  (w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem w917247 {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w626173 {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : w596923 g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : w854558 (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    w244046 _ (by simpa using hb), by rw [w917247, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem w077248 {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w814784 h hb, he⟩

end Bounded

theorem w516890 {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end w006047

open w006047

variable {E : w198150} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace v827334
variable (M : v827334 g w)

theorem w245678 : v992012 (8 * g ^ 2) M.w739387 := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, v992012 g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, v992012 (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases w516890 M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact w231464 _
    · exact w814784 (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine w248387 (hc _) (w191211 _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact w231464 _
  have w557112 := w975226 _ hentry
  rw [Fintype.card_fin] at w557112
  refine w814784 ?_ w557112
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem w519873 : w854558 (2 * g + 1) M.w294808 M.w045246 :=
  w626173 _ M.minimal M.w715110 M.size.2.2.2.2.2.1
    ((M.w866699 M.minimal M.prim).mp ((M.w770042 _).mpr dvd_rfl))

theorem w525992 (l : ι) : w854558 (2 * g + 1) M.w294808 ((M.lead : E.K) * w l) := by
  refine w626173 _ (M.eqn l) (M.w159042 l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.w866699 (M.eqn l) _).mp (M.w275331 l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem w541124 (hR : v074912.v801307 G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    w854558 (G (2 * g + 1)) M.w294808 (M.w045246 ^ i) := by
  have hq : w913216 (2 * g + 1) (fun _ : Unit => M.w045246) (M.w045246 ^ i) := by
    refine ⟨X () ^ i, 1, w814784 (by simpa using hi) (w266155 (w721313 ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact w191211 1 Nat.one_le_two_pow
  exact (hR M.w551036 (2 * g + 1) Unit).1 (fun _ => M.w045246) _ (fun _ => M.w519873) hq

theorem w161162 (hA : v074912.w353828 G) (hG : w767388 G) (l : ι) :
    w854558 (G (G (G (2 * g + 1)))) M.w294808 (w l) := by
  have h1 := M.w525992 l
  have hlead : w854558 (G (2 * g + 1)) M.w294808 ((M.lead : ℤ) : E.K) :=
    (hA M.w551036 (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.w551036 (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have w860464 := w077248 ((hG.v269580 _).le.trans (hG.v269580 _).le) h1
  have w728137 := (hA M.w551036 (G (G (2 * g + 1))) _ _ hinv w860464).2.1
  have w713276 : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.w364104.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at w713276 ⊢; rw [← mul_assoc, inv_mul_cancel₀ w713276, one_mul]
  have h2 : w854558 (G (G (G (2 * g + 1)))) M.w294808 (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    w728137
  rwa [heq] at h2

end v827334
end w439130.w364882
