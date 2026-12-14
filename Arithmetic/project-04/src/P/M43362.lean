import P.M67927
import P.M35996
import P.M88644

noncomputable section

namespace w439130.v518328

open MvPolynomial NumberField V.w618655

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem w586498 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P := (w951798 σ σ g g' P P).1 h hP

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ Unit 1 1 0 0).2.2.1 i

theorem w002415 : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w951798 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem w903527 {τ : Type} (hP : v992012 g P) (f : σ → τ) : v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w211533 {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : w536890 g t → w536890 g' t :=
  Exists.imp fun _ p => ⟨p.1, w586498 h p.2.1, p.2.2⟩

theorem w968506 {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : w854558 g t a → w854558 g' t a :=
  w211533 h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem v999155.pow (h : v999155 g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : v999155 g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, w586498 hg (h.2.1 l).2⟩, fun i => w586498 hj (w266155 (h.2.2 i) j)⟩

theorem w332190 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ v655071 B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem w867104 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace w379801

variable (X : w379801 M)

abbrev w328027 : w198150 := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem v815322 : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem w556999 (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem w654981 : X.v542752 (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [v542752, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem v074912.mono (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' := fun b => w968506 hg (h b)

theorem w884518.pow {m k : ℕ} {f : X.K} (h : X.w884518 B m k f) (j : ℕ) :
    X.w884518 B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end w379801

end w439130.v518328
