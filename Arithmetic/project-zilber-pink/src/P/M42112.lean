module
public import P.M81871

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial w548559.w582300

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def w984732 (v : v973332 dep) : v129527 A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem w519672 (v : v973332 dep) (T : v129527 A dep) (s : ℕ) :
    (w984732 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show w984732 v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : v174850 dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : w984732 v (X u : v129527 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def w622935 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : w300491 p ι S :=
  Pi.single l (w326395 p i τ)

theorem w062049 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (w622935 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [w622935, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, w109176]

theorem w947161 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • w622935 p l i τ = w622935 p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, w062049]
  · rw [WittVector.mul_charP_coeff_succ, w062049, w062049]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem w045327 (v : v973332 dep) (m : ℕ) (T : v129527 A dep) :
    ev A dep (w622935 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (w984732 v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : w984732 v (X u : v129527 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [w695311, w062049, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem w531735 {S : Type} [CommRing S] [Algebra A S] {T : v129527 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : w300491 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : w300491 p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, w413105, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem w420453 [CharP A p] {T : v129527 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : w300491 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : v973332 dep) (s : ℕ) :
    (ev A dep (w622935 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← w947161, w531735 h0 h, ← pow_one (Polynomial.X : Polynomial A), w045327,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, w519672, frobenius_def]

theorem w563703 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : v129527 A dep) :
    ev A dep (w622935 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← w413105 (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [w695311, w695311, w062049, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end w357961.w560388.w846893.w769929
