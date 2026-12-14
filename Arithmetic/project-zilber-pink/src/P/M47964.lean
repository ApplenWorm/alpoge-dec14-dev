module
public import P.M14477
public import P.M03230
public import P.M59409
public import P.M61104

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w463502 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.w473205 c k a₀).v201174 ≤ c.v201174 / ((k : ℝ) * a₀) := by
  rw [Z.w099838]
  exact div_le_div_of_nonneg_right (Z.w326374 c) (by positivity)

theorem w909781 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {y : M.F} {n : ℕ} (hy : w327685 y n) {w : R.F}
    (hw : dist w (Z.w420401 y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.v166931 c x q ≤ Or) :
    (c.w625229 (toF g) y n - Or - 6 * w225675 (Z.w637387 c)) / ((k : ℝ) * a₀) ≤ w628217.v748064 x w (Z.w473205 c k a₀) := by
  have h1 := Z.w996718 c hg hgx hy hq
  have h2 := w628217.w887848 (ξ := Z.w637387 c) (s := x) (z := Z.w420401 y) (z' := w)
  have h3 : dist (Z.w420401 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := w903466.w603083 (Z.w637387 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.w744957]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem w438770 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {y : M.F} {n : ℕ} (hy : w327685 y n) {w : R.F}
    (hw : dist w (Z.w420401 y) ≤ 3) :
    (c.w625229 (toF g) y n - c.v201174 - 6 * w225675 (Z.w637387 c)) / ((k : ℝ) * a₀) ≤
      w628217.v748064 x w (Z.w473205 c k a₀) - (Z.w473205 c k a₀).v201174 := by
  have hb := Z.w550941 c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.w996718 c hg hgx hy (le_refl (2 * n))
  have h2 := w628217.w887848 (ξ := Z.w637387 c) (s := x) (z := Z.w420401 y) (z' := w)
  have h3 : dist (Z.w420401 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := w903466.w603083 (Z.w637387 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.w744957, Z.w099838, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem w898439 {m : ℕ} (D : w904492.v999155 M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, w530770 (D.z v) y) / ((k : ℝ) * a₀) ≤ w530770 (Z.w473205 D.v565840 k a₀) (w628217.w220534 (w035765 P) (Z.w420401 y)) := by
  have h := Z.w016087 D y
  rw [w473205, w903466.w126598, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end w507421

end w883580.Field
