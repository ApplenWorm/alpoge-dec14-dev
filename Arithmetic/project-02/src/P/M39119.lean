import Mathlib.Algebra.Order.Star.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring

namespace w595962

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    {f : G → A}

private theorem v193183 {n : ℕ} (n₀ : n ≠ 0) {a b : A} (h : n • a = n • b) : a = b :=
  nsmul_right_injective n₀ h

private theorem v490705 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) : f 0 = 0 := by
  have e := h 0 0
  rw [add_zero, sub_zero] at e
  exact v193183 two_ne_zero (by linear_combination (norm := module) -e)

private theorem w937043 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x : G) :
    f (-x) = f x := by
  have e := h 0 x
  rw [zero_add, zero_sub, v490705 h] at e
  linear_combination (norm := module) e

private theorem w673893 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x x' y : G) :
    f (x + x' + y) - f (x + x') - f y = f (x + y) - f x - f y + (f (x' + y) - f x' - f y) := by
  have e₁ := h (x + y) x'
  have e₂ := h (x - y) x'
  have e₃ := h (x' + y) x
  have e₄ := h (x' - y) x
  rw [add_right_comm x y x'] at e₁
  rw [show x - y + x' = x + x' - y by abel] at e₂
  rw [show x' + y + x = x + x' + y by
    abel, show x' + y - x = -(x - y - x') by abel, w937043 h] at e₃
  rw [show x' - y + x = x + x' - y by
    abel, show x' - y - x = -(x + y - x') by abel, w937043 h] at e₄
  exact v193183 (n := 4) (by norm_num) (by
    linear_combination (norm := module) e₁ - e₂ + e₃ - e₄ + 2 • h (x + x') y - 2 • h x y - 2 • h x'
      y)

private def v969489 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) : G →+ G →+ A :=
  .mk' (fun x => .mk' (fun y => f (x + y) - f x - f y) fun y y' => by
    rw [add_comm x, add_comm x, add_comm x, sub_right_comm, w673893 h,
      sub_right_comm (f (y + x)),
      sub_right_comm (f (y' + x))]) fun x x' => AddMonoidHom.ext (w673893 h x x')

private theorem w956489 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x y : G) :
    v969489 h x y = f (x + y) - f x - f y := rfl

private theorem w528589 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i j : ℤ)
    (x y : G) :
    v969489 h (i • x) (j • y) = (i * j) • v969489 h x y := by
  rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, smul_smul, mul_comm]

private theorem w297785 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i : ℤ) (x : G) :
    f (i • x) = i ^ 2 • f x := by
  have self (z : G) : v969489 h z z = 2 • f z := by
    have e := h z z
    rw [sub_self, v490705 h] at e
    rw [w956489]
    linear_combination (norm := module) e
  have e := w528589 h i i x x
  rw [self, self] at e
  exact v193183 two_ne_zero (by linear_combination (norm := module) e)

theorem w936604 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i j : ℤ)
    (x y : G) :
    f (i • x + j • y) = i ^ 2 • f x + (i * j) • (f (x + y) - f x - f y) + j ^ 2 • f y := by
  have e := w528589 h i j x y
  rw [w956489, w956489, w297785 h, w297785 h] at e
  linear_combination (norm := module) e

theorem w020435 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) {β : G →+ G}
    {n u m : ℕ} (n₀ : n ≠ 0)
    (square : ∀ x, β (β x) = n • β x) (reflect : ∀ x, f (n • x - 2 • β x) ≤ n ^ 2 • f x)
      (hm : n + m = u) (x : G) :
    n • f (u • x - 2 • β x) + (4 * m) • f (β x) = (n * u ^ 2) • f x := by
  have expand (k : ℕ) : f (k • x - 2 • β x) =
      k ^ 2 • f x - (2 * k) • (f (x + β x) - f x - f (β x)) + 4 • f (β x) := by
    have e := w936604 h k (-2) x (β x)
    rw [show (k : ℤ) • x + (-2 : ℤ) • β x = k • x - 2 • β x by module] at e
    linear_combination (norm := module) e
  have w922021 := reflect (n • x - 2 • β x)
  rw [map_sub, map_nsmul, map_nsmul, square,
    show n • (n • x - 2 • β x) - 2 • (n • β x - 2 • n • β x) =
    ((n : ℤ) ^ 2) • x by
      module, w297785 h, show ((n : ℤ) ^ 2) ^ 2 • f x = n ^ 2 • n ^ 2 • f x by module] at w922021
  have equal : f (n • x - 2 • β x) = n ^ 2 • f x :=
    v193183 (pow_ne_zero 2 n₀) ((nsmul_le_nsmul_right (reflect x) _).antisymm w922021)
  rw [expand] at equal
  subst hm
  rw [expand]
  linear_combination (norm := module) (n + m) • equal

private theorem v176407 {F S : Type} [Field F] [SetLike S F] [SubringClass S F] {R : S} {x : R} :
    IsUnit x ↔ (x : F) ≠ 0 ∧ (x : F)⁻¹ ∈ R := by
  refine ⟨fun h => ?_, fun h => .of_mul_eq_one ⟨_, h.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))⟩
  obtain ⟨y, e⟩ := h.exists_right_inv
  have e' : (x : F) * y = 1 := congrArg Subtype.val e
  exact ⟨left_ne_zero_of_mul_eq_one e', (eq_inv_of_mul_eq_one_right e') ▸ y.2⟩

theorem w366235 {F : Type} [Field F] (R : Subring F) [IsLocalRing R] :
    ∃ V : ValuationSubring F, R ≤ V.toSubring ∧ ∀ x ∈ R, x⁻¹ ∈ V → x⁻¹ ∈ R := by
  obtain ⟨V, le, hom⟩ := (LocalSubring.mk R).exists_le_valuationSubring
  refine ⟨V, le, fun x hx inv => ?_⟩
  rcases eq_or_ne x 0 with rfl | ne
  · simp
  exact (v176407.1 (hom.map_nonunit ⟨x, hx⟩ (v176407.2 ⟨ne, inv⟩))).2

theorem v703951 {F ι : Type} [Field F] [Fintype ι] {R : Subring F} [IsLocalRing R] {c x : ι →
    F}
    (hc : ∀ i, c i ∈ R) (hx : ∀ i, x i ∈ R) (ne : ∑ i, c i * x i ≠ 0) (inv : (∑ i,
      c i * x i)⁻¹ ∈ R) :
    ∃ i, x i ≠ 0 ∧ (x i)⁻¹ ∈ R := by
  have unit : IsUnit (∑ i, (⟨c i, hc i⟩ * ⟨x i, hx i⟩ : R)) :=
    v176407.2 (by simpa using ⟨ne, inv⟩)
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum unit
  exact ⟨i, v176407.1 (isUnit_of_mul_isUnit_right hi)⟩

end w595962
