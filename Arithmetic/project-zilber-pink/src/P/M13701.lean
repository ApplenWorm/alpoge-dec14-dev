import P.M52653
import P.M86607
import P.M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix hiding inv_zpow
open w581521.w380013 w581521.w380013.K Filter
open MvPolynomial hiding funext
open w692049 (w793557 Eqv w277309 w042895 v558972 v166931)
open w933418 (w940399 v159054 v083616)
open w964983.P (w902096)
variable {D : w063846} {C : D.v410370} {p d M k κ j : ℕ} {α β : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} {x : w295602 D.n ℝ}
theorem w650732 (cn : w964983.w731612) (sl : w234091.SL) : w866483 := fun w962180 cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := w940399 D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (v728589 k β (C.θ 3 · i) y) ≤ p ^ a * v558972 C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (w285445 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((w962180 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (v728589 k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact w414554 (s k _ (w162713 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (w285094 v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (v558972 C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, w940399 D D (p ^ j) α → ∀ y ∈ D.X, v558972 C v (v159054 α y) ≤ p ^ a * v558972 C v y * v.ν (D.w825404 (v083616 α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : w940399 D D (p ^ j) β := by
      have := w138600 (w316940 (inv_mem g)) b
      rwa [e, ← mul_assoc, show w430843 γ⁻¹ * w430843 γ = 1 from (L.w619373 γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := w285094 (C := C) v (x := v159054 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← w788502 cn (w162713 w i) g b' z, ← e, v728589, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (w337968 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, w162713 w, fun α b y z y' z' => ?_⟩
  have w780697 := u _ (w991288 b) (v159054 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((w337968 cn b z').2 α⁻¹)
  simp only [w840396 b, w501138, w964983.P.w827375 cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← w354353, w840396 b, w221738] at w780697
  have n1 := (w285094 (C := C) v z).1
  have w570428 := (w285094 (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left w780697 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (v558972 C v (v159054 α y') * (v.ν (D.w825404 (v083616 α) y) ^ k * v558972 C v y))) * c⟩
end w581521.w438664.Q
