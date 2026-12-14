module
public import P.M56551
public import P.M64776

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w870778 (P : v921748 k F) : P.1 P.u ≤ 1 := by
  rw [P.w622521.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [w523590 k F] in
private theorem w862526 (P : v921748 k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.w362701 (by simp)

omit [IsAlgClosed k] [w523590 k F] in
private theorem w061831 (P : v921748 k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.w622521
  have hpos := (P.v456744 hy0).2 hy
  rw [← P.w866371, div_eq_mul_inv, ← zpow_neg_one,
    P.v232594 hy0 (zpow_ne_zero _ hu.2.2), P.w674486, hu.2.1]
  omega

private theorem w692824 (P : v921748 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (w028238 P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact w061831 P (P.w350113 ih)

omit [IsAlgClosed k] [w523590 k F] in
private theorem w486939 (P : v921748 k F) (g : F) (a b : ℕ) :
    w028238 P g (a + b) = w028238 P (w028238 P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [w028238, ih]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w280861 (P : v921748 k F) (n : ℕ) : w028238 P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w028238 P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, w862526]
    simp

private theorem w807943 (P : v921748 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    w028238 P (r * P.u) (n + 1) = w028238 P r n := by
  have hu := P.w622521
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : w028238 P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.w406644 hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, w486939, h1]

private theorem w046721 (P : v921748 k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : w028238 P (a + b) n = w028238 P a n + w028238 P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w028238 P (a + b) n - _) / P.u =
      (w028238 P a n - _) / P.u + (w028238 P b n - _) / P.u
    rw [ih, P.w265443 (w692824 P ha n) (w692824 P hb n),
      map_add]
    ring

private theorem w655078 (P : v921748 k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    w028238 P (algebraMap k F c * a) n = algebraMap k F c * w028238 P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w028238 P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((w028238 P a n - _) / P.u)
    rw [ih, P.w254328 (w425345 P c) (w692824 P ha n), w862526,
      map_mul]
    ring

private theorem w493839 (P : v921748 k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    w028238 P (g * P.u ^ (N + j + 1)) (N + j) = w028238 P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (w870778 P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, w807943 P hreg, ih]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w077557 (P : v921748 k F) (g : F) :
    P.1 (g * P.u ^ ((-P.v121985 g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.w622521
  rw [← P.w866371, P.v232594 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.w674486,
    hu.2.1]
  omega

private theorem w940328 (P : v921748 k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    w460630 P g = P.ev (w028238 P (g * P.u ^ (M + 1)) M) := by
  have h0 := w077557 P g
  change P.ev (w028238 P (g * P.u ^ ((-P.v121985 g).toNat + 1)) ((-P.v121985 g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.v121985 g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, w493839 P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, w493839 P h0 j]

private theorem w069408 (P : v921748 k F) {g : F} (hg : P.1 g ≤ 1) :
    w460630 P g = 0 := by
  have hu := P.w622521
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [w940328 P hlt.le]
  exact (P.w406644 hlt.le).2 hlt

theorem w484795 {x : F} (hx : w903725 k x) (P : v921748 k F) (h h' : F) :
    v711957 k x P (h + h') = v711957 k x P h + v711957 k x P h' := by
  set D := w093574 k P.u x
  set M := max (-P.v121985 (h * D)).toNat (-P.v121985 (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := w077557 P (h * D)
    rw [show M + 1 = (-P.v121985 (h * D)).toNat + 1 + (M - (-P.v121985 (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (w870778 P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := w077557 P (h' * D)
    rw [show M + 1 = (-P.v121985 (h' * D)).toNat + 1 + (M - (-P.v121985 (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (w870778 P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change w460630 P ((h + h') * D) = w460630 P (h * D) + w460630 P (h' * D)
  rw [w940328 P h1, w940328 P h2, w940328 P h3, e,
    w046721 P h1 h2, P.w265443 (w692824 P h1 M)
      (w692824 P h2 M)]


theorem w544606 {x : F} (hx : w903725 k x) (P : v921748 k F) (a : k) (h : F) :
    v711957 k x P (algebraMap k F a * h) = a * v711957 k x P h := by
  set D := w093574 k P.u x
  set M := (-P.v121985 (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := w077557 P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (w425345 P a) h1
  change w460630 P (algebraMap k F a * h * D) = a * w460630 P (h * D)
  rw [w940328 P h1, w940328 P h2, e, w655078 P a h1,
    P.w254328 (w425345 P a) (w692824 P h1 M), w862526]


theorem w694222 {x : F} (hx : w903725 k x) (P : v921748 k F) {h : F}
    (hh : P.1 (h * w093574 k P.u x) ≤ 1) : v711957 k x P h = 0 := by
  exact w069408 P hh


theorem w092040 (P : v921748 k F) (n : ℤ) :
    v711957 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.w622521
  change w460630 P (P.u ^ n * w093574 k P.u P.u) = _
  rw [w853243 (w847504 P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have w713276 : n ≠ -1 := by omega
    simp only [w713276, ↓reduceIte]
    apply w069408
    rw [← P.w866371, P.w674486,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [w940328 (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), w862526]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have w713276 : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [w713276, ↓reduceIte]
  rw [w940328 (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    w486939]
  have h1 : w028238 P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), w862526, sub_self, zero_div]
  rw [h1, w280861, ← map_zero (algebraMap k F), w862526]

end w655421
