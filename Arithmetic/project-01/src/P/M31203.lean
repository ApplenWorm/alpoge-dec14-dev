import Mathlib
import P.M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w668414

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def v129527 : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (v129527 v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def v040221 (x : K) : v129527 v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem w583579 {x : K} (h : 0 ≤ v x) : v040221 v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem w966547 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem v817523 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem w078260 {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem w315292 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    v040221 v (x + y) = v040221 v x + v040221 v y := by
  rw [w583579 hx, w583579 hy, w583579 (w966547 hx hy), ← map_add]; rfl

theorem w574632 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    v040221 v (x * y) = v040221 v x * v040221 v y := by
  rw [w583579 hx, w583579 hy, w583579 (v817523 hx hy), ← map_mul]; rfl

theorem w241795 {x : K} (hx : 0 ≤ v x) : v040221 v (-x) = -v040221 v x := by
  rw [w583579 hx, w583579 (w078260 hx), ← map_neg]; rfl

theorem w668737 : v040221 v (1 : K) = 1 := by
  rw [w583579 (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem w344723 {x : K} (hx : 0 ≤ v x) : v040221 v x = 0 ↔ 1 ≤ v x := by
  rw [w583579 hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem w614243 {x : K} (hx : 1 ≤ v x) : v040221 v x = 0 :=
  (w344723 (le_trans zero_le_one hx)).2 hx

theorem w117547 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    v040221 v x = v040221 v y := by
  have : v040221 v (x - y) = 0 := w614243 h
  rw [sub_eq_add_neg, w315292 hx (w078260 hy), w241795 hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def w476441 (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem w338445 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    (A * B).map (v040221 v) = A.map (v040221 v) * B.map (v040221 v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := v817523 (hA i 0) (hB 0 j)
  have h1 := v817523 (hA i 1) (hB 1 j)
  have h2 := v817523 (hA i 2) (hB 2 j)
  rw [w315292 (w966547 h0 h1) h2, w315292 h0 h1, w574632 (hA i 0) (hB 0 j),
    w574632 (hA i 1) (hB 1 j), w574632 (hA i 2) (hB 2 j)]

theorem w016082 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    w476441 (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact w966547 (w966547 (v817523 (hA i 0) (hB 0 j)) (v817523 (hA i 1) (hB 1 j)))
    (v817523 (hA i 2) (hB 2 j))

end Val

theorem w353356 {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have w313712 : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [w313712, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end w733392.M.w668414

namespace w733392.M.w668414

open Matrix

section w132905

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem w164039 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    (A + B).map (v040221 v) = A.map (v040221 v) + B.map (v040221 v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact w315292 (hA i j) (hB i j)

theorem w247653 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    (A - B).map (v040221 v) = A.map (v040221 v) - B.map (v040221 v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, w315292 (hA i j) (w078260 (hB i j)), w241795 (hB i j), ← sub_eq_add_neg]

theorem w034884 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) :
    (c • A).map (v040221 v) = v040221 v c • A.map (v040221 v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact w574632 hc (hA i j)

theorem w226503 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    w476441 (v := v) (A + B) := fun i j => w966547 (hA i j) (hB i j)

theorem w517458 {A B : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) (hB : w476441 (v := v) B) :
    w476441 (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact w966547 (hA i j) (w078260 (hB i j))

theorem w421805 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : w476441 (v := v) A) :
    w476441 (v := v) (c • A) := fun i j => v817523 hc (hA i j)

variable (θ : Derivation R K K)

theorem w398519 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem v666559 (w026012 : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at w026012

theorem w349983 (hπ : θ π = π) (w026012 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have w452736 := v666559 w026012
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, w026012, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact w966547 h2 (by simp)
  have w713276 : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 w713276
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem w754544 (hπ : θ π = π) (w026012 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : w476441 (v := v) A) (hB : w476441 (v := v) B)
    (w427030 : (A.map (v040221 v)) ^ 3 = 0) (w789047 : (B.map (v040221 v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : w476441 (v := v) Y := by
  have w452736 := v666559 w026012
  have w691715 : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, w026012]; simp
  have step : ∀ k : ℕ, w476441 (v := v) (π ^ (k + 1) • Y) → w476441 (v := v) (π ^ k • Y) := by
    intro k w512847
    set Z := π ^ (k + 1) • Y with w508491
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have w142865 : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, w508491, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have w257201 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [w142865]
      ext i j
      simp only [w508491, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have w418967 : ((Z.map θ).map (v040221 v)) = 0 := by
      ext i j; exact w614243 (hO _ (w512847 i j))
    rw [w257201, w164039 (w421805 hc0 w512847) (w517458 (w016082 hA w512847) (w016082 w512847 hB)),
      w247653 (w016082 hA w512847) (w016082 w512847 hB), w338445 hA w512847, w338445 w512847 hB,
      w034884 hc0 w512847] at w418967
    have hu : IsUnit (v040221 v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (v040221 v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← w574632 hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        w668737]
    have h0 := w353356 (A.map (v040221 v)) (B.map (v040221 v)) (Z.map (v040221 v))
      (-v040221 v ((k + 1 : ℕ) : K)) hu.neg w427030 w789047 (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left w418967).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (w344723 (w512847 i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [w508491, pow_succ]; ring
    rw [h2, AddValuation.map_mul, w026012] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, w476441 (v := v) (π ^ (k + j) • Y) → w476441 (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have w536605 : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, w691715, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, w476441 (v := v) (π ^ k • Y) := by
    simp only [w476441]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact w536605 i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end w132905

end w733392.M.w668414

namespace w733392.M.w668414

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def w868153 (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def w797758 (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (w868153 v x) * w934579 x * diagonal (fun i => (w868153 v x i)⁻¹)) +
    diagonal (fun i => θ (w868153 v x i) / w868153 v x i)

variable {v}

theorem w485904 {x : K} (hx : x ≠ 0) (i : Fin 3) : w868153 v x i ≠ 0 := by
  unfold w868153; split_ifs <;> fin_cases i <;> simp [hx]

theorem w280180 (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have w568271 := hg' 0
  have w345067 := hg' 1
  have w632790 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end w733392.M.w668414

namespace w733392.M.w668414

open Matrix

section w328453

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem w156057 : v040221 v (0 : K) = 0 := w614243 (by simp)

theorem w428535 : v040221 v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, w315292 (by simp) (by simp), w668737]; norm_num

theorem w888939 (hπ : θ π = π) (w026012 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    w476441 (v := v) (w797758 v θ x) ∧ ((w797758 v θ x).map (v040221 v)) ^ 3 = 0 := by
  have w132172 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have w739633 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have w264240 : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := w349983 θ hπ w026012 hO hx0
  have w796211 := w349983 θ hπ w026012 hO w132172
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with w952903
    have hN : w797758 v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w797758, w868153, hx, w934579, w279570, w733392.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, w952903] <;> field_simp <;> ring
    have w427559 : 0 ≤ v lm := lx
    have w365311 : 0 ≤ v mu := by rw [w952903, ← hsub]; exact w796211
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, w952903]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add w427559 hinv
    set h := v040221 v (lm * 2⁻¹) with hh
    have hl : v040221 v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, w574632 h2' (v817523 w427559 w264240), w428535]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have w439592 : v040221 v lm = v040221 v mu := w117547 w427559 w365311 hdiff
    have hm : v040221 v mu = 2 * h := w439592 ▸ hl
    have w371883 : v040221 v (mu * 2⁻¹) = h := by
      rw [w574632 w365311 w264240, hh, w574632 w427559 w264240, w439592]
    have e1 : v040221 v (-(lm * 2⁻¹)) = -h := w241795 (v817523 w427559 w264240)
    have e2 : v040221 v (-lm) = -(2 * h) := by rw [w241795 w427559, hl]
    have hR : (w797758 v θ x).map (v040221 v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, w371883, e1, e2, w156057]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact w427559 | exact w365311 | exact w078260 (v817523 w427559 w264240) | exact v817523 w365311 w264240 | exact w078260 w427559 | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * w733392.a x with w247376
    have hN : w797758 v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w797758, w868153, hx, w934579, w279570, Matrix.mul_apply, Fin.sum_univ_three, w247376] <;>
        first | ring1 | simp [w739633]
    have w551663 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have w291044 : 0 ≤ v (θ x) := le_trans zero_le_one w551663
    have w948946 : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, w247376]; unfold w733392.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact v817523 w264240 (w966547 w796211 (w078260 lx))
    have e1 : v040221 v (-(θ x * 2⁻¹)) = 0 := by
      refine w614243 ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add w551663 w264240
    have e2 : v040221 v (-θ x) = 0 := w614243 (by rwa [AddValuation.map_neg])
    have w694113 : v040221 v (2 * nu) = 2 * v040221 v nu := by rw [w574632 h2' w948946, w428535]
    have hR : (w797758 v θ x).map (v040221 v) = !![0, 2 * v040221 v nu, 0; 0, 0, v040221 v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, w694113, w156057]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact w948946 | exact v817523 h2' w948946 | exact w078260 w291044 | exact w078260 (v817523 w291044 w264240) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end w328453

end w733392.M.w668414

namespace w733392.M.w668414

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem w150060 (hπ : θ π = π) (w026012 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    (w341381 : l' ≠ 0) (w727552 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (w934579 l' * Ψ) - θ l • (Ψ * w934579 l)) :
    0 ≤ v (w868153 v l' 0 * Ψ 0 2 * (w868153 v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, w427030⟩ := w888939 θ hπ w026012 hO h2 w341381 w727552
  obtain ⟨hB, w789047⟩ := w888939 θ hπ w026012 hO h2 w308160 w239942
  have heq := w280180 θ (w868153 v l') (w868153 v l) (w485904 w341381) (w485904 w308160) Ψ (w934579 l') (w934579 l)
    (θ l') (θ l) hΨ
  have hY := w754544 θ hπ w026012 hO hn _ _ _ hA hB w427030 w789047
    (show _ = w797758 v θ l' * _ - _ * w797758 v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end w733392.M.w668414
