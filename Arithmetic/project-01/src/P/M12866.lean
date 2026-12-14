module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace w439130.w056416

open Matrix

def w197299 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  (U.map ((↑) : ℤ → ℝ))ᵀ * Y * U.map ((↑) : ℤ → ℝ)

theorem w570194 {n : Type*} [Fintype n] (U V : Matrix n n ℤ) (Y : Matrix n n ℝ) :
    w197299 (U * V) Y = w197299 V (w197299 U Y) := by
  have h : (U * V).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * V.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [w197299, h, transpose_mul, Matrix.mul_assoc]

def w652666 {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
    (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    Y = Nᵀ * diagonal d * N

private lemma w006253 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (i j : Fin g) : (Nᵀ * diagonal d * N) i j = ∑ k, N k i * d k * N k j := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

private lemma w255785 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ)
    (d x : Fin g → ℝ) : x ⬝ᵥ (Nᵀ * diagonal d * N) *ᵥ x = ∑ k, d k * (N *ᵥ x) k ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma w139491 {g : ℕ} {d : Fin g → ℝ} (hd : ∀ i, 0 < d i)
    (hs : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) :
    ∀ i j : Fin g, i ≤ j → d i ≤ 2 ^ g * d j := by
  have key : ∀ n : ℕ, ∀ i j : Fin g, (j : ℕ) = i + n → d i ≤ 2 ^ n * d j := by
    intro n
    induction n with
    | zero =>
      intro i j h
      have : i = j := Fin.ext (by omega)
      subst this
      simp
    | succ n ih =>
      intro i j h
      have hj := j.isLt
      have hk : (i : ℕ) + n < g := by omega
      have h1 := ih i ⟨i + n, hk⟩ rfl
      have h2 := hs ⟨i + n, hk⟩ j (by simp only; omega)
      calc d i ≤ 2 ^ n * d ⟨i + n, hk⟩ := h1
        _ ≤ 2 ^ n * (2 * d j) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ (n + 1) * d j := by ring
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  have hj := j.isLt
  calc d i ≤ 2 ^ ((j : ℕ) - i) * d j := key _ i j (by omega)
    _ ≤ 2 ^ g * d j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (hd j).le

def w158298 (g : ℕ) : ℕ := (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

theorem w343104 (g : ℕ) : 0 < w158298 g := by
  unfold w158298
  positivity

theorem w652666.w975528 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (w513829 : w652666 Y) :
    (∀ x : Fin g → ℝ, 1 / (w158298 g : ℝ) * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
      (∀ i j, i ≤ j → 1 / (w158298 g : ℝ) * Y i i ≤ Y j j) ∧
        ∀ i j, 1 / (w158298 g : ℝ) * |Y i j| ≤ Y i i := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 + 2 * (g : ℝ) ^ 2 * 2 ^ g := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [show (0 : ℝ) ≤ 2 * (g : ℝ) ^ 2 * 2 ^ g by positivity]
  set K : ℝ := B ^ g with hK
  have hK0 : 0 ≤ K := pow_nonneg hB0.le g
  set T : ℝ := ((g : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ g) ^ 2 * (K + 1) with hT
  have w404670 : 0 < T := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hA1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have hA2 : (2 : ℝ) ^ g ≤ ((2 : ℝ) ^ g) ^ 2 := by nlinarith
  have hg1 : (g : ℝ) ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have hg2 : (g : ℝ) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have w236722 : (g : ℝ) * ((2 : ℝ) ^ g) ^ 2 ≤ T := by
    calc (g : ℝ) * ((2 : ℝ) ^ g) ^ 2 = (g : ℝ) * ((2 : ℝ) ^ g) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((g : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ g) ^ 2 * (K + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hg1 (by positivity)) (by linarith) zero_le_one
          (by positivity)
  have w416322 : (g : ℝ) * 2 ^ g ≤ T :=
    (mul_le_mul_of_nonneg_left hA2 hg0).trans w236722
  have w789912 : (g : ℝ) ^ 2 * 2 ^ g * K ≤ T :=
    mul_le_mul (mul_le_mul hg2 hA2 (by positivity) (by positivity)) (by linarith) hK0
      (by positivity)
  have key : ∀ M X Z : ℝ, 0 ≤ Z → M ≤ T → X ≤ M * Z → 1 / T * X ≤ Z := by
    intro M X Z w512847 w463283 hX
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ w404670]
    nlinarith [mul_le_mul_of_nonneg_right w463283 w512847]
  have hcast : (w158298 g : ℝ) = T := by
    have h4 : (4 : ℝ) ^ g = ((2 : ℝ) ^ g) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hT, hK, hB, w158298]
    push_cast
    rw [h4]
  rw [hcast]
  obtain ⟨N, d, hN1, w595136, w807147, hd, hs, hY⟩ := w513829
  have w702938 := w139491 hd hs
  have hentry : ∀ i j, Y i j = ∑ k, N k i * d k * N k j := by
    intro i j
    rw [hY]
    exact w006253 N d i j
  have habs : ∀ k j, |N k j| ≤ 1 := by
    intro k j
    rcases lt_trichotomy k j with h | h | h
    · linarith [w807147 k j h]
    · subst h
      simp [hN1]
    · simp [w595136 k j h]
  have w220495 : ∀ i j k, |N k i * d k * N k j| ≤ 2 ^ g * d i := by
    intro i j k
    rcases le_or_gt k i with h | h
    · rw [abs_mul, abs_mul, abs_of_pos (hd k)]
      calc |N k i| * d k * |N k j| = d k * (|N k i| * |N k j|) := by ring
        _ ≤ d k * 1 :=
          mul_le_mul_of_nonneg_left ((mul_le_mul (habs k i) (habs k j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) (hd k).le
        _ = d k := mul_one _
        _ ≤ 2 ^ g * d i := w702938 k i h
    · rw [w595136 k i h, zero_mul, zero_mul, abs_zero]
      exact (mul_pos (by positivity) (hd i)).le
  have w629514 : ∀ i, d i ≤ Y i i := by
    intro i
    rw [hentry]
    have h := Finset.single_le_sum (f := fun k => N k i * d k * N k i)
      (fun k _ => by nlinarith [mul_nonneg (hd k).le (sq_nonneg (N k i))]) (Finset.mem_univ i)
    simpa [hN1] using h
  have w811583 : ∀ j, Y j j ≤ g * 2 ^ g * d j := by
    intro j
    rw [hentry]
    calc ∑ k, N k j * d k * N k j ≤ ∑ _k : Fin g, 2 ^ g * d j :=
          Finset.sum_le_sum fun k _ => (le_abs_self _).trans (w220495 j j k)
      _ = g * 2 ^ g * d j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hoff : ∀ i j, |Y i j| ≤ g * 2 ^ g * d i := by
    intro i j
    rw [hentry]
    calc |∑ k, N k i * d k * N k j| ≤ ∑ k, |N k i * d k * N k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin g, 2 ^ g * d i := Finset.sum_le_sum fun k _ => w220495 i j k
      _ = g * 2 ^ g * d i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨fun x => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [hY, w255785, ← hY]
    set Q := ∑ k, d k * (N *ᵥ x) k ^ 2 with hQ
    have w307765 : 0 ≤ Q := Finset.sum_nonneg fun k _ => mul_nonneg (hd k).le (sq_nonneg _)
    have w593853 : ∀ j, d j * (N *ᵥ x) j ^ 2 ≤ Q := fun j =>
      Finset.single_le_sum (f := fun k => d k * (N *ᵥ x) k ^ 2)
        (fun k _ => mul_nonneg (hd k).le (sq_nonneg _)) (Finset.mem_univ j)
    have w354342 : ∀ j, (N *ᵥ x) j = x j + ∑ m ∈ Finset.univ.filter (fun m => j < m), N j m * x m := by
      intro j
      have hsplit : ∀ m, N j m * x m =
          (if j = m then x m else 0) + (if j < m then N j m * x m else 0) := by
        intro m
        rcases lt_trichotomy j m with h | h | h
        · simp [h, h.ne]
        · subst h
          simp [hN1]
        · simp [h.ne', not_lt.2 h.le, w595136 j m h]
      rw [Finset.sum_filter]
      change ∑ m, N j m * x m = _
      rw [Finset.sum_congr rfl (fun m _ => hsplit m), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    have w920414 : ∀ n : ℕ, ∀ j : Fin g, g ≤ (j : ℕ) + n → d j * x j ^ 2 ≤ B ^ n * Q := by
      intro n
      induction n with
      | zero =>
        intro j hj
        have := j.isLt
        omega
      | succ n ih =>
        intro j hj
        set F := Finset.univ.filter (fun m : Fin g => j < m) with hF
        set S := ∑ m ∈ F, N j m * x m with hS
        have hxj : x j = (N *ᵥ x) j - S := by rw [w354342 j]; ring
        have w165002 : (F.card : ℝ) ≤ g := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin g)) (fun m => j < m)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        have w109975 : 0 ≤ B ^ n := pow_nonneg hB0.le n
        have hmem : ∀ m ∈ F, d j * (N j m * x m) ^ 2 ≤ 2 ^ g * B ^ n * Q := by
          intro m hm
          have hjm : j < m := (Finset.mem_filter.1 hm).2
          have h1 : N j m ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [habs j m, abs_nonneg (N j m)]
          have h2 := ih m (by have : (j : ℕ) < m := hjm; omega)
          have h3 := w702938 j m hjm.le
          calc d j * (N j m * x m) ^ 2 = N j m ^ 2 * (d j * x m ^ 2) := by ring
            _ ≤ 1 * (d j * x m ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (hd j).le (sq_nonneg _))
            _ = d j * x m ^ 2 := one_mul _
            _ ≤ 2 ^ g * d m * x m ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
            _ = 2 ^ g * (d m * x m ^ 2) := by ring
            _ ≤ 2 ^ g * (B ^ n * Q) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 ^ g * B ^ n * Q := by ring
        have hS2 : d j * S ^ 2 ≤ (g : ℝ) ^ 2 * (2 ^ g * B ^ n * Q) := by
          have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := fun m => N j m * x m)
          have hsum : ∑ m ∈ F, d j * (N j m * x m) ^ 2 ≤ F.card * (2 ^ g * B ^ n * Q) := by
            have := Finset.sum_le_sum hmem
            rwa [Finset.sum_const, nsmul_eq_mul] at this
          have hP : 0 ≤ 2 ^ g * B ^ n * Q := by positivity
          calc d j * S ^ 2 ≤ d j * (F.card * ∑ m ∈ F, (N j m * x m) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (hd j).le
            _ = F.card * ∑ m ∈ F, d j * (N j m * x m) ^ 2 := by
                rw [mul_left_comm, Finset.mul_sum]
            _ ≤ F.card * (F.card * (2 ^ g * B ^ n * Q)) :=
                mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
            _ ≤ g * (g * (2 ^ g * B ^ n * Q)) := by
                have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
                exact mul_le_mul w165002 (mul_le_mul_of_nonneg_right w165002 hP)
                  (mul_nonneg hF0 hP) hg0
            _ = (g : ℝ) ^ 2 * (2 ^ g * B ^ n * Q) := by ring
        have hsq : d j * x j ^ 2 ≤ 2 * (d j * (N *ᵥ x) j ^ 2) + 2 * (d j * S ^ 2) := by
          have e : 2 * (d j * (N *ᵥ x) j ^ 2) + 2 * (d j * S ^ 2) - d j * ((N *ᵥ x) j - S) ^ 2 =
              d j * ((N *ᵥ x) j + S) ^ 2 := by ring
          have := mul_nonneg (hd j).le (sq_nonneg ((N *ᵥ x) j + S))
          rw [hxj]
          linarith
        have w290141 : Q ≤ B ^ n * Q := le_mul_of_one_le_left w307765 (one_le_pow₀ hB1)
        calc d j * x j ^ 2 ≤ 2 * Q + 2 * ((g : ℝ) ^ 2 * (2 ^ g * B ^ n * Q)) := by
              linarith [w593853 j]
          _ ≤ 2 * (B ^ n * Q) + 2 * ((g : ℝ) ^ 2 * (2 ^ g * B ^ n * Q)) := by linarith
          _ = B ^ (n + 1) * Q := by rw [pow_succ, hB]; ring
    have w264725 : ∀ j, d j * x j ^ 2 ≤ K * Q := fun j => w920414 g j (by omega)
    apply key ((g : ℝ) ^ 2 * 2 ^ g * K) _ _ w307765 w789912
    calc ∑ j, Y j j * x j ^ 2 ≤ ∑ j : Fin g, (g * 2 ^ g) * (d j * x j ^ 2) :=
          Finset.sum_le_sum fun j _ =>
            (mul_le_mul_of_nonneg_right (w811583 j) (sq_nonneg (x j))).trans_eq (by ring)
      _ ≤ ∑ _j : Fin g, (g * 2 ^ g) * (K * Q) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (w264725 j) (by positivity)
      _ = (g : ℝ) ^ 2 * 2 ^ g * K * Q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · apply key ((g : ℝ) * ((2 : ℝ) ^ g) ^ 2) _ _ (by linarith [w629514 j, hd j]) w236722
    calc Y i i ≤ g * 2 ^ g * d i := w811583 i
      _ ≤ g * 2 ^ g * (2 ^ g * d j) := mul_le_mul_of_nonneg_left (w702938 i j hij) (by positivity)
      _ ≤ g * 2 ^ g * (2 ^ g * Y j j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w629514 j) (by positivity))
            (by positivity)
      _ = g * ((2 : ℝ) ^ g) ^ 2 * Y j j := by ring
  · apply key ((g : ℝ) * 2 ^ g) _ _ (by linarith [w629514 i, hd i]) w416322
    calc |Y i j| ≤ g * 2 ^ g * d i := hoff i j
      _ ≤ g * 2 ^ g * Y i i := mul_le_mul_of_nonneg_left (w629514 i) (by positivity)

theorem w652666.w679839 (g : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, w652666 Y →
    (∀ x : Fin g → ℝ, c * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧ (∀ i j, i ≤ j → c * Y i i ≤ Y j j) ∧
      ∀ i j, c * |Y i j| ≤ Y i i :=
  ⟨1 / w158298 g, one_div_pos.mpr (Nat.cast_pos.mpr (w343104 g)), fun _ w513829 =>
    w513829.w975528⟩

end w439130.w056416
