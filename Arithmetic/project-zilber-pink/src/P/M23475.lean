import P.M77963
import P.M93026
import P.M02019
import P.M23114
import P.M70020

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 w581521.L w581521.R Matrix
open w810138 (w163463 w654877)
open scoped Kronecker

theorem w832015 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : w654877 c Q χ) (l : c' ≤ c) : w654877 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem w477303 (w537118 : w718370) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : w524132 R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : w654877 (1 / R) ((w163463 P)ᵀ * Q * w163463 P) χ)
    (d : Q.det ≠ 0) (s : (w163463 Y)ᵀ * Q = Q * w163463 Y) (h0 : 0 < ν) (t : (w163463 Y * w163463 Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  w537118 κ R B c Q (w163463 Y) (w163463 P) (w163463 P') (P' * Y * P) χ ν
    (by rw [← w064204, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [w064204, w064204]) w d s h0 t i j

theorem w804970 {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem w343175 (w793615 : w548387) {D : w063846} {R b : ℕ} (s : w224615 D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.v035323 P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := w793615 D.n R s.1 s.2.1.1 (D.w569409 y) (v286093.w716345 hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (w693945.v381367 (j := 1) s.1))
  exact ⟨P, hy, χ, w832015 w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem w415402 {D : w063846} {b₁ b : ℕ} (z : w152828 D b₁) (w747348 : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (w277002 : 0 < b) :
    D.v035323 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨w617143, w020316, w209388⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : w473129 D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have w595790 : (0 : ℝ) < b := by exact_mod_cast w277002
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have w728310 : (1 : ℝ) ≤ b₁ := by exact_mod_cast w747348
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(v286093.w716345 hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ w595790, mul_one]
    have := w020316 i j
    nlinarith
  · have q0 := w617143 m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have w087246 : 0 ≤ m ⬝ᵥ D.w569409 D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ w595790]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR w087246,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) w087246]


theorem w649687 {n : ℕ} (P : w473129 n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (w619373 (R := ℝ) P).1

theorem w021252 (w537118 : w718370) {D : w063846} {R b : ℕ} (s : w224615 D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.v035323 P (1 / R) y → D.v035323 P' (1 / R) y → w421579 b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have w643057 : w524132 (2 * R) := by have := s.1; unfold w524132 at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have w669257 : (0 : ℝ) < R := by have := s.1; unfold w524132 at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have w821038 := ((w810138.w650836 (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have w714711 := w832015 w821038 (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le w669257 (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set w465623 := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set w760190 := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.w569409 y
  have w674330 : a * w465623 = 1 := (w619373 (R := ℝ) P).1
  have w399631 : a' * w760190 = 1 := (w619373 (R := ℝ) P').1
  have e1 : ∀ X, w760190ᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, w399631, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (w465623 * X) = X := fun X => by rw [← Matrix.mul_assoc, w674330, Matrix.one_mul]
  have w694113 : ∀ X, w465623ᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, w674330, transpose_one, Matrix.one_mul]
  have w033666 : ∀ X, a' * (w760190 * X) = X := fun X => by rw [← Matrix.mul_assoc, w399631, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = w465623 * a' := w283727 _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = w760190 * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact w283727 _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with w779249
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with w830699
  have w914208 : G * H = 1 := (w619373 (R := ℝ) (P⁻¹ * P')).1
  have w399875 : H * G = 1 := (w619373 (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have w393421 : w163463 Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [w163463, Y, G, H]
  have t1 : w163463 (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have w396367 : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (v286093.w716345 hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (w649687 P) m0) (w649687 P)) (mul_ne_zero (mul_ne_zero (w649687 P') m0) (w649687 P'))
  have sa' : (w163463 Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * w163463 Y := by
    rw [w393421, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, w694113, w033666]
  have tr : (w163463 Y * w163463 Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [w393421, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, w914208, w399875, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := w477303 w537118 w643057 c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact w714711) w396367 sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem w567332 {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem w236159 {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem w019913 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem w538815 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine w019913 fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem w292207 (w537118 : w718370) {D : w063846} {R : ℕ} (s : w224615 D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : w473129 D.n) y, D.v035323 P (1 / R) y → ∀ i j, |(P⁻¹.1 * w139207 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have w229224 := s.2.1.2
  have w588463 : (1 : ℝ) ≤ R := by have := s.1; unfold w524132 at this; exact_mod_cast (show 1 ≤ R by omega)
  have w595371 : w163463 (w825663 D.L ℤ) = w825663 D.L ℝ := by ext; simp [w163463, w825663]
  have w219224 : ∀ X : w427199 D.n ℤ, w163463 (X ⊗ₖ X) = w163463 X ⊗ₖ w163463 X := fun X => by ext; simp [w163463]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := w229224
  have hk : ∀ i j, |w825663 D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact w236159 (fun a b => w567332 (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set w568829 := D.n * (D.n * (R * R)) with w789554
  have w854993 : ∀ i j, |(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ) i j| ≤ (w568829 * w568829 + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (w825663 D.L ℤ i.1 j.1), abs_nonneg (w825663 D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (w568829 * w568829 + 1) ^ (D.n * D.n) with w185869
  have w680746 : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det| ≤ eK := by have := w019913 w854993; rwa [w680746] at this
  have hK' : ∀ i j, |(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := w538815 w854993 (by omega) i j; rwa [w680746] at this
  have hB : ∀ i j, |w139207 D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(w139207 D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, w041014, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (w825663 D.L ℝ ⊗ₖ w825663 D.L ℝ) * w163463 K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det, adjugate (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ), by
      have : (w825663 D.L ℤ).det ≠ 0 := fun e => w084195 (R := ℝ) D.mem (by rw [← w595371, w163463, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← w595371, ← w219224, ← w064204, mul_adjugate]
      generalize (w825663 D.L ℤ ⊗ₖ w825663 D.L ℤ).det = e
      ext a b; simp only [w163463, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (w139207 D.L ℤ)ᵀ) i j| ≤ e1 := w567332 (by rw [w680746]) hKK' hBt
  set e2 := D.n * (e1 * w568829) with w441559
  have h2 : ∀ i j, |(K' * (w139207 D.L ℤ)ᵀ * w825663 D.L ℤ) i j| ≤ e2 := w567332 (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (w139207 D.L ℤ)ᵀ * w825663 D.L ℤ)) (d • w139207 D.L ℤ) 0 := ⟨_, rfl⟩
  have w190548 : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul w041014 (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have w380176 : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, w680746, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have w351038 : |(w163463 Ab * w163463 Ab).trace| ≤ (T : ℝ) := by
    have t1 := w236159 (w567332 (c := D.n * D.n + D.n) (le_of_eq w380176) w190548 w190548) (le_of_eq w380176)
    have t2 : (w163463 Ab * w163463 Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← w064204]; simp [w163463, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have w821411 : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have w575353 : R ≤ A 0 R := le_rfl
    have w087246 : R * R ≤ A 1 R := w693945.v665522 B w575353 w575353
    have w105579 : D.n * (R * R) ≤ A 2 R := w693945.v665522 B (w693945.up n0) w087246
    have w358612 : w568829 ≤ A 3 R := w693945.v665522 B (w693945.up n0) w105579
    have w862949 : w568829 * w568829 ≤ A 4 R := w693945.v665522 B w358612 w358612
    have w343697 : w568829 * w568829 + 1 ≤ A 5 R := w693945.ad B w862949 (w693945.w220534 B (by decide))
    have w010739 : D.n * D.n ≤ A 1 R := w693945.v665522 B n0 n0
    have w330112 : (w568829 * w568829 + 1) ^ (D.n * D.n) ≤ A 6 R := w693945.w857491 B w343697 (w693945.up w010739)
    have w622047 : (D.n * D.n).factorial ≤ A 6 R := w693945.w249014 B (w693945.up w010739)
    have w092675 : eK ≤ A 7 R := w693945.v665522 B w622047 w330112
    have w098008 : eK * R ≤ A 8 R := w693945.v665522 B w092675 (w693945.up w575353)
    have w776937 : e1 ≤ A 9 R := w693945.v665522 B (w693945.up w010739) w098008
    have w107368 : e1 * w568829 ≤ A 10 R := w693945.v665522 B w776937 (w693945.up w358612)
    have w236228 : e2 ≤ A 11 R := w693945.v665522 B (w693945.up n0) w107368
    have w793506 : e ≤ A 12 R := w693945.ad B w236228 (w693945.up w098008)
    have w694181 : e * e ≤ A 13 R := w693945.v665522 B w793506 w793506
    have qc : D.n * D.n + D.n ≤ A 2 R := w693945.ad B w010739 (w693945.up n0)
    have w788955 : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := w693945.v665522 B (w693945.up qc) w694181
    have w709876 : T ≤ A 15 R := w693945.v665522 B (w693945.up qc) w788955
    have w596454 : T + 1 ≤ A 16 R := w693945.ad B w709876 (w693945.w220534 B (by decide))
    have w735801 : 2 * R ^ 2 ≤ A 2 R := w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.w857491 B w575353 (w693945.w220534 B (by decide)))
    have w342685 : A 1 (2 * R ^ 2) ≤ A 3 R := (w804970 w735801).trans_eq w693945.w400815
    exact w693945.v665522 B (w693945.up w342685) w596454

  have w708367 : w524132 (2 * R ^ 2) := by unfold w524132 at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [w380176]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), w821411, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have w575353 : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le w575353 (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos w575353 2) (by push_cast; nlinarith)
  have p := v286093.w409743 hy
  have w187560 := ((w810138.w650836 _ _ _ _ χ hc w).2 _ χ w).1
  have w850106 := ((w810138.w650836 _ _ _ _ _ m0 ((w810138.w650836 _ Unit _ _ _ (pow_pos hc 2) w187560).1 _ m0 (min_le_right _ _))).2 _ χ
    ((w810138.w650836 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.w569409 y = -((w178655 D.L y)ᵀ * w825663 D.L ℝ) := by rw [w420966 p]; rfl
  have w419095 : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 hy).1
  have a1 : ((d : ℝ) • w139207 D.L ℝ)ᵀ * D.w569409 y = (D.w569409 y ⊗ₖ D.w569409 y) * -(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ) := by
    rw [q, show ∀ X : w427199 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w163463 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (w139207 D.L ℝ), ← w174673.1 (w582246 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (w477303 w537118 w708367 cc (fromBlocks (D.w569409 y ⊗ₖ D.w569409 y) 0 0 (D.w569409 y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show w163463 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (w163463 P.1 ⊗ₖ w163463 P.1) 0 0 (w163463 P.1) by
        ext (a | a) (b | b) <;> simp [w163463]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, w163463] using w832015 w850106 low) (by
      have := (v286093.w716345 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, w419095, transpose_transpose] at a2
      rw [show w163463 Ab = fromBlocks 0 (-(w163463 K' * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ)) ((d : ℝ) • w139207 D.L ℝ) 0 by
        rw [hA, ← w595371]; ext (a | a) (b | b) <;> simp [w163463, w139207, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (w351038.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem w246233 {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem w047999 {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem w484868 {n R N M b b₁ : ℕ} (B : w524132 R) (nR : n ≤ R) (hN : N ≤ A 17 R) (w566685 : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := w693945.v665522 B (w693945.w220534 B (by decide)) hN
  have w087246 : 2 * N + 1 ≤ A 19 R := w693945.ad B q0 (w693945.w220534 B (by decide))
  have w010739 : n * n ≤ A 1 R := w693945.v665522 B n0 n0
  have w105579 : (2 * N + 1) ^ (n * n) ≤ A 20 R := w693945.w857491 B w087246 (w693945.up w010739)
  have w358612 : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := w693945.w857491 B w105579 (w693945.up n0)
  have w693447 : M ^ n ≤ A 1 R := w693945.w857491 B (w566685 : M ≤ A 0 R) n0
  have w710948 : (M ^ n) ^ n ≤ A 2 R := w693945.w857491 B w693447 (w693945.up n0)
  have w862949 := w693945.v665522 B w358612 (w693945.up w710948 : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ w862949
    _ ≤ b := l

theorem w465496 (w537118 : w718370) {D : w063846} {R b b₁ : ℕ} (s : w224615 D R) (w476996 : w530392 D b₁) (l : A 22 R * b₁ ≤ b) (w277002 : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : w473129 D.n → Fin b,
      ∀ P P' y y', D.v035323 P (1 / R) y → D.v035323 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.w499190 M := by
  intro M m0 w566685
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := w292207 w537118 s
  obtain ⟨β, hβ⟩ : ∃ β : w473129 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * w139207 D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → w954675 D.L (a * c⁻¹).1 := fun a c e => w174673.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, w146387, w376242⟩ : ∃ Q : w473129 D.n → w473129 D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, w954675 D.L (w163463 (Q P * P⁻¹).1) := fun P => w883293 (hm _ _ (w146387 P))
  choose Y z w617143 w020316 w209388 using fun P => w816276 _ _ _ D.mem _ ((h1 P).w715738 (w619373 _).1 D.mem)
  have w574720 := fun P => (w209388 P).symm ▸ w421469 (Y P) (mem_connectedComponentIn (w617143 P))
  have w504808 : ∀ P y, D.v035323 P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : w473129 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have w512847 : {z ∈ w715738 D.L | w178655 D.L z = w178655 D.L D.y₀}.Finite := w039743 D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let w561525 : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (w512847.toFinset ×ˢ w561525)
  have mem : ∀ P y, D.v035323 P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (w504808 P y h i j)), Finset.mem_product.2 ⟨w512847.mem_toFinset.2 ⟨w617143 P, w020316 P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have w908345 : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := w246233
    have c2 : w512847.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ w512847]; exact w476996
    have w915672 : w561525.card = (M ^ D.n) ^ D.n := w047999
    simp only [T, Finset.card_product, c1, w915672]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (w484868 s.1 s.2.1.1 hN w566685 l)
  let f : w473129 D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE w908345 (T.equivFin ⟨cl P, h⟩) else ⟨0, w277002⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, w694113⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (w619373 (R := ℝ) (P' * P⁻¹)).1
  have m : w656176 ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := w554838 (h1 P') (w619373 _).1 D.mem (w574720 P') (e2 ▸ w574720 P)
    rw [w376242 P' P e1.symm] at this
    rwa [mulVec_mulVec, w163463, ← w283727, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have w109143 : w323984 D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => w407083 (w883293 a) i D.mem m h) fun v h =>
      ⟨_, w554838 (w883293 a) i D.mem m h, by rw [v089970, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨w109143, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun w694113 p) k)) _

theorem w770974 {F : ℕ → ℕ} (g : w265480 F) (w793615 : w548387) (w537118 : w718370) (w733844 : w280036 F) (w923779 : w226213 F) : w963937 (w733626 F) := by
  intro D R b s l
  have sz : w152828 D (F R) := w923779 D R (F R) s le_rfl
  have w476996 : w530392 D (F R) := w733844 D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have w840385 : R ≤ F R := J.v124077 g R
  have w971503 : w524132 (F R) := le_trans B w840385
  have w485934 : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (w693945.w620359 g h).trans l
  have w277002 : 0 < b := lt_of_lt_of_le (by decide) ((w693945.w220534 w971503 (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (w485934 0 (by decide)))
  refine ⟨w343175 w793615 s ?_, w415402 sz (le_trans (by decide) w971503) ?_ w277002, w021252 w537118 s ?_, w465496 w537118 s w476996 ?_ w277002⟩
  · exact (w804970 w840385).trans (w485934 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans w840385
    have w085608 : F R ≤ A 0 (F R) := le_rfl
    have w087246 : 1 + F R ≤ A 1 (F R) := w693945.ad w971503 (w693945.w220534 w971503 (by decide)) w085608
    have w105579 : (1 + F R) ^ 2 ≤ A 2 (F R) := w693945.w857491 w971503 w087246 (w693945.w220534 w971503 (by decide))
    have w358612 : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := w693945.v665522 w971503 (w693945.up w085608) w105579
    exact (w693945.v665522 w971503 (w693945.up n0) w358612).trans (w485934 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := w693945.v665522 w971503 (w693945.w220534 w971503 (by decide)) w840385
    have w342685 : A 1 (2 * R) ≤ A 2 (F R) := (w804970 q0).trans_eq w693945.w400815
    have w010739 : 2 * D.n + 1 ≤ A 2 (F R) := w693945.ad w971503 (w693945.v665522 w971503 (w693945.w220534 w971503 (by decide)) (nR.trans w840385)) (w693945.w220534 w971503 (by decide))
    exact (w693945.v665522 w971503 w342685 w010739).trans (w485934 3 (by decide))
  · exact (w693945.v665522 w971503 (w804970 w840385 : A 22 R ≤ A 22 (F R)) (w693945.v381367 le_rfl : F R ≤ A 22 (F R))).trans (w485934 23 (by decide))

end w399838.w276988
