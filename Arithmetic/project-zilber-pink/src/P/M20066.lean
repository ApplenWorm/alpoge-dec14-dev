import P.M76228
import P.M31363
import P.M94773
import P.M33054
import P.M08397

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w104513
open w581521 w581521.w063846 w581521.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem w466836 (j k x : ℕ) : w731930 (j + k) x = w731930 j (w731930 k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, w731930, ih, w731930]
theorem w604282 (k : ℕ) {a b : ℕ} (l : a ≤ b) : w731930 k a ≤ w731930 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem w765902 (k x : ℕ) : x ≤ w731930 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem w849435 (b : w524132 X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold w524132 at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem w794211 (b : w524132 X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem v638756 (b : w524132 X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ w731930 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (w794211 b (by decide)))) (w849435 b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem w682385 (h : k ≤ 7 * X) : w731930 k X ≤ ack 6 X := by
  have t : ∀ k, w731930 k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w731930, pow_add]
      have h1 : 2 ^ w731930 k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem v857391 {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem w942729 {b x : w295602 n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def w488775 (X k : ℕ) (M : w427199 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def w144611 (X k : ℕ) (v : w295602 n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : w427199 n ℝ} {v v' : w295602 n ℝ}
theorem v224196 (b : w524132 X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem v780494 (b : w524132 X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast w794211 b h
theorem v580090 (l : n ≤ X) (h : w144611 X k v) (h' : w144611 X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (w942729 h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem w407332 (b : w524132 X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (v224196 b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem w488775.mul (l : n ≤ X) (h : w488775 X k M) (h' : w488775 X k' M') : w488775 X (k + k' + 1) (M * M') := fun i j => v580090 l (h i) fun r => h' r j
theorem w488775.v481252 (l : n ≤ X) (h : w488775 X k M) (h' : w144611 X k' v) : w144611 X (k + k' + 1) (M *ᵥ v) := fun i => v580090 l (h i) h'
theorem w488775.v159054 (h : w488775 X k M) : w488775 X k Mᵀ := fun i j => h j i
theorem w488775.add (b : w524132 X) (h : w488775 X k M) (h' : w488775 X k M') : w488775 X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (w407332 b (h i j) (h' i j))
theorem w488775.up {Y : ℕ} (h : w488775 X k M) (l : (X : ℝ) ^ k ≤ Y) : w488775 Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem v996149 (h : ‖v‖ ≤ X) : w144611 X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem w488775.v308409 {P : w427199 n ℤ} (b : w524132 X) (l : n ≤ X) (d : P.det ≠ 0) (h : w488775 X k (w810138.w163463 P)) : w488775 X (n + k * n) (w810138.w163463 P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(w810138.w163463 P).det| := by
    rw [show (w810138.w163463 P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (w810138.w163463 P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := v780494 b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem v015092 (h : Q.PosSemidef) (u v : w295602 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem w930027 (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := v015092 h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem w492529 (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := v015092 h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def w329807 (M : w427199 n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def v201174 (m : Fin a) : w427199 n ℝ := diagonal fun i => l i m
variable {l}
theorem w329807.add (h : w329807 l M) (h' : w329807 l M') : w329807 l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem w329807.v121055 (h : w329807 l M) (h' : w329807 l M') : w329807 l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem w329807.mul (h : w329807 l M) (h' : w329807 l M') : w329807 l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem w329807.v780494 (h : w329807 l M) (h' : w329807 l M') (m m') : w329807 l ((v201174 l m + M) * (v201174 l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = v201174 l m * M' + M * v201174 l m' + M * M' by rw [← diagonal_mul_diagonal, v201174, v201174]; noncomm_ring]
  exact w329807.add (fun r j e => by simp [v201174, h r j e, h' r j e]) (h.mul h')
theorem w329807.v159054 (h : w329807 l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem v207317 {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem v569334 (b : w524132 X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, w329807 l B ∧ w488775 X 1 B ∧ (v201174 l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : w144611 X (2 * n + k) v := fun i => by
  have w456038 : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (v780494 b (by decide))
  refine (v857391 l (x := fun i => |v i|) w456038 (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 w456038)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, v201174, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (v207317 e).trans ?_
  rw [this, abs_neg]
  refine (w942729 (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem v187697 (b : w524132 X) (x : n ≤ X) {χ : w295602 n ℝ} (c0 : ∀ i, 0 < χ i) (w464246 : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, w329807 l B ∧ w488775 X 1 B ∧ (v201174 l m + B)ᵀ * Q = Q * (v201174 l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have w456038 : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (v780494 b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((v857391 (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) w456038 (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 w456038)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, v201174, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := w942729 (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (w464246 _ _ w.le) (le_trans (by positivity) c))) m0
  have w780697 := w942729 (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (v207317 (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add w780697 u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact v224196 b
end

variable {D : w063846} {x y w w' : w295602 D.n ℝ}
theorem v930430 {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem w478434 {Y : ℕ} (s : v721114 D.L X) (u : X ≤ Y) : v721114 D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem w757149 (s : v721114 D.L X) (h : w144611 X k w) : w488775 X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact v580090 s.1 h (v' := fun r => D.L.c r i j) fun r => v930430 (s.2 r i j)
theorem w172638 (s : v721114 D.L X) : w488775 X 4 (w825663 D.L ℝ) := fun i j => by
  have c : ∀ i, w488775 X 1 (w810138.w163463 (D.L.c i)) := fun i j r => v930430 (s.2 i j r)
  simpa [w825663, trace, w810138.w163463, dotProduct, mul_apply] using
    v580090 s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → w295602 D.n ℝ) (p p' : w427199 D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : w295602 D.n ℝ := ∑ j, r j • N j
def w514675 (r : Fin a → ℝ) (x y : w295602 D.n ℝ) : Prop := D.w062698 (I • v337716 (U N r)) x y
def v157470 (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev w654877 (h : w295602 D.n ℝ) (c : ℤ) (w : w295602 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : w295602 D.n ℝ) : w427199 D.n ℝ := pᵀ * D.w569409 y * p
def v599770 (w : w295602 D.n ℝ) : w427199 D.n ℝ := p' * ad D.L ℝ w * p
def w733344 : w427199 D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def w938593 (y : w295602 D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure w053045 : Prop where
  b : w524132 X
  sl : v721114 D.L X
  e : p * p' = 1
  w814908 : ∀ m i, w654877 (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, w654877 (h k) 2 (N j)
  sz : w488775 X 1 p ∧ w488775 X 1 p' ∧ w488775 X 1 (w825663 D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, w514675 N r x y) ∧ ∀ y, w514675 N r x y → ∀ r' y', w514675 N r' y y' ↔ w514675 N (r' + r) x y'
  w076561 : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, w488775 Y 5 (D.w569409 x) → ∀ t, 0 ≤ t → ∀ y, w514675 N (t • v157470 k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ w731930 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, w654877 (h k) 1 w₁ ∧ w654877 (h k) 2 w₂ ∧ ∀ u y, w654877 (h k) 2 u → D.w062698 (I • v337716 u) x y → w728383 D.L y (h k + w₁ + w₂)
def v601406 (k : ℕ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ w938593 X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, w329807 l (v599770 p p' w) ∧ w488775 X 1 (v599770 p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', w514675 N r y y' → w728383 D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem w648953 (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → w654877 (h m) (b m) w) : w733344 h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (w581521.N.w303720.w638194.1 _ _).1 _ _ (by
    rw [w963047, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, w611040]
    · rw [w758509, smul_mulVec, e m c, smul_smul])
theorem w827376 (c : w295602 D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.w569409 y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem w059609 (hy : y ∈ D.X) : (q p y).PosSemidef := (w915505 hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem w770129 (w : w295602 D.n ℝ) : w ⬝ᵥ D.w569409 y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (w178655 D.L y *ᵥ w)).trace := by
  rw [← w891079, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem v184954 (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem v994369 : D.e2 (I • v337716 (U N 0)) = 1 := by
  rw [show I • v337716 (U N 0) = 0 from funext fun i => by simp [U, v337716]]; simp [e2, w611040]
theorem v356603 (hx : x ∈ D.X) : w514675 N 0 x x := ⟨hx, by simp [v994369]⟩
namespace w053045
variable (s : w053045 X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : w053045 Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := w478434 s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, w076561 := fun Z z => s.w076561 Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem w368920 : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem v104270 : v599770 p p' w * v599770 p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [v599770, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem w587943 : (ad D.L ℝ w * ad D.L ℝ w').trace = (v599770 p p' w * v599770 p p' w').trace := by
  rw [s.v104270, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem w691979 : v599770 p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [v599770, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem w877789 (m) : v599770 p p' (h m + w) = v201174 l m + v599770 p p' w := by
  have : ad D.L ℝ (h m) * p = p * v201174 l m := Matrix.ext fun r i => (congrFun (s.w814908 m i) r).trans (by simp [v201174, mul_comm])
  rw [v599770, w512220, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem v604374 (m) : v599770 p p' (h m) = v201174 l m := by simpa [v599770, w611040] using s.w877789 (w := 0) m
theorem wt {m i} {c : ℤ} (e : w654877 (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.w691979 (w := h m) (w' := w)) i
  rw [s.v604374, v201174, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem w592866 {m} {c : ℤ} (e : w654877 (h m) c w) (c0 : 0 < c) : w329807 l (v599770 p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [v599770, this, w963047, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [w758509, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((w533350 (s.w814908 m i) (s.w814908 m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : w728383 D.L y w) : (v599770 p p' w)ᵀ * q p y = q p y * v599770 p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.w569409 y = D.w569409 y * ad D.L ℝ w := w728383.sym (w915505 hy) e
  simp only [v599770, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.w368920, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.w569409 y), this, Matrix.mul_assoc]
theorem w067924 (hy : y ∈ D.X) {m m'} (e : w728383 D.L y (h m + w)) (e' : w728383 D.L y (h m' + w')) (u : w329807 l (v599770 p p' w)) (u' : w329807 l (v599770 p p' w')) :
    (v201174 l m + v599770 p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.w877789, s.w691979, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((w915505 hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : w329807 l (v599770 p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [v599770, w343292, mul_sub, sub_mul, ← s.v104270, ← s.v104270, s.w877789, s.w877789]
    simpa [mul_comm] using (u.v780494 u' m m').v121055 (u'.v780494 u m' m)
  refine (w770129 (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(w582246 (w915505 hy).1).w059037, e, e', w846479, neg_mulVec, mulVec_neg, neg_neg, s.w587943, (v.mul v).v159054, neg_zero]
theorem v132757 (u : w144611 X k w) : w488775 X (k + 6) (v599770 p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (w757149 s.sl u)).mul s.sl.1 s.sz.1 i j).trans (v780494 s.b (by omega))
theorem w626589 {m} (e : w728383 D.L y (h m + w)) (u : w329807 l (v599770 p p' w)) : (h m + w) ⬝ᵥ D.w569409 y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : w144611 X 7 fun i => l i m := fun i => by simpa [s.v604374, v201174] using s.v132757 (v996149 (s.sz.2.2.2 m)) i i
  rw [w770129, e, w846479, mul_neg, trace_neg, neg_neg, s.w587943, s.w877789, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.v780494 u m m).v159054), trace_diagonal]
  exact (le_abs_self _).trans (v580090 s.sl.1 v v)
theorem v481252 (ℓ) (y : w295602 D.n ℝ) : q p y = diagonal (E l ℓ) * q p (w733344 h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : w954675 D.L (w733344 h ℓ) := w206903 _
  have i : w733344 h ℓ * _ = 1 := w755093 _
  have e : w733344 h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (w648953 (l i) fun m _ => s.w814908 m i) r).trans (by simp [E, mul_comm])
  have m : D.w569409 y = (w733344 h ℓ)ᵀ * D.w569409 (w733344 h ℓ *ᵥ y) * w733344 h ℓ := by
    show -(_ * w178655 D.L y) = _ * -(_ * w178655 D.L _) * _
    rw [g.w178655 i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.w825663 i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem w099964 (ℓ) (y : w295602 D.n ℝ) (i) : q p y i i = q p (w733344 h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.v481252 ℓ y, mul_diagonal, diagonal_mul]; ring
theorem v749107 (hy : y ∈ D.X) (u : w938593 X p l ℓ y) : w488775 X 5 (D.w569409 (w733344 h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (w733344 h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.w099964 ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.v159054.mul s.sl.1 (fun i j => w930027 (w059609 (w421469 _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.w368920, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : w938593 X p l ℓ y) (c : w295602 D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : w733344 h ℓ *ᵥ y ∈ D.X := w421469 _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.v749107 hy u)).mul n κ).mul n s.sz.2.1.v159054) i i
  have d : IsUnit (w825663 D.L ℝ).det := (w084195 D.mem).isUnit
  have := w492529 (v := diagonal (E l ℓ) *ᵥ c) (w059609 (p := p) z) (M := p' * ((w825663 D.L ℝ)⁻¹ * D.w569409 (w733344 h ℓ *ᵥ y) * (w825663 D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * w178655 D.L _) * _ * (_ * (_ * -(_ * w178655 D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (w178655 _ _), w310680 (w915505 z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.w368920]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.v481252 ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((w059609 z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem w708880 {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : w654877 (h m) 2 (U N r) := by
  rw [w654877, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem w190154 (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : w938593 X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : w514675 N (t • v157470 k) x y) : ∃ c ≤ 0, w938593 (w731930 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.w062698 (I • v337716 (w733344 h ℓ *ᵥ _)) (w733344 h ℓ *ᵥ x) (w733344 h ℓ *ᵥ y) := w581521.N.w931005.w754151 _ _ _ _ tr
  rw [v184954, mulVec_smul, w648953 (h := h) (w := U N (v157470 k)) (fun _ => 2) fun m c => s.w708880 fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← v184954] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.w076561 X le_rfl k _ (w421469 _ hx) (s.v749107 hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.w099964 ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem w261236 (k : Fin a) (v : v601406 X N h p p' l (k + 1) x) : ∃ w, w329807 l (v599770 p p' w) ∧ w488775 (w731930 2 X) 1 (v599770 p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', w514675 N r x y' → w728383 D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have w592866 : w329807 l (v599770 p p' (w₁ + w₂)) := by
    rw [v599770, w512220, mul_add, add_mul]; exact (s.w592866 a1 one_pos).add (s.w592866 a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at w592866 H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : w514675 N r x y') =>
    H _ y' (s.w708880 c) t
  have P0 := P 0 (fun _ _ => rfl) x (v356603 hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.v481252 n (v569334 (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.w067924 hx (c 0 (fun _ _ => rfl) x (v356603 hx)) P0 a w592866⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, w827376, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.w626589 P0 w592866) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, w592866, (s.v132757 (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (v638756 s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (w407332 s.b (B i) ((v996149 (s.sz.2.2.2 k) i).trans (v780494 s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem v512875 (k : Fin a) (v : v601406 X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : w514675 N (t • v157470 k) x y) : v601406 (w731930 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, w329807 l (v599770 p p' w) ∧ w488775 (w731930 6 X) 1 (v599770 p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.w261236 k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, w466836 4 2]; exact_mod_cast w765902 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast w765902 6 _))
  obtain ⟨hx, ⟨ℓ, w702372, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.w190154 k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos w702372 (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r w575353 y' t' => P (r + t • v157470 k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [w575353 j (by omega), v157470, show ¬ j ≤ k by omega]
theorem fin (v : v601406 X N h p p' l 0 y) {Y : ℕ} (c : w731930 2 X ≤ Y) : ∃ χ, w810138.w654877 (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, w702372, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (v638756 s.b e).trans (Nat.cast_le.2 c)
  have w253539 : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (w104513.v224196 s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (w059609 hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ w253539]
  · refine (v187697 s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (w702372 m))) 2) (fun m => ?_) (fun i j e => w930027 (w059609 hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.w877789 m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (v356603 hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((w059609 hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : w488775 X 1 (q p x)) {T : ℕ → ℝ} (w464246 : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, w514675 N (fun i => T (max i k)) x y → v601406 (w731930 (6 * j) X) N h p p' l k y := by
  have w744651 : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (w464246 (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((w337615 D).2.2 x hx).2.2.2 _ x (v994369 (N := N) ▸ ⟨by simp, by simp⟩) (v356603 hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, w731930] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => w744651 _
    rw [mul_add, add_comm, w466836]
    refine (s.up (w765902 _ X)).v512875 ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (w464246 k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [v157470, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [v157470, Fin.le_def, c, c.le]
end w053045


end w399838.v999912.w104513
