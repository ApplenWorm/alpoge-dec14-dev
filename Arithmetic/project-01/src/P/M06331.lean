import P.M26280
import P.M93299
import P.M88644

noncomputable section
namespace w439130.w078010
open Matrix w439130.One
open w439130.V.w618655 (v992012 w913216 w951798)

section
variable {L ι : Type} [Field L] {n : ℕ}

private theorem w825274 {α : Type} {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (s : Finset α) (f : α → L)
    {X : ℝ} (hX : 0 ≤ X) (h : ∀ a ∈ s, w (f a) ≤ X) : w (∑ a ∈ s, f a) ≤ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem w083482 (w : AbsoluteValue L ℝ) {m : ℕ} (A : Matrix (Fin m) (Fin m) L)
    (hA : ∀ a b, w (A a b) ≤ 1) : w A.det ≤ m.factorial ∧ (IsNonarchimedean w → w A.det ≤ 1) := by
  have term : ∀ σ : Equiv.Perm (Fin m), w (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) ≤ 1 := fun σ => by
    have hs : w ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => hA _ _
  rw [det_apply']
  refine ⟨(w.sum_le _ _).trans ?_, fun hw => w825274 hw _ _ zero_le_one fun σ _ => term σ⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun σ _ => term σ).trans ?_
  simp [Fintype.card_perm]

private theorem w687155 (M : Matrix ι (Fin n) L) {m : ℕ} (hm : m ≤ n) (r : Fin m → ι) (f : Fin m → Fin n) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, v992012 ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = (M.submatrix r f).det := by
  classical
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (ι × Fin n) ℤ) := Matrix.of fun a b => MvPolynomial.X (r a, f b)
  obtain ⟨-, -, hX, -, -, -, -, -, -, -, -, -, -, w557112, -, -, -⟩ :=
    w951798 (ι × Fin n) (Fin m) 1 0 0 0
  obtain ⟨mono, -⟩ := w951798 (ι × Fin n) (Fin m) (m * (1 + m)) ((n + 1) ^ 2) A.det 0
  refine ⟨A.det, mono ?_ (by simpa using w557112 A fun a b => hX _), ?_⟩
  · have := Nat.mul_le_mul hm (Nat.add_le_add_left hm 1)
    nlinarith
  · rw [AlgHom.map_det]
    congr 1
    ext a b
    simp [A]

private theorem w651764 (M : Matrix ι (Fin n) L) (r : Fin n → ι) (j : Fin (n + 1)) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, v992012 ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = lead M r j :=
  w687155 M j.is_le _ _

private theorem w188078 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : ∀ i, lead M τ i ≠ 0) :
    ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧
      (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
      (∀ l i, Y l i * lead M τ i.succ = v015178 M τ i l) ∧ ∀ a i, a < i → Y (τ a) i = 0 := by
  classical
  choose c h₁ h₂ h₃ using fun i : Fin n => w420624 M τ i (h i.castSucc)
  let C : Matrix (Fin n) (Fin n) L := fun j i => c i j
  let d : Fin n → L := fun i => lead M τ i.succ / lead M τ i.castSucc
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (h _) (h _)
  have hC : C.IsUpperTriangular := fun i j hji => h₂ j i hji
  have w835966 : IsUnit C.det := by
    rw [det_of_isUpperTriangular hC, Finset.prod_eq_one fun i _ => h₁ i]
    exact isUnit_one
  have _inst : Invertible C := C.invertibleOfIsUnitDet w835966
  have w690237 : C⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hC
  have diag : ∀ i, C⁻¹ i i = 1 := fun i => by
    have e := congrFun (congrFun (C.nonsing_inv_mul w835966) i) i
    rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), one_apply_eq] at e
    · simpa [C, h₁] using e
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [w690237 hj, zero_mul]
      · rw [show C j i = 0 from hC hj, mul_zero]
  refine ⟨M * C * diagonal fun i => (d i)⁻¹, diagonal d * C⁻¹, ?_, fun i k hki => ?_, fun i => ?_,
    fun l i => ?_, fun a i hai => ?_⟩
  · rw [Matrix.mul_assoc (M * C), ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun i => (d i)⁻¹ * d i) = fun _ => (1 : L) from funext fun i => inv_mul_cancel₀ (hd i), diagonal_one,
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ w835966]
  · rw [diagonal_mul, w690237 hki, mul_zero]
  · rw [diagonal_mul, diag, mul_one]
    exact div_mul_cancel₀ _ (h _)
  · rw [mul_diagonal, mul_apply, w414413 M τ i (h₁ i) (h₂ i) (h₃ i) l]
    simp only [C, d]
    field_simp
    rw [mul_right_comm, mul_div_cancel_right₀ _ (h _)]
  · rw [mul_diagonal, mul_apply]
    simp only [C]
    rw [h₃ i a hai, zero_mul]

private theorem w136025 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} (hM : M = Y * B) {m : ℕ}
    (hm : m ≤ n) (r : Fin m → ι) (f : Fin m → Fin n) (h : ∀ a b (p : Fin n), m ≤ p → Y (r a) p * B p (f b) = 0) :
    M.submatrix r f = Y.submatrix r (Fin.castLE hm) * B.submatrix (Fin.castLE hm) f := by
  ext a b
  rw [hM, submatrix_apply, mul_apply, mul_apply]
  exact (w470561 hm _ fun p hp => h a b p hp).symm

private theorem w525060 {Y : Matrix ι (Fin n) L} {τ : Fin n → ι} (w722820 : ∀ i, Y (τ i) i = 1)
    (w597482 : ∀ a i, a < i → Y (τ a) i = 0) {m : ℕ} (hm : m ≤ n) :
    (Y.submatrix (τ ∘ Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  rw [det_of_isLowerTriangular _ fun a b hab => ?_]
  · exact Finset.prod_eq_one fun a _ => w722820 _
  · exact w597482 _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem w867146 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} (hM : M = Y * B)
    (hB : ∀ i k, k < i → B i k = 0) (r : Fin n → ι) (j : Fin (n + 1)) :
    lead M r j = (Y.submatrix (r ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le)).det *
      ∏ b : Fin j, B (Fin.castLE j.is_le b) (Fin.castLE j.is_le b) := by
  rw [lead, w136025 hM j.is_le _ _ fun a b p hp =>
      mul_eq_zero_of_right _ (hB p _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))),
    det_mul, det_of_isUpperTriangular (M := B.submatrix _ _) fun a b hab =>
      hB _ _ (Fin.lt_def.2 (by simpa using hab))]
  rfl

private theorem w692187 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} {τ : Fin n → ι}
    (hM : M = Y * B) (hB : ∀ i k, k < i → B i k = 0) (w722820 : ∀ i, Y (τ i) i = 1)
    (w597482 : ∀ a i, a < i → Y (τ a) i = 0) (i k : Fin n) :
    lead M τ i.castSucc * B i k =
      (M.submatrix (τ ∘ Fin.castLE i.2) (Function.update (Fin.castLE i.2) (Fin.last i) k)).det := by
  classical
  rw [w136025 hM i.2 (τ ∘ Fin.castLE i.2) (Function.update (Fin.castLE i.2) (Fin.last i) k) fun a b p hp =>
      mul_eq_zero_of_left (w597482 _ _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))) _,
    det_mul, w525060 w722820 w597482, one_mul, det_of_isUpperTriangular fun a b hab => ?_, Fin.prod_univ_castSucc,
    w867146 hM hB, w525060 w722820 w597482, one_mul]
  · simp only [submatrix_apply, Function.update_of_ne (Fin.castSucc_lt_last _).ne, Function.update_self]
    rfl
  · have hb : b ≠ Fin.last i := (lt_of_lt_of_le hab (Fin.le_last a)).ne
    simp only [submatrix_apply, Function.update_of_ne hb]
    exact hB _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem w389320 (a : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < a), (2 : ℝ) ^ (j : ℕ) = 2 ^ (a : ℕ) - 1 := by
  have ha := a.2
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (a : ℕ) then (2 : ℝ) ^ j else 0), ← Finset.sum_filter,
    show (Finset.range n).filter (· < (a : ℕ)) = Finset.range a by ext j; simp; omega,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

private theorem w958405 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} {τ : Fin n → ι} (hM : M = Y * B)
    (w722820 : ∀ i, Y (τ i) i = 1) (w597482 : ∀ a i, a < i → Y (τ a) i = 0) {w : AbsoluteValue L ℝ}
    (hY : ∀ l i, w (Y l i) ≤ 1) (k : Fin n) {X : ℝ} (hX : ∀ l, w (M l k) ≤ X) (a : Fin n) :
    w (B a k) ≤ 2 ^ (a : ℕ) * X ∧ (IsNonarchimedean w → w (B a k) ≤ X) := by
  classical
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have w214124 : 0 ≤ X := (w.nonneg _).trans (hX (τ a))
  have single : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < a), Y (τ a) j * B j k = B a k := by
    rw [Finset.sum_eq_single_of_mem a (by simp) fun j hj w110581 => ?_, w722820, one_mul]
    rw [w597482 _ _ (lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm w110581)), zero_mul]
  have key : B a k = M (τ a) k + -∑ j ∈ Finset.univ.filter (· < a), Y (τ a) j * B j k := by
    rw [hM, mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < a), single]
    ring
  have w220495 : ∀ j ∈ Finset.univ.filter (· < a), w (Y (τ a) j * B j k) ≤ 2 ^ (j : ℕ) * X ∧
      (IsNonarchimedean w → w (Y (τ a) j * B j k) ≤ X) := fun j hj => by
    have hj := ih j (Finset.mem_filter.1 hj).2
    rw [map_mul]
    exact ⟨(mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans hj.1,
      fun hw => (mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans (hj.2 hw)⟩
  rw [key]
  refine ⟨(w.add_le _ _).trans ?_, fun hw => (hw _ _).trans (max_le (hX _) ?_)⟩
  · rw [w.map_neg]
    have hs := (w.sum_le _ _).trans (Finset.sum_le_sum fun j hj => (w220495 j hj).1)
    rw [← Finset.sum_mul, w389320] at hs
    linarith [hX (τ a)]
  · rw [w.map_neg]
    exact w825274 hw _ _ w214124 fun j hj => (w220495 j hj).2 hw

end

theorem v440553 : v628191 := by
  intro L ι _ n M τ h
  obtain ⟨Y, B, hM, hB, w259668, w556062, w597482⟩ := w188078 M τ h
  have w722820 : ∀ i, Y (τ i) i = 1 := fun i =>
    mul_right_cancel₀ (h i.succ) (((w556062 (τ i) i).trans (w841397 M τ i)).trans (one_mul _).symm)
  have w176023 : ∀ m ≤ n, (m.factorial : ℝ) ≤ 2 ^ n ^ 2 := fun m hm => by
    have h1 := (Nat.factorial_le hm).trans (Nat.factorial_le_pow n)
    have h2 : n ^ n ≤ 2 ^ n ^ 2 := by
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    exact_mod_cast h1.trans h2
  refine ⟨Y, B, hM, hB, w259668, fun l i => ?_, fun i k => ?_, fun w hw c hc => ?_⟩
  · obtain ⟨a, ha, hae⟩ := w651764 M (Function.update (τ : Fin n → ι) i l) i.succ
    obtain ⟨b, hb, hbe⟩ := w651764 M τ i.succ
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae, mul_comm]
    exact w556062 l i
  · obtain ⟨a, ha, hae⟩ := w687155 M i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k)
    obtain ⟨b, hb, hbe⟩ := w651764 M τ i.castSucc
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae]
    exact w692187 hM hB w722820 w597482 i k
  · have w638798 : ∀ l i, w (Y l i) ≤ 1 := fun l i =>
      le_of_mul_le_mul_right (by rw [one_mul, ← map_mul, w556062 l i]; exact hw i l) (w.pos (h i.succ))
    have c1 : 1 ≤ c := hc.elim (fun hc => le_trans (one_le_pow₀ one_le_two) hc) And.left
    refine ⟨w638798, fun k X hX i => ?_, fun τ' j => ?_⟩
    · obtain ⟨h₁, h₂⟩ := w958405 hM w722820 w597482 w638798 k hX i
      have w214124 : 0 ≤ X := (w.nonneg _).trans (hX (τ i))
      rcases hc with hc | ⟨-, hw'⟩
      · refine h₁.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) w214124)
        exact pow_le_pow_right₀ one_le_two (i.2.le.trans (Nat.le_self_pow two_ne_zero n))
      · exact (h₂ hw').trans (le_mul_of_one_le_left w214124 c1)
    · rw [w867146 hM hB τ' j, w867146 hM hB τ j, w525060 w722820 w597482, one_mul, map_mul]
      refine mul_le_mul_of_nonneg_right ?_ (w.nonneg _)
      obtain ⟨h₁, h₂⟩ := w083482 w (Y.submatrix (τ' ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le))
        fun a b => w638798 _ _
      rcases hc with hc | ⟨-, hw'⟩
      · exact h₁.trans ((w176023 j j.is_le).trans hc)
      · exact (h₂ hw').trans c1

end w439130.w078010
