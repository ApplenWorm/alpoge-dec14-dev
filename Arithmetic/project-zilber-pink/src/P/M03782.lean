import P.M38144
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Complex Filter Topology Metric

variable {κ a : Type} [Fintype κ] [DecidableEq κ] [Fintype a] [DecidableEq a]
def w732326 {p q : Type} (A : Matrix p q ℝ) (β : ℝ) : Prop := ∀ i j, |A i j| ≤ β
theorem w732326.mul {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {α β : ℝ} (h : w732326 A α) (h' : w732326 B β) :
    w732326 (A * B) (Fintype.card q * α * β) := fun i j => by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (α * β) fun k _ => ?_).trans_eq (by
    simp [mul_assoc]))
  rw [abs_mul]
  exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
omit [DecidableEq κ] in
theorem w732326.w687699 {p q : Type} {A : Matrix p q ℝ} {α : ℝ} (h : w732326 A α) : w732326 (w687699 κ A) (α ^ Fintype.card κ) := fun I J => by
  show |∏ l, _| ≤ _
  rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => h _ _
theorem w754670 {p q : Type} [Finite p] [Finite q] (A : Matrix p q ℝ) : ∃ β, 1 ≤ β ∧ w732326 A β := by
  obtain ⟨β, h⟩ := (Set.finite_range fun e : p × q => |A e.1 e.2|).bddAbove
  exact ⟨max 1 β, le_max_left _ _, fun i j => (h ⟨(i, j), rfl⟩).trans (le_max_right _ _)⟩

omit [DecidableEq a] in
theorem w663414 {d : ℕ} (hd : d ≠ 0) (Z : Matrix (Fin d) a ℤ) (w512847 : Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul)
    {σ β : ℝ} {R : Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) a ℝ} (hR : R.det ^ 2 = 1) (hV : w732326 V β)
    (e : Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * V.map ofRealHom)) :
    1 ≤ σ ^ 2 * (Fintype.card a * β * β) * d.factorial := by
  have h1 : (Z * Zᵀ).det ≠ 0 := fun h => by
    obtain ⟨v, w573381, h2⟩ := exists_vecMul_eq_zero_iff.2 h
    have h3 : v ᵥ* Z = 0 := dotProduct_self_eq_zero.1 (by
      nth_rw 2 [← mulVec_transpose]
      rw [dotProduct_mulVec, vecMul_vecMul, h2, zero_dotProduct])
    have h4 := w512847 (a₁ := Int.castRingHom ℂ ∘ v) (a₂ := 0) (funext fun j => by
      beta_reduce
      rw [← RingHom.map_vecMul, h3, zero_vecMul]
      simp)
    exact w573381 (funext fun i => by simpa using congrFun h4 i)
  have h2 : (((Z * Zᵀ).det : ℤ) : ℝ) = (σ ^ 2) ^ d * (V * Vᵀ).det := by
    have h3 := (Int.castRingHom ℂ).map_det (Z * Zᵀ)
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, e, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, det_smul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V.map _), det_mul, det_mul, det_transpose,
      ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Fintype.card_fin] at h3
    refine ofReal_injective ?_
    simp only [eq_intCast, ofRealHom_eq_coe] at h3
    generalize (V * Vᵀ).det = t at h3 ⊢
    generalize (Z * Zᵀ).det = s at h3 ⊢
    push_cast
    rw [sq]
    linear_combination h3 + (σ * σ : ℂ) ^ d * t * hR
  have h3 := det_le (abv := AbsoluteValue.abs) (hV.mul (B := Vᵀ) fun i j => hV j i)
  have h4 : (1 : ℝ) ≤ |(((Z * Zᵀ).det : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h1
  rw [h2, abs_mul, abs_of_nonneg (by positivity)] at h4
  rw [Fintype.card_fin, nsmul_eq_mul] at h3
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [mul_left_comm, ← mul_pow, mul_comm] at h5
  have w911673 : 0 ≤ σ ^ 2 * (Fintype.card a * β * β) := mul_nonneg (sq_nonneg _) (by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
  rcases le_total (σ ^ 2 * (Fintype.card a * β * β)) 1 with h | h
  · exact h5.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one w911673 h hd) (Nat.cast_nonneg _))
  · exact one_le_mul_of_one_le_of_one_le h (by exact_mod_cast d.factorial_pos)

theorem v728609 {ι p q : Type} [Fintype p] [Fintype q] (s : Finset ι) (f : ι → Matrix p q ℤ) (hf : Set.InjOn f s) {β : ℝ}
    (hβ : 1 ≤ β) (h : ∀ i ∈ s, w732326 ((f i).map (Int.castRingHom ℝ)) β) :
    (s.card : ℝ) ≤ (3 * β) ^ (Fintype.card q * Fintype.card p) := by
  classical
  have h1 := Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : p => Fintype.piFinset fun _ : q =>
    Finset.Icc (-(⌊β⌋₊ : ℤ)) ⌊β⌋₊) f (fun i hi => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun k =>
      Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 (abs_le.1 (by
        rw [Int.natCast_floor_eq_floor (by linarith), Int.le_floor, Int.cast_abs]
        exact h i hi k l)))) hf
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, ← pow_mul] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_pow, show ((⌊β⌋₊ : ℤ) + 1 - -(⌊β⌋₊ : ℤ)).toNat = 2 * ⌊β⌋₊ + 1 by omega]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  push_cast
  linarith [Nat.floor_le (show 0 ≤ β by linarith)]

def v505362 {P : Type} (S f : P → ℝ) : Prop := ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ p, 1 ≤ S p → 0 ≤ f p ∧ f p ≤ C * S p ^ c
variable {P : Type} {S f g : P → ℝ}
theorem v505362.v011996 : v505362 S S := ⟨1, 1, le_rfl, fun p h => ⟨by linarith, by simp⟩⟩
theorem v505362.const {t : ℝ} (h : 0 ≤ t) : v505362 S fun _ => t := ⟨max 1 t, 0, le_max_left _ _, fun p _ => ⟨h, by simp⟩⟩
theorem v505362.mul (h : v505362 S f) (h' : v505362 S g) : v505362 S fun p => f p * g p := by
  obtain ⟨C, c, h1, h⟩ := h
  obtain ⟨C', c', w860464, h'⟩ := h'
  refine ⟨C * C', c + c', one_le_mul_of_one_le_of_one_le h1 w860464, fun p hp => ⟨mul_nonneg (h p hp).1 (h' p hp).1, ?_⟩⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h p hp).2 (h' p hp).2 (h' p hp).1 (by positivity)
theorem v505362.pow (h : v505362 S f) (k : ℕ) : v505362 S fun p => f p ^ k := by
  induction k with
  | zero => exact v505362.const zero_le_one
  | succ k ih => simpa only [pow_succ] using ih.mul h
theorem v505362.v547905 (h : v505362 S f) : v505362 S fun p => 1 + f p := by
  obtain ⟨C, c, h1, h⟩ := h
  refine ⟨2 * C, c, by linarith, fun p hp => ⟨by linarith [(h p hp).1], ?_⟩⟩
  linarith [(h p hp).2, one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (n := c) hp)]

end w581521.w964983.G
