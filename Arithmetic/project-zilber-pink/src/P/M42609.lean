import P.M11653
import P.M79938
import P.M57578
import P.M13423
import P.M36426

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w063860
open Matrix w581521.L
open w624951.E (w743646)
open w692049 (w277309)

theorem w418333 {n : ℕ} (A B : w427199 n ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w744206 {n N : ℕ} {A : w427199 n ℤ} {δ : w427199 n ℚ} (h : w277309 A = (N : ℚ) • δ) : w810138.w163463 A = (N : ℝ) • w343542 δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem v040221 (bs : w234091.w175482) (D : w063846) (P : w473129 D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : w427199 D.n ℚ) (N : ℕ) A B, D.v035323 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → w277309 A = (N : ℚ) • δ → w277309 B = (N : ℚ) • δ' → (∀ y ∈ D.X, w343542 δ *ᵥ y = y ↔ y = x) →
    ∃ t : w295602 D.n ℤ, E.w290982 D ⊤ t x ∧ |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := w234091.w475849.v569334 D.n
  obtain ⟨c₂, h₂⟩ := w506958 D
  obtain ⟨b, hb⟩ := (w743646.c (∑ i, ∑ j, (w825663 D.L ℤ i j).natAbs)).mul ((((((((((w743646.c ⌈C⌉₊).mul ((w743646.v011996.mul w743646.v011996).mul (w743646.c (D.n + 1)))).add
    w743646.v011996).add (w743646.c 2)).pow c₁).add (w743646.c (w245364 D))).add (w743646.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i w314287 a a' f => ?_⟩
  have i' : w343542 δ * w343542 δ' = 1 := by rw [← w932100, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have w353001 : (w343542 δ)ᵀ * D.w569409 (w343542 δ *ᵥ x) = D.w569409 x * w343542 δ' := by
    change _ * -(w825663 D.L ℝ * w178655 D.L _) = -(w825663 D.L ℝ * w178655 D.L x) * _
    rw [w954675.w178655 (w381899 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, w954675.w825663 (w381899 h) i']
  rw [(f x m).2 rfl] at w353001
  have w925231 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (w418333 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have w236842 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [w744206 a, w744206 a', transpose_smul, smul_mul_assoc, mul_smul_comm, w353001])
    (by positivity) (by
      rw [w925231, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have w130284 : w234091.w475849.v468098 (w040362 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : w427199 D.n ℤ) : w427199 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (w236842 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [w527828, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : w684624 ((A - (N : ℤ) • (1 : w427199 D.n ℤ) : w427199 D.n ℤ) p) = (N : ℚ) • (δ - 1 : w427199 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [w684624, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 w314287.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ w130284)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem w524655 (re : w883958) (bs : w234091.w175482) : w391856 := fun D _ => by
  obtain ⟨c, PP, c0, w293067⟩ := re D
  choose b hb using fun P => v040221 bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨w314287, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := w293067 x m
  have u := w234091.w380002.v905798 g
  have u' := w234091.w380002.v905798 (inv_mem g)
  have e : ∀ y, w343542 (w430843 γ * δ * w430843 γ⁻¹) *ᵥ y = v089970 γ (w343542 δ *ᵥ v089970 γ⁻¹ y) := fun y => by
    rw [w932100, w932100, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (v286093.w555126 γ), congrFun (v286093.w555126 γ⁻¹)]
  have k : ∀ y, v089970 γ⁻¹ (v089970 γ y) = y := fun y => by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731]
  have k' : ∀ y, v089970 γ (v089970 γ⁻¹ y) = y := fun y => by rw [← v286093.w963817, mul_inv_cancel, v286093.v834731]
  have z : ∀ {A ε}, w277309 A = (N : ℚ) • ε → w277309 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (w430843 γ * ε * w430843 γ⁻¹) := fun q => by
    rw [w418333, w418333, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : w430843 γ * w430843 γ⁻¹ = 1 ∧ w430843 γ⁻¹ * w430843 γ = 1 := w619373 γ
  obtain ⟨t, p, s⟩ := hb P _ (w430843 γ * δ * w430843 γ⁻¹) (w430843 γ * δ⁻¹ * w430843 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨w954675.mul (w954675.mul (w787498 u) h.1) (w787498 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (w430843 γ⁻¹), ← mul_assoc (w430843 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    w314287 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := w954675.w059037 (w787498 (R := ℚ) u) v (w430843 γ⁻¹ *ᵥ w684624 t)
    rw [mulVec_mulVec _ (w656176 ℚ γ) (w430843 γ⁻¹), show w656176 ℚ γ * w430843 γ⁻¹ = 1 from i.1, one_mulVec, show w430843 γ⁻¹ *ᵥ w684624 t = _ from (v286093.w680328 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← w506176, show w343542 (w656176 ℚ γ) *ᵥ w729349 v = _ from congrFun (v286093.w555126 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((w954675.w059037 (w787498 (R := ℝ) u) x (w729349 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← w954675.w825663 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end w581521.w209888.w063860
