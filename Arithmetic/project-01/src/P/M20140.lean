import P.M24211
set_option autoImplicit false

attribute [local irreducible] w456828.w731930

namespace w858682.w757475
open MvPolynomial Height Matrix
open E291425 (w687479)
noncomputable section

theorem v957874 : w858682.M.w013658 := by
  intro α ι V _ _ _ v φ u U hU w573381 hu hφ
  classical
  have w416294 : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace ℚ w687479
  let w685206 : Module.Basis.ofVectorSpaceIndex ℚ w687479 → ι → ℚ := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have w554030 : u = ∑ j ∈ s, b j • (fun l => ((w685206 j l : ℚ) : w687479)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul ℚ (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, w685206, Algebra.smul_def, eq_ratCast]
    ring
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((w685206 j l : ℚ) : w687479)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [w554030, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, w685206 j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : ℚ) : w687479) = v a l • u l by rw [Algebra.smul_def, eq_ratCast, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [w685206]
    ring
  have hws : ∀ l, u l = 0 → w685206 j l = 0 := fun l hl => by
    simp only [w685206, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → ℚ, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule ℚ (ι → w687479) := (LinearMap.ker φ).restrictScalars ℚ
  let E : ({l // u l ≠ 0} → ℚ) →ₗ[ℚ] (ι → w687479) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : ℚ) : w687479) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, Algebra.smul_def, eq_ratCast] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → ℚ := fun a l => v a l.1
  have hR : ∀ a, w901613.w168457 (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    rw [w025425]
    refine (w480399 _).trans ?_
    calc ∑ l, logHeight₁ (R a l) ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← w829395]; exact w573381 a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) w416294
  have hE : E (fun l => w685206 j l.1) = fun l => ((w685206 j l : ℚ) : w687479) := by
    funext l
    change (if h : u l ≠ 0 then ((w685206 j l : ℚ) : w687479) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, Rat.cast_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := w901613.small R (mul_nonneg (Nat.cast_nonneg _) w416294) hR φ'
    ⟨fun l => w685206 j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * w685206 j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have w865456 : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 w865456
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (w456828.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast w018937 _
  push_cast at hT
  have w700477 : w901613.w168457 y ≤ (w456828.T 10 (Fintype.card ι) : ℕ) * U := by
    have w143865 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have w629137 : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg w143865 w416294)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have w694113 : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg w143865 w143865) hU
    have w033666 := mul_le_mul_of_nonneg_right hT w416294
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), w829395, logHeight₁_zero]
      exact mul_nonneg (Nat.cast_nonneg _) w416294
    · rw [dif_pos h, w829395, logHeight₁_div_eq_logHeight]
      calc logHeight ![y ⟨l, h⟩, y m] = logHeight (y ∘ ![⟨l, h⟩, m]) := by
            congr 1; funext i; fin_cases i <;> rfl
        _ ≤ logHeight y := logHeight_comp_le _ _
        _ = w901613.w168457 y := (w025425 y).symm
        _ ≤ _ := w700477
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have w745764 : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : ℚ)) : w687479)) =
        ((y m : ℚ) : w687479)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : ℚ) : w687479)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : ℚ) : w687479) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), Rat.cast_zero, mul_zero]
      · change _ = ((y m : ℚ) : w687479)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : ℚ) : w687479) else 0)
        rw [dif_pos h, dif_pos h, Rat.cast_div, div_eq_inv_mul]
    rw [w745764, map_smul]
    exact smul_ne_zero (inv_ne_zero (Rat.cast_ne_zero.2 hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end w858682.w757475
