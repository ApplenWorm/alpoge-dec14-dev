module

public import P.M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev w381272 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev v930599 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem w728540 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥) :
    (w550236 (S ⊓ v747052.Sub.v663963 t ⊥) S').map (w381272 (-g)) = w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, v089970 A.M.W t' b = v089970 A.M.W t (v089970 A.M.W g b) := fun b hb => by
    have := v860310.1 (v205885.1 (h₂ hb))
    rwa [w234840, w963817, sub_eq_zero] at this
  refine w998530 fun y => ?_
  simp only [v501117, v695908, v205885, w509559, v860310, w458368, w015096, v834731, w237600,
    w680580, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change v089970 A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + v089970 A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change v089970 A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem w854813 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : w027489 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.w921249 S' t' ≤ d.w921249 S t + 2 * w894435 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := w999643 (w201508 hS t) hS'
  have plus := d.w367085 hS hS' t t' h₃.le
  have w230778 := w617047 d hS hS' t t' h₃.ge
  have cut := w638775 d (w201508 (w999643 hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * w381272 (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := w586584 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := w381272 (-g)) fun x hx => by
    have h₀ := v860310.1 (v205885.1 hx.2)
    rw [snd, w015096, w237600, v834731, zero_add] at h₀
    rw [v205885, v860310, w234840, v834731, w458368, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have w373349 := w907960 d hK (g := w381272 (-g)) (s := w381272 g)
    (by simp [fromBlocks_multiply])
    (w984254 w999214 (fun k i => by simpa using hg k i) w615834 w999214)
  rw [snd, w077890 d (w201508 hS t) hS', w728540 h₁ h₂] at mul
  rw [Fintype.card_sum] at w373349
  linarith

theorem v454453 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : w027489 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.w921249 S' t' ≤ d.w921249 S t + w322504.w553964 (M := A.M) (S.map t) * Real.log N +
      3 * w894435 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, w254376, hgx⟩ := w380485 hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := w854813 d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (w938415 (w504825 hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((w605169 _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [w583701 hx.ne'.isUnit, h₃])
  rw [d.w372065 hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' w254376) (w322504.w847496 (M := A.M) (S.map t))
  have := w075866 (Fintype.card ι + Fintype.card ι')
  linarith

theorem w881442 (hS : A.v968609 S) (hS' : A.v968609 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.w921249 S t₁ + d.w921249 S' t₂ - w894435 (Fintype.card ι + Fintype.card ι') ≤
      d.w921249 (w550236 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := w201508 hS' t₂
  have w069986 : (w550236 S S').map (fromBlocks t₁ t₃ 0 t₂) = w550236 ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨v900321 _, v900321 _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ v900321 _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - v089970 A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ v900321 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [w458368, w237600, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, w537788]
  have w441061 : w550236 S S' ⊓ v747052.Sub.v663963 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥) :=
    w998530 fun x => by
      simp only [v695908, v205885, w509559, w015096, w237600, zero_add, and_assoc]
  have top : d.w921249 (w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.w921249 (w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← w876110 d (κ' := κ') (w999643 hS hK) (fromCols t₁ t₃)]
    refine d.w732075 (w999643 hS hK) fun x hx => ?_
    rw [v205885, v860310, w234840, w458368, w668979, w015096, w237600, w237600,
      v860310.1 (v205885.1 (w509559.1 hx).2.2), add_zero, sub_self]
  have mul := d.w912273 (w999643 hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.w367085 hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := w374008 d (w201508 (w999643 hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [w441061, top, w069986, w077890 d w515103 w515103, w205119 d hS hS'] at mul
  linarith

theorem w769908 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥).map (v930599 ι ι' x) =
      w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * v930599 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← v915491, w394889, w264154, w583701 hx.isUnit, v747052.Sub.v117787,
    v747052.Sub.v117787]

theorem v081207 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.w921249 (w550236 S S') (fromCols t (x • t')) ≤ d.w921249 (w550236 S S') (fromCols t t') +
      w322504.w553964 S' * Real.log |(x : ℝ)| + w894435 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := w201508 (w999643 hS hS') (fromCols t t')
  have plus := d.w367085 hS hS' t t' h
  have w272747 := d.w367085 hS hS' t (x • t') ((w605169 _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * v930599 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := w586584 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := v930599 ι ι' x⁻¹) fun y hy => by
    have h₀ := v860310.1 (v205885.1 hy.2)
    rw [snd, w744018, w015096, w237600, v834731, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [v205885, v860310, w234840, v834731, w458368, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := w769908 (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have w373349 := w907960 d hK (g := v930599 ι ι' x⁻¹) (s := v930599 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (w984254 w999214 w615834 w615834 (w938415 (w504825 w999214 _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have w459166 : w322504.w553964 (M := A.M) ((w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ w322504.w553964 S' := w322504.w168669 <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [w015096, w237600, v834731, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right w459166 (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.w372065 hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at w373349
  linarith

theorem w192617 [DecidableEq ι] [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') {x : ℚ} (hx : x ≠ 0) :
    d.w921249 (w550236 S S') (v930599 ι ι' x) =
      w322504.w553964 S' * Real.log |(x : ℝ)| := by
  rw [d.w689042 hS hS', d.w372065 hS' _ hx, d.w092019 hS, d.w092019 hS', v747052.Sub.v117787, zero_add, zero_add]

theorem w387355 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.w921249 (w550236 S S') (fromCols t (x • t')) +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.w921249 (w550236 S S') (fromCols t t') +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        w322504.w553964 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have w012600 := d.w912273 (w999643 hS hS') (fromCols t t') (v930599 ι ι' x)
  have w860202 := d.w912273 (w201508 (w999643 hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (v930599 ι ι' x)
  have w441061 : (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥) ⊓
      v747052.Sub.v663963 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = w550236 ⊥ (S' ⊓ v747052.Sub.v663963 t' ⊥) :=
    w998530 fun y => by
      simp only [v695908, v205885, w509559, v860310, w015096, w237600, v834731, add_zero, w744018]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at w012600 w860202
  rw [w264154, w583701 hx.isUnit, v747052.Sub.v117787, v747052.Sub.v117787, w192617 d hS hS' hx] at w012600
  rw [w441061, w769908 t t' hx, w192617 d w870049 (w201508 hS' t') hx] at w860202
  rw [w322504.w361357 t' S'] at w012600
  linarith

end w529903
end w357961
