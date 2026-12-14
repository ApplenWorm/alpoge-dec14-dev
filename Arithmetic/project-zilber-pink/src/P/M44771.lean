module

public import P.M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev w381272 {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev v930599 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem w758014 [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    w381272 g * w381272 (-g) = 1 := by
  simp [w381272, fromBlocks_multiply, ← fromBlocks_one]

private theorem w829525 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    v930599 ι ι' x * v930599 ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem w973585 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * v930599 ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem w913993 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (w550236 S S').map (v930599 ι ι' x) = w550236 S S' := by
  rw [v747052.Sub.w264154, w583701 hx.isUnit, v747052.Sub.v117787, v747052.Sub.v117787]

theorem w728540 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥) :
    (w550236 (S ⊓ v747052.Sub.v663963 t ⊥) S').map (w381272 (-g)) =
      w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, v089970 A.M.W g v ∈ S.1 := fun v w573381 => h₁ ⟨v, w573381, rfl⟩
  have ht : ∀ v ∈ S'.1, v089970 A.M.W t' v = v089970 A.M.W t (v089970 A.M.W g v) := fun v w573381 => by
    have := v860310.1 (v205885.1 (h₂ w573381))
    rwa [w234840, w963817, sub_eq_zero] at this
  rw [v747052.Sub.w922803 (by simpa using w758014 (-g)) (w758014 g)]
  refine w998530 fun z => ?_
  simp only [v205885, v695908, w509559, v860310, w458368, w015096, v834731,
    w237600, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, w573381⟩
    have h := S.1.sub_mem hu (hg _ w573381)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, w573381⟩, by rwa [ht _ w573381, ← map_add]⟩
  · rintro ⟨⟨hu, w573381⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ w573381), by rwa [map_add, ← ht _ w573381]⟩, w573381⟩

theorem w854813 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : w027489 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.w921249 S' t' ≤ d.w921249 S t + 2 * w894435 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := w201508 hS t
  have w825365 := w999643 hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * w381272 (-g) = fromCols 0 1 := by
    simp [w381272, fromCols_mul_fromBlocks]
  have hfix := w586584 d w825365 (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := w381272 (-g)) (by
      rw [hp]
      intro z hz
      rw [v695908, v205885, v860310, w015096, w237600, zero_add, v834731] at hz
      rw [v205885, v860310, w234840, v834731, w458368, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, w728540 h₁ h₂, w077890 d hK hS'] at hfix
  have w102701 := w907960 d w825365 (w758014 g)
    (w984254 w999214 (fun k i => by simpa using hg k i) w615834 w999214)
  have w243587 := d.w367085 hS hS' t t' h₃.le
  have w091956 := w617047 d hS hS' t t' h₃.ge
  have hfst := w638775 d (w201508 (w999643 hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at w102701
  linarith

theorem v454453 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : w027489 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.w921249 S' t' ≤ d.w921249 S t + w322504.w553964 (M := A.M) (S.map t) * Real.log N +
      3 * w894435 (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, w254376, hgx⟩ := w380485 hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : w027489 (x⁻¹ • g) 1 := w938415 (w504825 hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := w854813 d hS hS' (t := x • t) hg₁
    (by rwa [w583701 (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [w583701 hx0.ne'.isUnit])
  rw [d.w372065 hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR w254376) (w322504.w847496 (M := A.M) (S.map t))
  linarith [w075866 (Fintype.card ι + Fintype.card ι')]

theorem w881442 (hS : A.v968609 S) (hS' : A.v968609 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.w921249 S t₁ + d.w921249 S' t₂ - w894435 (Fintype.card ι + Fintype.card ι') ≤
      d.w921249 (w550236 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := w201508 hS' t₂
  have hSK := w999643 hS hK₂
  have w441061 : w550236 S S' ⊓ v747052.Sub.v663963 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥) := w998530 fun x => by
    simp only [v695908, v205885, w509559, w015096, w237600, zero_add, and_assoc]
  have w018205 : (w550236 S S').map (fromBlocks t₁ t₃ 0 t₂) = w550236 (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine w998530 fun y => ⟨fun _ => ⟨v900321 _, v900321 _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, w779527⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact v900321 _
    obtain ⟨a, ha, w986238⟩ : (fun k => y (.inl k)) - v089970 A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact v900321 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [w458368, w237600, w986238, w779527]
  have hmul := d.w912273 (w999643 hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [w205119 d hS hS', w441061, w018205, w077890 d w515103 w515103] at hmul
  have hcong : d.w921249 (w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.w921249 (w550236 S (S' ⊓ v747052.Sub.v663963 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.w732075 hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      w876110 d hSK]
    intro z hz
    rw [w509559, v695908, v205885, v860310] at hz
    rw [v205885, v860310, w234840, w458368, w668979, w015096]
    funext k
    cases k <;> simp [w237600, hz.2.2]
  have w243587 := d.w367085 hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := w374008 d (w201508 hSK (fromCols t₁ t₃))
  linarith

theorem w769908 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥).map (v930599 ι ι' x) =
      w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥ := by
  rw [v747052.Sub.w922803 (w829525 hx) (by simpa using w829525 (inv_ne_zero hx))]
  refine w998530 fun z => ?_
  simp only [v205885, v695908, w509559, v860310, w458368, w015096, v834731,
    w237600, w744018, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem v081207 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.w921249 (w550236 S S') (fromCols t (x • t')) ≤ d.w921249 (w550236 S S') (fromCols t t') +
      w322504.w553964 S' * Real.log |(x : ℝ)| + w894435 (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := w999643 hS hS'
  have hinv : w027489 (v930599 ι ι' x⁻¹) 1 := w984254 w999214 w615834 w615834
    (w938415 (w504825 w999214 x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := w201508 hX (fromCols t (x • t'))
  have e := d.w912273 hK (v930599 ι ι' x⁻¹) (v930599 ι ι' x)
  rw [(by simpa using w829525 (inv_ne_zero hx0) : v930599 ι ι' x⁻¹ * v930599 ι ι' x = 1),
    d.w092019 hK, v747052.Sub.w814341, inf_bot_eq, d.w384732 w870049 (v747052.Sub.v985778 _)] at e
  have w800715 := w907960 d (w807091 (v930599 ι ι' x) hK) (w829525 hx0) hinv
  have hmul := d.w912273 hX (fromCols t t') (v930599 ι ι' x)
  rw [w973585, w913993 hx0, v930599, d.w689042 hS hS', d.w092019 hS,
    d.w372065 hS' _ hx0, d.w092019 hS',
    v747052.Sub.v117787, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at w800715
  linarith

theorem w192617 [DecidableEq ι] [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') {x : ℚ}
    (hx : x ≠ 0) :
    d.w921249 (w550236 S S') (v930599 ι ι' x) =
      w322504.w553964 S' * Real.log |(x : ℝ)| := by
  rw [v930599, d.w689042 hS hS', d.w092019 hS, d.w372065 hS' _ hx, d.w092019 hS', v747052.Sub.v117787,
    zero_add, zero_add]

theorem w387355 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.w921249 (w550236 S S') (fromCols t (x • t')) +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.w921249 (w550236 S S') (fromCols t t') +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        w322504.w553964 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := w999643 hS hS'
  have h1 := d.w912273 hX (fromCols t t') (v930599 ι ι' x)
  rw [w973585, w913993 hx, w192617 d hS hS' hx] at h1
  have w441061 : w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t (x • t')) ⊥ ⊓
      v747052.Sub.v663963 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        w550236 (⊥ : A.M.Sub ι) (S' ⊓ v747052.Sub.v663963 t' ⊥) := by
    refine w998530 fun z => ?_
    simp only [v695908, v205885, w509559, v860310, w015096, v834731, w237600, w744018,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, w573381⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, w573381, h0⟩
      simp_all
  have h2 := d.w912273 (w201508 hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (v930599 ι ι' x)
  rw [w973585, smul_zero, w441061, w769908 t t' hx,
    w192617 d w870049 (w201508 hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * w322504.w361357 (M := A.M) t' S'
end w529903
end w357961
