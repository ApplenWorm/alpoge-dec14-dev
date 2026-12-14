module
public import P.M19372
public import P.M13299
public import P.M70969
public import P.M00696
public import P.M49523
public import P.M78374
public import P.M64649
public import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem w105655 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (w640087 : w891620 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, w891620 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          w565881 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := w532041
  obtain ⟨w546547, w032096, w350875, hca, w954376⟩ := w201198 f hΔ a
  obtain ⟨w095679, w246440, w644505, hcb, w900884⟩ := w201198 f hΔ b
  have w207513 := w730754 w954376
  have w597214 := w730754 w900884
  set μ := w668754 X₀ (f.τ a) with w795119
  have hμ0 : μ ≠ 0 := w431307 w640087
  obtain ⟨hμ₁, hμ₂⟩ := w625579 w640087
  have w036682 : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, w499597⟩ : ∃ β, β = w246440 / w032096 * μ := ⟨_, rfl⟩
  have w814361 : β ≠ 0 := w499597 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have w098827 : β ∈ w036980 w546547 w095679 := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (w207513 ω).mp hω
    refine (w597214 _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← w036682 m k, w499597]
    field_simp
  have w702887 : ∀ γ ∈ w036980 w546547 w095679, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | w528902
    · exact ⟨0, by simp⟩
    have hγ' : γ * w032096 / w246440 ∈ w036980 (w177084 (f.τ a)) (w177084 (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := w914315.mp hω
      obtain ⟨u, v, huv⟩ := (w597214 _).mp (hγ _ ((w207513 _).mpr ⟨m, k, rfl⟩))
      refine w914315.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, w419022⟩ := w346376 hγ' (div_ne_zero (mul_ne_zero w528902 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [w651748, ← w795119, eq_div_iff hcb] at w419022
    have hγ : γ = k * μ * w246440 / w032096 := by
      rw [w419022]
      field_simp
    rw [hγ, w499597]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ w032096 * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = w032096 * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ w095679.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [w597214]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc w032096 * ((u : ℂ) + v * f.τ b) = w032096 / w246440 * (w246440 * (u + v * f.τ b)) := by field_simp
        _ = w032096 / w246440 * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [w499597]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, w499597]
      field_simp
  let φ := (w691310 hF w350875).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have w271926 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine w790003 w640087 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have w441061 : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change w778996 _ w546547 (ℓ w) = 0 ↔ _
    rw [w827381 hF w350875, w207513]
    constructor
    · rintro ⟨m, k, w062960⟩
      rw [hℓ, div_eq_iff hμ0] at w062960
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← w036682 m k]
        exact mul_left_cancel₀ hca (w062960.trans (by ring))
      obtain ⟨h0, h1⟩ := (w263161 (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, w036682]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, w472461, hcyc⟩ := w740083 (w271926 ▸ w640087.1) hprim φ w441061
  refine ⟨φ w₀, w472461.trans w271926, fun τ h _ w843468 ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact w843468 y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := w702887 _ (w897825 τ hF h hτ₂ w350875 w644505 w098827)
  obtain ⟨m, hm⟩ := w702887 _ (w897825 τ.symm hF (hsymm h) (hsymm hτ₂) w350875 w644505 w098827)
  have w815056 : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ w814361 h1
  have w527694 : ∀ z, τ β * z ∈ w095679.lattice ↔ β * z ∈ w095679.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one w815056 with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := w577245 w095679 w814361
  obtain ⟨s, hs⟩ := w444162 (L := w546547) (L' := L') fun ω hω ↦ (hL' ω).mpr (w098827 ω hω)
  obtain ⟨L'', s'', w382636, hs'', e, he⟩ := w356533 τ hF h hτ₂ w350875 w644505 w814361 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (w827381 hF w350875 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = w778996 _ w546547 t := by
      change w778996 _ w546547 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, w078145 hF w350875,
        (w827381 hF w350875 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((w527694 _).mp ((w382636 _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end w387988.v622112
