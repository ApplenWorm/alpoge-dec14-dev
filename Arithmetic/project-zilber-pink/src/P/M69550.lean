import P.M47350
import P.M24996
import P.M08029
import P.M59189

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
open W (w134706 v413262)
open W.w249835 w418758
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : w300491 g} (ε : Fin G ≃ Fin g × Fin r)

theorem w414071 (hτ : τ ∈ w499241 g) (y : w613553 G → ℂ) : w864701 (v231836 ε ℂ τ) y = ∏ k, w864701 τ (v510590 (w221971 ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨v510590 ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [v510590],
    fun n => by ext; simp [v510590]⟩
  simp only [w864701]
  rw [← (w978808 _ fun k => w942234 hτ (v510590 (w221971 ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← w375358, w550212 ε, w959096, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem w184948 (hτ : τ ∈ w499241 g) (M : ℕ) (c : w529675 G M) : w814753 M (v231836 ε ℂ τ) c = ∏ k, w814753 M τ (v510590 (w221971 ε) c k) := by
  simp only [w814753, w416130, w414071 ε hτ]
  rfl
theorem w037661 {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : v231836 e R A = w283160 e R (diagonal fun _ => A) := by
  ext i j
  rw [w578973, w467949, diagonal_apply]
  split_ifs <;> rfl
theorem w147961 (A : w300491 g) : (v231836 ε ℂ A).det = A.det ^ r := by
  rw [w389470, det_submatrix_equiv_self, det_kronecker]
  simp

def v424999 (τ : w300491 g) : v460876 g ℂ := fromBlocks 0 τ 0 1
theorem w451101 {X : v460876 g ℂ} {W : w300491 g} (h : X * w073643 τ = w073643 τ' * W) : X * v424999 τ = v424999 τ' * fromBlocks 0 0 0 W := by
  rw [v424999, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← w073643, h, w073643, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, v424999, fromBlocks_multiply]
  simp
theorem w610894 {X Y : v460876 g ℂ} (h : X * v424999 τ = v424999 τ' * Y) : X * w073643 τ = w073643 τ' * Y.toBlocks₂₂ := by
  rw [v424999, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← w073643, ← fromBlocks_toBlocks Y, v424999, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, w073643, fromRows_mul]
  simp
theorem w786989 (τ : w300491 g) : v231836 (w221971 ε) ℂ (v424999 τ) = v424999 (v231836 ε ℂ τ) := by rw [v424999, w980003, map_zero, map_one, v424999]
theorem w154953 {X : v460876 g ℂ} {W : w300491 g} (h : X * w073643 τ = w073643 τ' * W) :
    v231836 (w221971 ε) ℂ X * w073643 (v231836 ε ℂ τ) = w073643 (v231836 ε ℂ τ') * v231836 ε ℂ W := by
  have := congrArg (v231836 (w221971 ε) ℂ) (w451101 h)
  rw [map_mul, map_mul, w786989, w786989, w980003] at this
  exact w610894 this
theorem w513739 {W W' : w300491 g} (h : w073643 τ * W = w073643 τ * W') : W = W' := by
  simpa [w073643, fromRows_mul] using congrArg toRows₂ h
theorem w950836 {α : v460876 g ℚ} {Δ : w300491 g} (h : w871141 α * w073643 τ = w073643 τ' * Δ) (h0 : Δ.det ≠ 0) :
    w913766 α τ = τ' ∧ (w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (w871141 α), w073643, w073643, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((w871141 α).toBlocks₁₁ * τ + (w871141 α).toBlocks₁₂) * ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem w633778 (h : τ.IsSymm) (h' : τ'.IsSymm) {X : v460876 g ℂ} {Λ : w300491 g} (e : w805591 τ' * X = Λ * w805591 τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * w073643 τ' = w073643 τ * Λᵀ ∧ ∃ W : w300491 g, X * w073643 τ = w073643 τ' * W := by
  have k : ∀ σ : w300491 g, σ.IsSymm → J (Fin g) ℂ * (w805591 σ)ᵀ = w073643 σ := fun σ h => by
    rw [w805591, transpose_fromCols, J, fromBlocks_mul_fromRows, w073643, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * w073643 τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : w805591 τ' * (X * w073643 τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, w805591, w073643, fromCols_mul_fromRows]
      simp
    generalize X * w073643 τ = Y at this ⊢
    rw [← fromRows_toRows Y, w805591, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem v537254 (F F' : v460876 g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : w300491 g}
    (h1 : w994896.w871141 F' * w073643 τ' = w073643 τ * Λ) (h2 : w994896.w871141 F * w073643 τ = w073643 τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : w427199 r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ w913766 α (v231836 ε ℂ τ) = v231836 ε ℂ τ' ∧
      (Λ.det ^ r * ((w871141 α).toBlocks₂₁ * v231836 ε ℂ τ + (w871141 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have w747348 : w994896.w871141 (F' * F) * w073643 τ = w073643 τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have w583709 : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = w283160 (w221971 ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • v231836 (w221971 ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← w037661, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have w780697 : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = w283160 (w221971 ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, w467949, w467949, map_apply, map_apply, ← w096741, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← w589499 ε, w037661, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, w144029 w583709]
  obtain ⟨Y, w991243⟩ : ∃ Y : w300491 G, w994896.w871141 U * w073643 (v231836 ε ℂ τ) = w073643 (v231836 ε ℂ τ) * Y := by
    refine ⟨_, w610894 (Y := w283160 (w221971 ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : w994896.w871141 U = w283160 (w221971 ε) ℂ (T.map (aeval (w994896.w871141 (F' * F)))) := by
      ext i j
      rw [hU, w994896.w899086, w467949, w467949, map_apply, map_apply, ← w994896.w899086, w541277]
    rw [this, ← w786989, w037661, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, w144029 (w451101 w747348)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • v231836 ε ℂ (Λ * W) := w513739 (τ := v231836 ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← w991243, Matrix.mul_assoc, ← w991243, ← Matrix.mul_assoc, ← map_mul, u1, w994896.w946478, w427634, Matrix.smul_mul,
      w154953 ε w747348, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have w702372 : (v231836 ε ℂ Λ).det ≠ 0 := by rw [w147961]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((v231836 ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← w147961 ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ w702372.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← w147961 ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := w950836 (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • v886128 (v231836 (w221971 ε) ℤ F'.adjugate * U)) (τ := v231836 ε ℂ τ)
    (τ' := v231836 ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((v231836 ε ℂ Λ)⁻¹ * Y)) (by
      rw [w946478, w345741, map_mul, Matrix.smul_mul, Matrix.mul_assoc, w991243, ← mul_nonsing_inv_cancel_left _ Y w702372.isUnit,
        ← Matrix.mul_assoc (w073643 _), ← w154953 ε h1, ← w427634, ← Matrix.mul_assoc, ← Matrix.mul_assoc (w994896.w871141 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, w994896.w946478, map_one, nonsing_inv_mul_cancel_left _ _ w702372.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : v231836 (w221971 ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (v231836 (w221971 ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, w780697, ← mul_assoc, mul_assoc _ U U, u1, ← w589499 ε, w731821, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← w851439, ← w466126, ← w231131, ← w231131, this, w475960,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, v886128, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem v939934 : w869455 := fun w456816 cf g => by
  obtain ⟨c₀, r, w575353, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, w456816⟩ := w456816 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, w456816⟩ := w456816 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨w425015, ⟨q₀, q0, w278414, hq⟩, w723876, w162877⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : v886128 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := w633778 hτ.1 hτ'.1 (X := w994896.w871141 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← w345741, hF, w946478, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : w994896.w871141 F' * w073643 τ' = w073643 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, w674330, w399631, -⟩ := (w550940 g).1 τ hτ
    obtain ⟨-, w630743, w367541, -⟩ := (w550940 g).1 τ' hτ'
    have c1 : w994896.w093127 F * w040329 τ = w040329 τ' * w994896.w093127 F := by rw [← w510758, hF, w310661, smul_mul_assoc, mul_smul_comm, w162877]
    have c2 : w814766 τ * w994896.w093127 (F' * F) = (w994896.w093127 F)ᴴ * w814766 τ' * w994896.w093127 F := by
      rw [w814766, w814766, ← eq_neg_of_add_eq_zero_left w674330, ← eq_neg_of_add_eq_zero_left w630743, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, w879750, w596012]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have w085608 : (w994896.w093127 F).det ≠ 0 := by
      rw [← w510758, hF, w310661, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [w425015, q0.ne']
    obtain ⟨w456038, w475049, w303567⟩ := spec w399631 (c2 ▸ w367541.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 w085608.isUnit))) x (by convert hx using 2; exact w779682 _)
    refine ⟨w456038, w475049, w303567.trans ?_⟩
    have : (v886128 (F' * F)).trace = q₀ ^ 2 * w576462 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, w475960, w231131, w231131, w231131, w466126, w851439, hF, w576462]
      simp
      ring
    rw [← w510758, w645496.T.w378253, this]
    have : (q₀ : ℚ) ^ 2 * w576462 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left w723876 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have w669737 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨w456038, w475049, w303567⟩ := sp x hx
    exact ⟨fun h => by simp [h] at w475049, by rwa [← abs_re_eq_norm.2 w456038, abs_of_pos w475049]⟩
  obtain ⟨d1, -, d2⟩ := w966280 _ _ w669737 subset_rfl
  obtain ⟨e1, e2, w694113⟩ := w966280 _ (((q₀ : ℂ) • Λ)ᵀ * W) w669737 fun x hx => by
    obtain ⟨v, v0, w573381⟩ := w648953.1 hx
    refine w648953.2 ⟨w073643 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [w073643] using congrFun h (.inr i)), ?_⟩
    change w994896.w871141 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, w573381, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, w560602⟩ := v537254 ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ w499241 g, ∀ i : w529675 g M, w814753 M (v231836 ε ℂ σ) (fun j => i (w221971 ε j).1) = w814753 M σ i ^ r := fun σ h i => by
    rw [w184948 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [v510590])
  obtain ⟨-, t, t0, ht⟩ := (w456816 _ (w739274 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [w184948 ε hτ, Finset.prod_mul_distrib] using
        v227210 Finset.univ _ (fun _ => B) fun k _ => hs (v510590 (w221971 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((w871141 α).toBlocks₂₁ * v231836 ε ℂ τ + (w871141 α).toBlocks₂₂).det = Δ at w560602 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at w560602
  have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w838305 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have w501625 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have w236842 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have w617143 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have w020316 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have w209388 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (v185148 _ _ w838305)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) w020316) (r.cast_nonneg (α := ℝ))]
    have w574720 := (pow_le_pow_left₀ (by positivity) w209388 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have w251368 := w501625.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (v185148 _ _ w838305)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) w574720
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) w575353
  have w024994 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← w560602, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => w699218 w575353 (by positivity) (mono ?_ w236842)⟩
  · rw [h, zero_pow w575353.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, w024994, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (w316937 q₀ (g * r)) ?_) (ht (.inr fun j => i (w221971 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast w278414.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (w699218 (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (w560602.symm ▸ mono (pow ⟨e2, fun σ => (w694113 σ).trans (w919658 _ _)⟩ r) ?_))
      (ht (.inl fun j => i (w221971 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end w581521.w926680.T
