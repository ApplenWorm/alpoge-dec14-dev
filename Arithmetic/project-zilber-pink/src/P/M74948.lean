import P.M83407
import P.M60021

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w902915 w886607)
open w230523 (w707904 w277309)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (w277309 (X L)) = w + w277309 ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, w277309 y ∈ U ∧ w230523.w217070 L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (w230523.w450000 ι).1 S
  refine ⟨n, n0, fun L w763331 => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (w230523.w777873 W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := w230523.w542386 b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (w277309 c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := w230523.w542386 (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (w277309 c * (m : ℚ) • φ (w277309 x)).trace := fun x => by
    rw [← w230523.w887630, w230523.w418333, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((w230523.w326862 (RingHom.id ℚ) _ _).trans (w230523.w004690 f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L w763331 => by
      obtain ⟨w, hw, z, hz⟩ := H L w763331
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← w230523.w418333, w230523.w887630, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev v477196 (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | w155687 A}

theorem w209191 (w743280 : w008834) (A : v460876 (g + r) ℚ) : A ∈ v477196 g r ↔ w155687 A := by
  obtain ⟨𝔭, h, -⟩ := (w743280 g r).2.1
  rw [v477196, show {A : v460876 (g + r) ℚ | w155687 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem w544126 {α A : v460876 (g + r) ℚ} (h : v879467 α) (hA : w155687 A) : w155687 (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [w238469, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem w278286 (w743280 : w008834) (w399601 : w573018) {α : v460876 (g + r) ℚ} (h : v879467 α) {𝔪 w123794 : Lie (g + r)} (c : w773707 α 𝔪 w123794) :
    w773707 α (𝔪.normalizer ⊓ v477196 g r) (w123794.normalizer ⊓ v477196 g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, w344644, w209191 w743280]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨w544126 h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using w544126 (w399601 g r α h).1 H

theorem v383748 (x : Ext) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {𝔲 : Sub r} (w419095 : w886607 𝔲) : ∃ v s U L, s.IsSymm ∧
    w279396 (w810138.v804134 (v918804 T)) U L ∧ w773707 (v453658 1 v s) (w240665 𝔲 T) (mk true (w810138.v804134 (v918804 T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, w066881, w894543, w258653, w743280, w399601, w605206⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (w605206 g r T hT).1
  have h1 := ((w258653 g r T hT).2.2.2 _ (w132985 w066881 v hs)).1
  have c := (w399601 g r _ (w132985 w066881 v hs)).2.2.1 𝔲 T hT
  rw [← (w507680 w894543 f.hL2 hT v hs h1).1]
  generalize w913766 (v453658 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (w605206 g r T₁ h1).2.2.1 _ ((w743280 g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(w605206 g r T₁ h1).2.2.2 hw] at t q
  generalize v527400 (w228282.v804134 T₁) = U at t q
  generalize v638756 (w228282.v804134 T₁) = L at t q
  have t' : w279396 (w810138.v804134 (v918804 T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (w419095 b hb), t.2.2.1, fun v w573381 w hw => Submodule.mem_sup_left (t.2.2.2 v w573381 w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : w240665 𝔲 T₁ = mk true (w810138.v804134 (v918804 T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := w228282.v804134 T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := v482476 g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem w765809 (x : Ext) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {𝔲 : Sub r} (w419095 : w886607 𝔲) {𝔩} (hl : v212767 𝔩 (v918804 T)) (A) :
    (A ∈ w902915 𝔲 T → w155687 A ∧ (∀ Y ∈ v537254 (w240665 𝔲 T), A * Y - Y * A ∈ v537254 (w240665 𝔲 T)) ∧ ∃ b ∈ 𝔩, w769232 A - b ∈ w707904 (-w040329 (v918804 T))) ∧
    (w155687 A → (∀ Y ∈ v537254 (w240665 𝔲 T), A * Y - Y * A ∈ w240665 𝔲 T) → (∃ b ∈ 𝔩, w769232 A - b ∈ w707904 (-w040329 (v918804 T))) → A ∈ w902915 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := v383748 x hT w419095
  have w079641 := w060591 x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, w066881, -, -, w743280, w399601, -⟩, -⟩ := x
  have w837989 := w132985 w066881 v hs
  have u := SymplecticGroup.symplectic_det w837989.1
  have w855738 := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have w059037 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, w155687 A → ∃ c w S, w238469 (w769232 A) ∧ v453658 1 v s * A * (v453658 1 v s)⁻¹ = v602622 c (w769232 A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (w294847 m1 w743280 A).1 ((w209191 w743280 A).2 h)
    rw [w855738]
    exact ⟨_, _, _, sp, w875859 w066881 v hs c w S sp⟩
  have pm := (((w743280 g r).2.2 T hT).2.2.2.2.2 𝔲 w419095).1.2.1
  have pb : ∀ A B : v460876 (g + r) ℚ, w155687 A → w155687 B → w769232 (A * B - B * A) = w769232 A * w769232 B - w769232 B * w769232 A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (w294847 m1 w743280 A).1 ((w209191 w743280 A).2 a)
    obtain ⟨c, a, w, S, w609610, -, rfl⟩ := (w294847 m1 w743280 B).1 ((w209191 w743280 B).2 b)
    rw [w059037 _ _ _ _ _ _ _ _ sp w609610, w855738, w855738, w855738]
  have lift : ∀ c, ∀ a ∈ w810138.v804134 (v918804 T), ∀ w ∈ U, ∃ B ∈ w240665 𝔲 T, w769232 B = a ∧ v453658 1 v s * B * (v453658 1 v s)⁻¹ = v602622 c a w 0 := by
    intro d a ha w hw
    have e : v453658 1 v s * ((v453658 1 v s)⁻¹ * v602622 d a w 0 * v453658 1 v s) * (v453658 1 v s)⁻¹ = v602622 d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (w855738 _ _ _ _).symm.trans ((congrArg w769232 (e'.symm.trans e)).trans (w855738 _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (w278286 w743280 w399601 w837989 c A).2 ((w079641 _).2 ?_)⟩
  · have p := (w209191 w743280 A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (w079641 _).1 ((w278286 w743280 w399601 w837989 c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : w769232 A = a := (w855738 _ _ _ _).symm.trans ((congrArg w769232 (e'.symm.trans e)).trans (w855738 _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(w344644 _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : w769232 Y = y := (w855738 _ _ _ _).symm.trans ((congrArg w769232 (e.symm.trans e')).trans (w855738 _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(w768367 f (τ := v918804 T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, w769232 A * w' - (0 : v460876 g ℚ) * w + c' • w - d • w' ∈ U ∧ w601501 w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show v453658 1 v s * (A * Y - Y * A) * (v453658 1 v s)⁻¹ = v602622 d (w769232 A) w S * v602622 c' 0 w' 0 - v602622 c' 0 w' 0 * v602622 d (w769232 A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        w059037 _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, w694113⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, w694113 ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [w601501] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end w228282.w205746
