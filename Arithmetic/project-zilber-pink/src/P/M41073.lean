module
public import P.M42020
public import P.M82388
public import P.M94700
public import P.M48772

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w003011
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w626451 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) {P : Nat.Primes} (w572634 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : w081091 sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P w572634
  have w722820 : 1 ≤ sc.Y := by linarith [(sc.w694196 P w572634).2]
  by_cases h : (γ, τ') ∈ w381627
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.w694196 P w572634).1, (sc.w694196 P w572634).2]⟩
    exact w957713 Ji.w321324.1 Ji.le_one w722820 hs
  · rw [ha0 _ h]
    have : w081091 sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [w081091]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w722820)

theorem w630306 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) :
    |w225675 (w.w897876 w381627 J γ X) ^ 2 - w178017.w725294 sc a γ| ≤ o := by
  classical
  obtain ⟨P, w572634, s, hs, E, hE, hd⟩ := w738663.w022634 w w381627 ha0 J hc γ hX
  have h7 := sc.ω.w899016 P w572634
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P w572634).1
  have w513829 : ∀ τ' ∈ s, (γ, τ') ∈ w381627 := fun τ' h => (hs τ').1 h
  have hcone := w738663.w207658 w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), w513829 τ' h⟩).w321324) hE
  have w887369 : w178017.w725294 sc a γ = ∑ τ' ∈ s, w081091 sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold w178017.w725294
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [w081091]
  have w009678 : w225675 (w381257 s fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ')) ^ 2 = w178017.w725294 sc a γ := by
    rw [hcone, w887369]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), w513829 τ' h⟩
    exact w577445 w.w012600 hlo Ji.supp Ji.supp
  set c := w225675 (w381257 s fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ')) with w839225
  set x := w225675 (w.w897876 w381627 J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.w487912
  have he := sc.w126749
  have w251178 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.w174030 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have w060250 : w178017.w725294 sc a γ ≤ D * sc.T := by
    unfold w178017.w725294
    calc ∑ τ', w081091 sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ w259468 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (w626451 w w381627 ha0 J w572634 γ τ').trans sc.w746105
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := w603083 _
  have w421892 : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [w009678, w060250]
  have hx0 : 0 ≤ x := w603083 _
  set δ := 100 * D * sc.e * sc.T with hδ
  have w522544 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) w522544
  rw [← w009678]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem w278294 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) (w122121 : o ≤ 1) :
    w225675 (w.w897876 w381627 J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, w572634, -⟩ := w738663.w022634 w w381627 ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P w572634
  have w722820 : 1 ≤ sc.Y := by linarith [(sc.w694196 P w572634).2]
  have hg := w630306 w w381627 ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.v462080]
  have w578897 : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w722820)
  have w887369 : w178017.w725294 sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold w178017.w725294
    calc ∑ τ', w081091 sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ w259468 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => w626451 w w381627 ha0 J w572634 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have w058584 : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc w225675 (w.w897876 w381627 J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end w883580.Field.v690086.w003011
