module

public import P.M65761
public import P.M09036
public import P.M29141
public import P.M77663
public import P.M47159
public import P.M68880

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w203464 (E : w541013 L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w806963 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 w806963.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.w751549.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem w334452 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : w131897 → w778835 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.w745515 f n m F Λ → f a τ i ≠ 0 →
      w668408 E.w E.sc m q → E.w450967 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.w348346 * ∑ j ∈ Finset.range (f a τ i), E.w726304 (w755153 f) (E.w889942 (τ, i)) (E.w134352 i) j -
          (Real.sqrt E.N₁)⁻¹ * w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ i (f a τ i))) q X) *
            w225675 (E.v911147 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i (f a τ i))) q X)
          (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := w789902.w241599 hH (k + 2)
  obtain ⟨c₂, h₂⟩ := v940478 hH (k + 2)
  obtain ⟨c₃, h₃⟩ := w789902.w488326 hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI w741467 w223311 w930558 w077494 hX => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  have w437110 : i + E.m₁ < E.w646443 := hI.w882822 a τ i w741467
  have w838541 : i < E.w646443 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.w646443 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 w838541⟩
  have hV : E.w889942 (τ, i) ∈ E.v908082 := by
    unfold v908082
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, w755153 f τ' j ≠ 0 → j + E.m₁ < E.w646443 := by
    intro τ' j h
    unfold w755153 at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.w882822 b τ' j hb
  have w790002 : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ w081952 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have w369937 : f a τ i ≤ F := by
    calc f a τ i ≤ w755153 f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.w454603 (w755153 f) (E.w889942 (τ, i)) := by
          unfold w454603
          have w304552 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.w889942 x = E.w889942 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => w755153 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) w304552
      _ ≤ F := hI.w233219 _
  have hm1 : 1 ≤ m := hI.w098468.trans hI.n_le_m
  have e₁ := h₁ E w371426 f n m F Λ q X a τ i hI w741467 w223311 w930558 w077494 hX
  have e₂ := h₂ E w463963 m F q (E.w784329 (w755153 f) (E.w889942 (τ, i))) τ i (f a τ i) X hm1 hI.w768334
    hI.w032480 hI.w206267 (E.w528282 (w755153 f) hV).1
    (fun j => (E.w097801 hI hV j).trans hI.w278038)
    (fun j hj => E.w715730 (w755153 f) hV ((hI.w233219 _).trans hj))
    (fun j _ => (E.w479674 (w755153 f) hf w790002 hV j).1)
    (fun j => (E.w479674 (w755153 f) hf w790002 hV j).2) w437110 w369937 w223311 w930558 w077494 hX
  have e₃ := h₃ E w530396 f n m F Λ q X a τ i hI w741467 w223311 w930558 w077494 hX
  have e₄ := w203464 E k
  linarith

end w920300.w541013

end
