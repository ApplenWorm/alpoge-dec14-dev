module

public import P.M45441
public import P.M22145
import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem w351798 : w837720 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (w837720 ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem w387399 : w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem v076777 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    w373349 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) =
            Γ ⊓ S.v663963 (w837720 ℚ r) ∧
      v569334 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) = ⊥ := by
  simp only [w373349, v569334, w550236, w387399, w351798]
  refine ⟨v747052.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [v747052.Sub.v501117, v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885,
      v747052.Sub.w509559, v747052.Sub.v254729, Submodule.mem_bot, w015096, v834731, w237600,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-v089970 _ (w837720 ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885, v747052.Sub.v254729,
      Submodule.mem_bot, w015096, v834731, w237600, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem w533060
    (h : w322504.w553964 Γ + w322504.w553964 S = w322504.w553964 (Γ ⊓ S.v663963 (w837720 ℚ r)) + Fintype.card κ) :
    w373349 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := v076777 r Γ S
  have e₁ : w322504.w553964 (w550236 Γ S) = w322504.w553964 (w373349 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) +
      w322504.w553964 (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) := w322504.w361357 _ _
  have e₂ := w322504.w361357 (w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S))
  rw [show v747052.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, w322504.w629957, add_zero] at e₂
  refine w322504.w481802 le_top ?_
  rw [w322504.w038050, A.mass, mul_one]
  linarith [w322504.w008455 Γ S]
theorem w996940 (ν : v001272 A) (hΓ : A.v968609 Γ) (hS : A.v968609 S)
    (top : w373349 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.w733565 ν Γ + d.w733565 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (w550236 Γ S) +
        w322504.w553964 S * Real.log q - d.w921249 (w550236 Γ S) (fromCols (w837720 ℚ r) (q • 1)) -
        w894435 (Fintype.card ι + Fintype.card κ) ≤ d.w733565 ν (Γ ⊓ S.v663963 (w837720 ℚ r)) := by
  have hX := w999643 hΓ hS
  have hK := w943417 (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := v076777 r Γ S
  have a := d.w001528 ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.w001528 ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.w830389 hX, w351798, top, d.w780555, d.w582360 ν hΓ hS] at a
  rw [← d.w830389 hK, w387399, h₁, h₂, d.w000748, Finset.sum_empty] at b
  have c := d.w387355 hΓ hS (w837720 ℚ r) 1 hq.ne'
  have e := d.w638775 (w067405 hX (w258868 (fromCols (w837720 ℚ r) (q • 1)) w870049))
  rw [v747052.Sub.v117787, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [v569334, w351798] at a b
  linarith
end w339620
end w357961
