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
variable {A : v746865} (d : v622112 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem w351798 : w837720 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (w837720 ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem w387399 : w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem v076777 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    w373349 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) =
            Γ ⊓ S.v663963 (w837720 ℚ r) ∧
      v569334 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)) = ⊥ := by
  have w356766 : ∀ {x}, x ∈ (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        v089970 A.M.W (w837720 ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [v569334, w351798, v695908, w509559, v205885, v860310, w015096, v834731,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, v089970 A.M.W (w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [w387399, w015096, v834731, w237600, add_zero]
  refine ⟨w998530 fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => v860310.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := w356766.1 hx
    rw [fst]
    exact ⟨h₁, v205885.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-v089970 A.M.W (w837720 ℚ r) y), w356766.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ v860310.1 (v205885.1 hx.2)
    have h₂ := (w356766.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem w533060 (h : w322504.w553964 Γ + w322504.w553964 S = w322504.w553964 (Γ ⊓ S.v663963 (w837720 ℚ r)) + Fintype.card κ) :
    w373349 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S) = ⊤ := by
  have h₁ := w322504.w361357 (w837720 ℚ (fromCols r (1 : Matrix κ κ ℤ))) (w550236 Γ S)
  have h₂ := w322504.w361357 (w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (v569334 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S))
  have e₁ := congrArg w322504.w553964 (v076777 r Γ S).1
  have e₂ := congrArg w322504.w553964 (v076777 r Γ S).2
  rw [w322504.w629957] at e₂
  rw [w322504.w008455] at h₁
  refine w322504.w481802 le_top ?_
  rw [w322504.w038050, A.mass]
  linarith

theorem w996940 (ν : v001272 A) (hΓ : A.v968609 Γ) (hS : A.v968609 S)
    (top : w373349 (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.w733565 ν Γ + d.w733565 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (fromCols r (1 : Matrix κ κ ℤ)) (w550236 Γ S) +
        w322504.w553964 S * Real.log q - d.w921249 (w550236 Γ S) (fromCols (w837720 ℚ r) (q • 1)) -
        w894435 (Fintype.card ι + Fintype.card κ) ≤ d.w733565 ν (Γ ⊓ S.v663963 (w837720 ℚ r)) := by
  have hsum := w999643 hΓ hS
  have hK := w943417 (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.w001528 ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.w001528 ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.w387355 hΓ hS (w837720 ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.w638775 (w067405 hsum (w258868 (fromCols (w837720 ℚ r) (q • (1 : Matrix κ κ ℚ))) w870049))
  rw [top, d.w780555, d.w582360 ν hΓ hS, ← d.w830389 hsum, w351798] at h₁
  rw [(v076777 r Γ S).1, (v076777 r Γ S).2, d.w000748, Finset.sum_empty, ← d.w830389 hK, w387399] at h₂
  rw [v747052.Sub.v117787, abs_of_pos (Rat.cast_pos.2 hq), ← w351798] at scale
  rw [← w351798] at h₁
  linarith

end w339620
end w357961
