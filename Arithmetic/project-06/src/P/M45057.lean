module

public import P.M05666

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w959719
open v746865
variable {A : v746865} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem w655294 (x : ι ⊕ κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [w830422, w179921]

omit [Fintype ι] in
theorem w830084 (z : κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w788089 ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [w830422, w788089]

theorem w442609 [DecidableEq κ] : (w788089 ι κ).transpose * w788089 ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, w788089, Matrix.one_apply, eq_comm]

theorem w394381 (S : A.M.Sub (ι ⊕ κ)) : v569334 (w179921 ι κ) S = w373349 (w788089 ι κ) (flat S) := by
  refine w208474 fun x => ?_
  simp only [v695908, v205885, v860310, v501117, w655294, w830084]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem w800353 {T T' : A.M.Sub κ} (h : w373349 (w788089 ι κ) T = w373349 (w788089 ι κ) T') : T = T' := by
  classical
  have := congrArg (w373349 (w788089 ι κ).transpose) h
  rwa [w813250, w813250, w442609, w373349, w373349, w672750, v117787, v117787] at this

theorem w314722 (S : A.M.Sub (ι ⊕ κ)) : w322504.w553964 S = w322504.w553964 (w771921 S) + w322504.w553964 (flat S) := by
  classical
  have hs : w837720 ℚ (w788089 ι κ).transpose * w837720 ℚ (w788089 ι κ) = 1 := by
    rw [← w073068, w442609, w672750]
  rw [w322504.w361357 (w837720 ℚ (w179921 ι κ)) S, ← w323175 hs (flat S)]
  exact congrArg (_ + w322504.w553964 ·) (w394381 S)

theorem w417659 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    v569334 s (w373349 t S) = w373349 t (v569334 (s * t) S) := by
  refine w208474 fun z => ?_
  simp only [v695908, v205885, v860310, v501117, w073068, w963817]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section w964800
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : w179921 ι κ' * p = w179921 ι κ) (h₂ : p * w788089 ι κ = w788089 ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem w478238 : w771921 (w373349 p S) = w771921 S := by
  rw [w771921, ← w373349, w813250, h₁]

include h₂

theorem w487737 : flat (w373349 p S) = w373349 q (flat S) := by
  apply w800353 (ι := ι)
  rw [← w394381, w417659, h₁, w394381, w813250, w813250, h₂]

theorem w140872 :
    w322504.w553964 S - w322504.w553964 (w373349 p S) = w322504.w553964 (flat S) - w322504.w553964 (w373349 q (flat S)) := by
  rw [w314722 S, w314722 (w373349 p S), w478238 h₁, w487737 h₁ h₂]
  ring

theorem w736635 (ℓ : Nat.Primes) :
    A.w546686 ℓ (w179921 ι κ) S + A.w546686 ℓ q (flat S) ≤ A.w546686 ℓ (w179921 ι κ') (w373349 p S) + A.w546686 ℓ p S := by
  classical
  rw [← w084943, h₁, w394381, w394381, w487737 h₁ h₂, w104988 ℓ w442609,
    w104988 ℓ w442609, v708928, h₂, ← v708928]
  exact add_le_add_right (w688876 _ w442609 _ _) _

theorem w434706 :
    A.w752167 (w179921 ι κ) S + A.w752167 q (flat S) ≤ A.w752167 (w179921 ι κ') (w373349 p S) + A.w752167 p S :=
  w519717 (w736635 h₁ h₂ S)

end w964800

def w009095 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem w014589 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    w179921 ι κ' * w163880 (w009095 ι e) (Sum.elim 0 v) = w179921 ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, w179921, w163880, w009095, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, w179921, w163880, w009095]

theorem w896784 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    w163880 (w009095 ι e) (Sum.elim 0 v) * w788089 ι κ = w788089 ι κ' * w163880 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, w788089, w163880, w009095]

theorem v239660 {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.w332342 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.w332342 ι (w771921 S) a c X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧
      A.w332342 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : w179921 ι κ = w223589 ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [w179921, w223589, hi]
      · exact isEmptyElim k
    obtain ⟨h0, w907166⟩ := w865079 (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert w907166 using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' w573381 _ ih =>
    subst hT
    have h₁ := w014589 (ι := ι) e v
    have h₂ := w896784 (ι := ι) e v
    obtain ⟨X₁, hX, w907166⟩ := ih (w373349 (w163880 (w009095 ι e) (Sum.elim 0 v)) S) (w487737 h₁ h₂ S).symm
      (by rwa [w478238 h₁])
    have w424931 := w332342.step (w009095 ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact w573381 k hj)
      (by convert w907166 using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.w752167 (w163880 (w009095 ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.w752167 (w163880 e v) (flat S) + X' + A.w752167 (w179921 ι κ) S + X
          = A.w752167 (w179921 ι κ) S + A.w752167 (w163880 e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (w434706 h₁ h₂ S) _
        _ = A.w752167 (w163880 (w009095 ι e) (Sum.elim 0 v)) S +
            (X' + A.w752167 (w179921 ι κ') (w373349 (w163880 (w009095 ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [w140872 h₁ h₂] at w424931
      convert w424931 using 1
      simp only [w009095, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end w959719
end w357961
