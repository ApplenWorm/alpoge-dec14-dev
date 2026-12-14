module

public import P.M05666
import P.M87874

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w959719
open v746865
variable {A : v746865} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem w655294 (x : ι ⊕ κ → A.M.W) :
    v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [w830422, w179921, w837720]

omit [Fintype ι] in
theorem w830084 (z : κ → A.M.W) :
    v089970 A.M.W (w837720 ℚ (w788089 ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [w830422, w788089, w837720]

theorem w442609 [DecidableEq κ] : (w788089 ι κ).transpose * w788089 ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, w788089, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem w394381 (S : A.M.Sub (ι ⊕ κ)) : v569334 (w179921 ι κ) S = w373349 (w788089 ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, v747052.Sub.v205885, Submodule.mem_bot, v747052.Sub.v501117, w655294,
    w830084]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [w655294] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [w655294]; rfl)⟩

theorem w800353 {T T' : A.M.Sub κ} (h : w373349 (w788089 ι κ) T = w373349 (w788089 ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : w373349 (w788089 ι κ).transpose (w373349 (w788089 ι κ) T) = T := by
    rw [w813250, w442609, w373349, w672750, v747052.Sub.v117787]
  rw [← key T, h, key]

theorem w314722 (S : A.M.Sub (ι ⊕ κ)) :
    w322504.w553964 S = w322504.w553964 (w771921 S) + w322504.w553964 (flat S) := by
  classical
  rw [w322504.w361357 (w837720 ℚ (w179921 ι κ)) S]
  change _ + w322504.w553964 (v569334 (w179921 ι κ) S) = _
  rw [w394381, w373349, w323175 (s := w837720 ℚ (w788089 ι κ).transpose)
    (by rw [← w073068, w442609, w672750])]

theorem w417659 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    v569334 s (w373349 t S) = w373349 t (v569334 (s * t) S) := by
  dsimp only [v569334, w373349]
  rw [w073068, ← v747052.Sub.v915491, v747052.Sub.w394889]

section w964800
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : w179921 ι κ' * p = w179921 ι κ) (h₂ : p * w788089 ι κ = w788089 ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem w478238 : w771921 (w373349 p S) = w771921 S := by
  show w373349 _ (w373349 p S) = w373349 _ S
  rw [w813250, h₁]

include h₂

theorem w487737 : flat (w373349 p S) = w373349 q (flat S) := by
  apply w800353 (ι := ι)
  rw [← w394381, w417659, h₁, w394381, w813250, h₂, w813250]

theorem w140872 :
    w322504.w553964 S - w322504.w553964 (w373349 p S) = w322504.w553964 (flat S) - w322504.w553964 (w373349 q (flat S)) := by
  rw [w314722 S, w314722 (w373349 p S), w478238 h₁, w487737 h₁ h₂]
  ring

theorem w736635 (ℓ : Nat.Primes) :
    A.w546686 ℓ (w179921 ι κ) S + A.w546686 ℓ q (flat S) ≤
      A.w546686 ℓ (w179921 ι κ') (w373349 p S) + A.w546686 ℓ p S := by
  classical
  have e := w084943 ℓ (w179921 ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [w394381, w394381, w487737 h₁ h₂, w104988 ℓ w442609,
    w104988 ℓ w442609, v747052.Sub.v708928, h₂, ← v747052.Sub.v708928,
    (A.pl ℓ).T.w101176 w442609]
  rfl

theorem w434706 :
    A.w752167 (w179921 ι κ) S + A.w752167 q (flat S) ≤ A.w752167 (w179921 ι κ') (w373349 p S) + A.w752167 p S := by
  exact w519717 fun ℓ => w736635 h₁ h₂ S ℓ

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
  ext i (i' | k)
  · simp [Matrix.mul_apply, w179921, w163880, w009095, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, w179921, w163880, w009095]

theorem w896784 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    w163880 (w009095 ι e) (Sum.elim 0 v) * w788089 ι κ = w788089 ι κ' * w163880 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, w788089, w163880, w009095]

theorem v239660 {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.w332342 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.w332342 ι (w771921 S) a c X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧
      A.w332342 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := w865079 (Equiv.sumEmpty ι κ).symm (t := w179921 ι κ)
      (by
        ext i (j | j)
        · simp only [w179921, w223589]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' w573381 _ ih =>
    subst hT
    have h₁ := w014589 (ι := ι) e v
    have h₂ := w896784 (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (w487737 h₁ h₂ S).symm (by rwa [w478238 h₁])
    have key := w332342.step (w009095 ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, w573381 k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [w009095] <;> congr)
    have hn : w009095 ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, w140872 h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.w752167 (w179921 ι _) S + A.w752167 (w163880 e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (w434706 h₁ h₂ S) le_rfl
      _ = _ + (X' + A.w752167 (w179921 ι _) (w373349 (w163880 (w009095 ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end w959719
end w357961
