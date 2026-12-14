import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w395727)

private theorem w472989 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (v608917 p)) (c : σ → v608917 p) (hc : ∀ α, IsUnit (c α)) :
    w012146 (Matrix.of fun α l => c α * w α l) ↔ w012146 w := by
  let v : σ → (w080701.w702044 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold w012146
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold w012146
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem w691753 (w : σ → 𝒜 → A.v129527) (u : σ → A.v129527)
    (hu : ∀ α, IsUnit (P.2 (u α))) : w999350 P (w155615 u w) ↔ w999350 P w := by
  have h := w472989 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [w999350, w155615, map_mul] using h

omit [DecidableEq σ] in
private theorem w283211 (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (u : σ → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.w557519 P Z (w155615 u w) a y e p ↔ S.w557519 P Z w a y e p := by
  have w167635 : w999350 P w → ∀ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) Z E p →
      S.v749107 (w155615 u w) a P E = S.v749107 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).w515110.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [v501792.v749107, w155615, map_mul] using h
  rw [v501792.w557519, v501792.w557519, w691753 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← w167635 hw E hE]
    exact h E hE
  · rw [w167635 hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem w802309 (w : σ → 𝒜 → A.v129527) (c : A.v129527) (α γ β : σ) (l : 𝒜) :
    (P.2 (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [w025540, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem w880839 [Finite σ] (w : σ → 𝒜 → A.v129527) (c : A.v129527) {α γ : σ} (hαγ : α ≠ γ)
    (hw : w999350 P w) : w999350 P (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [w999350, w012146, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, w802309,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem w271773 (hPK : w289083) (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.w557519 P Z w a y e p) :
    S.w557519 P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem w353415 (hPK : w289083) (hP : P ∈ S.W) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.v129527) {α γ : σ} (hαγ : α ≠ γ)
    (w378092 : ∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l)
    (h : S.w557519 P Z w a y e p) :
    S.w557519 P Z (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨w880839 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).w381272 _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr w378092]
  exact h E hE

theorem w385397 : w208988 := by
  intro hPK w209468 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => w283211 S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ w695666 hM w344452 h
  have w606045 : IsUnit ((N : v608917 P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact w344452
  have hN : IsUnit (P.2 (-(N : A.v129527))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left w606045).neg
  have w573381 : IsUnit (P.2 (v : A.v129527)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right w606045
  have w378092 : ∀ l, w499190 (fun j => w308158 (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      w499190 (fun j => w308158 (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (w209468 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 w695666) h2
    · exact zero_le
    · exact le_rfl
  have h2 := w271773 S P hPK hP Z _ _ y e p α γ h
  have h3 := (w283211 S P hP Z _ (Function.update 1 α (-(N : A.v129527)))
    (w308158 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := w353415 S P hPK hP Z _ _ y e p 1 hαγ w378092 h3
  have h5 := (w283211 S P hP Z _ (Function.update 1 γ (v : A.v129527))
    (w308158 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using w573381
      · simp [hβ]).2 h4
  convert h5 using 2
  have w487710 : ((M : ℤ) : A.v129527) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [w025540, w155615, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases w223819 : β = γ
    · subst w223819
      simp [hαγ, hβα, Equiv.swap_apply_right, w487710]
      ring
    · simp [hβα, w223819, Ne.symm hβα, Ne.symm w223819, Equiv.swap_apply_of_ne_of_ne hβα w223819]

end w439130.w906888.w682013.v992012
