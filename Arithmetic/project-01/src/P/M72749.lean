import P.M37412

set_option autoImplicit false
namespace w675311.E.w590728
open MvPolynomial Module
open w341306 (v489348 v074912)

theorem w719260 (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] :
    finrank ℚ K * finrank K E = finrank ℚ E := finrank_mul_finrank ℚ K E

theorem v224196 {K L L' : Type} [Field K] [NumberField K] [Field L] [Field L'] [NumberField L'] [Algebra K L] [Algebra K L']
    (ι τ : L →ₐ[K] L') : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : Algebra E L') (ι' τ' : L →ₐ[K] E),
      (∀ x, algebraMap E L' (ι' x) = ι x) ∧ (∀ x, algebraMap E L' (τ' x) = τ x) ∧ finrank K E ≤ finrank K L * finrank K L := by
  refine ⟨(ι.fieldRange ⊔ τ.fieldRange : IntermediateField K L'), inferInstance, inferInstance, inferInstance, inferInstance,
    (IntermediateField.inclusion le_sup_left).comp ι.rangeRestrict,
    (IntermediateField.inclusion le_sup_right).comp τ.rangeRestrict, fun _ => rfl, fun _ => rfl, ?_⟩
  have h := IntermediateField.finrank_sup_le ι.fieldRange τ.fieldRange
  have e : ∀ f : L →ₐ[K] L', finrank K L = finrank K f.fieldRange := fun f =>
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq
  rwa [← e, ← e] at h

theorem card {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field L'] [Algebra K L] [Algebra K L']
    [Fintype (L →ₐ[K] L')] {σ N : ℕ} (h : finrank ℚ L ≤ σ * finrank ℚ K) (hN : N ≤ σ) :
    finrank K L ≤ σ ∧ Fintype.card ((L →ₐ[K] L') × Fin N × Fin N) ≤ σ * (σ * σ) := by
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have h1 : finrank K L ≤ σ := by
    rw [← w719260 K L, mul_comm] at h
    exact Nat.le_of_mul_le_mul_right h finrank_pos
  refine ⟨h1, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul ((card_algHom_le_finrank K L L').trans h1) (Nat.mul_le_mul hN hN)

theorem v952775 {X u Δ : ℝ} {ρ b M D m : ℕ} (x : 2 ≤ X) (w024994 : 0 ≤ Δ) (hu : u ≤ X) (hρ : (ρ : ℝ) ≤ X)
    (hb : (b : ℝ) ≤ ((1 : ℕ) + X) ^ m) (hD : (D : ℝ) ≤ X) (hM : M * Δ ≤ X) :
    u * ρ ^ 4 * b * (M * D : ℕ) * Δ * X ≤ X ^ (8 + 2 * m) := by
  have x0 : 0 ≤ X := by linarith
  have h1 : (b : ℝ) ≤ (X ^ 2) ^ m := hb.trans (pow_le_pow_left₀ (by positivity) (by rw [Nat.cast_one]; nlinarith) m)
  calc u * ρ ^ 4 * b * (M * D : ℕ) * Δ * X = u * ρ ^ 4 * b * D * (M * Δ) * X := by push_cast; ring
    _ ≤ X * X ^ 4 * (X ^ 2) ^ m * X * X * X := by gcongr
    _ = X ^ (8 + 2 * m) := by ring

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] {s N : ℕ}

theorem up {H : ℝ} {x : L} (h : v489348 H x) (f : L →+* E) : v489348 H (f x) :=
  ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩

theorem v182749 (w841755 : w800738) (f : L →ₐ[K] E) (w : Matrix (Fin N) (Fin N) L) (F : w572068 s N K) :
    map (f : L →+* E) (w547636 w (map (algebraMap K L) F)) = w547636 (w.map (f : L →+* E)) (map (algebraMap K E) F) := by
  rw [((w841755 s N L _).2.2.2.2.2.1 E _).1, map_map, f.comp_algebraMap]

theorem w084346 (w841755 : w800738) (ι τ : L →ₐ[K] E) (h : GL (Fin N) L) (F : w572068 s N K) {H B : ℝ} (h1 : 1 ≤ H)
    (hT : ∀ α, v489348 H ((w547636 h.val (map (algebraMap K L) F)).coeff α))
    (z : ∀ g : GL (Fin N) E, (∀ α, v074912 H ((map (ι : L →+* E) (w547636 h.val (map (algebraMap K L) F))).coeff α) ∧
      v074912 H ((w547636 g.val (map (ι : L →+* E) (w547636 h.val (map (algebraMap K L) F)))).coeff α)) → ∀ i j, v074912 B (g.val i j))
    (i j : Fin N) : v074912 B (∑ k, ι ((h⁻¹).val i k) * τ (h.val k j)) := by
  have e1 := w102184.w492187 w841755 (Matrix.GeneralLinearGroup.map (ι : L →+* E) h) (h.val.map (τ : L →+* E)) (map (algebraMap K E) F)
  rw [← v182749 w841755 τ] at e1
  have e2 : w547636 ((Matrix.GeneralLinearGroup.map (ι : L →+* E) h)⁻¹ * Matrix.GeneralLinearGroup.map (τ : L →+* E) h).val
      (map (ι : L →+* E) (w547636 h.val (map (algebraMap K L) F))) = map (τ : L →+* E) (w547636 h.val (map (algebraMap K L) F)) := by
    rw [v182749 w841755 ι]
    exact e1
  exact z ((Matrix.GeneralLinearGroup.map (ι : L →+* E) h)⁻¹ * Matrix.GeneralLinearGroup.map (τ : L →+* E) h) (fun α => by
    rw [e2, coeff_map, coeff_map]
    exact ⟨w102184.size (up (hT α) _) h1, w102184.size (up (hT α) _) h1⟩) i j

end w675311.E.w590728
