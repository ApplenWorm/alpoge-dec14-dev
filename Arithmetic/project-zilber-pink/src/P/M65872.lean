import Mathlib
import P.M70059
import P.M68187
import P.M68368
import P.M05344
import P.M37046
import P.M83500
import P.M24568
import P.M98202

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w598703.w239012

noncomputable section

theorem w300510 {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (w733392.G.w403893 ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have w434411 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : w733392.G.w403893 ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [w733392.G.w403893, f]
    | some i => simp [w733392.G.w403893, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := w434411
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem w187187 : w598703.w553107 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, w733392.v818239 (φ x) = w733392.v818239 x := fun x => w733392.G.w987207 F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨w686025, w551337, w692200, -, -, -⟩ := w211692.w849443.w729888
  have w072793 : w733392.v818239 (1 : ℂ) = 0 := by
    have h := w692200 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have w099339 : w733392.v818239 (-1 : ℂ) = 0 := by
    have h := w692200 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, w072793] at h
    norm_num at h
    linarith
  have w560948 : w733392.v818239 (1 : F) = 0 := by rw [← hφ, map_one, w072793]
  have hmul : ∀ u v : F, w733392.v818239 (u * v) ≤ w733392.v818239 u + w733392.v818239 v := by
    intro u v
    have h := w686025 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have w462571 : ∀ (u : F) (r : ℤ), w733392.v818239 (u ^ r) = |(r : ℝ)| * w733392.v818239 u := by
    intro u r
    have h := w692200 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ w733392.v818239 x := fun x => w211692.w849443.w591507.w297631 x
  have w728137 : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      w733392.v818239 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, w733392.v818239 (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [w560948]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, w462571 u⟩
    · have e2 : w733392.v818239 ((φ v)⁻¹) = w733392.v818239 v := by
        have h := w692200 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := w686025 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := w551337 (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, w099339] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have w323894 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have w000881 : w733392.v818239 (MvPolynomial.aeval y G) = w733392.v818239 (MvPolynomial.aeval ξ G) := by
      rw [w323894, MvPolynomial.aeval_algebraMap_apply]
      exact w733392.G.w987207 K F (algebraMap K F) _
    have hξ : ∀ i, w733392.v818239 (ξ i) = w733392.v818239 (y i) := fun i =>
      (w733392.G.w987207 K F (algebraMap K F) (ξ i)).symm
    have w616420 := w733392.G.w045414 K ι G ξ
    rw [w733392.G.w851098 K] at w616420
    have hpj := w300510 ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * w598703.v568159 y := by
      unfold w598703.v568159
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [w733392.G.w851098 K, hξ]
    have w463900 : Real.log (w733392.G.w061632 G : ℝ) ≤ (w733392.G.w061632 G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have w795580 : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [w000881]
    have h1 : (Module.finrank ℚ K : ℝ) * w733392.v818239 (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * w598703.v568159 y + (w733392.G.w061632 G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (w733392.G.w403893 ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * w598703.v568159 y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj w795580
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (w733392.G.w061632 G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (w733392.G.w061632 G : ℝ) :=
        mul_le_mul_of_nonneg_left w463900 hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold w598703.w544947 w598703.v568159
    calc w733392.v818239 (∏ i, y i ^ a i) ≤ ∑ i, w733392.v818239 (y i ^ a i) := w728137 _ _
      _ = ∑ i, |(a i : ℝ)| * w733392.v818239 (y i) := Finset.sum_congr rfl fun i _ => w462571 _ _
      _ ≤ ∑ i, T * w733392.v818239 (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, w733392.v818239 (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy w157985 ha0 w350689 hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have w855329 : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have w883883 : ∀ b : Fin n → ℤ, w211692.w721536 b P = φ (w598703.w544947 b y) := by
      intro b
      unfold w211692.w721536 w598703.w544947
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [w855329, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [w855329]; exact (map_ne_zero φ).mpr (hy j)
    have w409534 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [w855329]; exact halg _
    have w550723 : ∀ j, w733392.v818239 (P (Sum.inr j)) ≤ H := fun j => by rw [w855329, hφ]; exact w157985 j
    have hPa : w211692.w721536 a P = 1 := by rw [w883883, w350689, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, w055743, w959584, hbz, -, w514821⟩ :=
        w211692.w849443.w591507.w948760 0 n P a H Q hP0 w409534 w550723 ha0 hPa hQ
      refine ⟨b, w055743, w959584, hbz, ?_⟩
      rw [w883883, hφ] at w514821
      exact w514821
    · intro w146646
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = w598703.v201174 y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have w887421 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [w855329]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        w211692.w849443.w591507.w255765 w211692.w849443.w550940 w211692.w849443.w465531 0 n P a H Q (w598703.v201174 y) K'
          inferInstance hr.le w887421 hP0 w550723 ha0 hPa hQ w146646
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [w883883] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end w598703.w239012
