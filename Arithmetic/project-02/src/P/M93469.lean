import P.M83199
import P.M80705
import P.M84631
import P.M49913

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119
open w874488 w243614 w683542



private theorem w416635 {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (w387345 : w209013 G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra w713276
  push Not at w713276
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [w713276 j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := w387345 L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact w713276 i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem w916673 {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem w886238 {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have w791419 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff w791419]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact w916673 R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem w575963 {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, w541206.w371391 (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra w713276
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, w713276]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases w163131 : g j = 0
    · simp [w163131]
    · have w268762 : j ∈ t := Finset.mem_filter.2 ⟨hj, w163131⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j w268762) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem w467796 : w022870 := by
  intro cells w283160 w648113 pm δ L _ G X hpos
  obtain ⟨hG, w387345, w295639, w966046, hX1, ρ, w751357⟩ := id hpos
  have hmem : ∀ y, y ∈ v110816 X ↔ v024771 X y := ((w283160 δ L G hG).2 _ X ρ w751357).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (w751357.2.1 i).1
  have hreg : ∀ y, y ∈ v110816 X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, v063466 X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have w066488 : X 0 ≠ 0 := by
    rw [w966046]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := w465852 hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, w751357.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    w232845 _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (w416635 hG w387345 k)
  have w789389 : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : v110816 X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, v504438 X 0 w066488]; exact ⟨fun h => h.1, fun h => ⟨h, w789389 y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 w066488 hL, (X 0)⁻¹, inv_ne_zero w066488, fun i => ?_⟩
    rw [heq, v504438 X 0 w066488]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [w066488]; simp⟩
  · have hle₁ : v110816 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [v504438 X 0 w066488]; exact hy.1
    have hle₂ : v110816 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [v504438 X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ v110816 X := fun y h₁ h₂ => by
      rw [v504438 X 0 w066488] at h₁; rw [v504438 X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 w066488 hL
      have := hnorm 2 h2 hL
      exact w886238 _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, w644668⟩ := pm δ L G X hpos
      have w009574 : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have w668591 : D.map (RingHom.id L) = D := by
        cases D; simp only [w541206.w569116.map, w541206.w569116.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have w633072 : D.ring = v110816 X := by
        have := w644668 L (RingHom.id L); rwa [w668591, w009574] at this
      have hmonic := (cells.w930249.w814691 L (w236986 δ) D hD).2.1
      have w887369 : ∀ j, D.f (2 * w236986 δ + j) ∈ v110816 X := fun j => by
        rw [← w633072]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, w562137⟩ := w857379 δ G X hG w295639 w751357.1 w066488 (by rw [hX1]) h2
        (fun j => D.f (2 * w236986 δ + j))
        (w575963 (2 * w236986 δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (w887369 j)) (fun j => hle₂ (w887369 j))
      exact ⟨c, hc0, fun i => hinf _ (w562137 i).1 (w562137 i).2⟩


end w439130.w705092.w151119
