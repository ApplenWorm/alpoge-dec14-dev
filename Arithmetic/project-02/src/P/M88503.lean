module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w607049
open scoped IsMulCommutative

theorem w074330 {F A E : Type} [Field F] [CharZero F] [CommRing A] [Algebra F A] [Field E]
    [Algebra F E] {d : ℕ} (U : Fin d → Derivation F A A)
    (hU : ∀ i j a, U i (U j a) = U j (U i a)) (ε : A →ₐ[F] E) :
    ∃ Φ : A →ₐ[F] MvPowerSeries (Fin d) E, (∀ a, MvPowerSeries.constantCoeff (Φ a) = ε a) ∧
      ∀ j a, MvPowerSeries.pderiv j (Φ a) = Φ (U j a) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨P, hP0, hPs⟩ : ∃ P : (Fin d →₀ ℕ) → Module.End F A, P 0 = 1 ∧
      ∀ n i, P (n + Finsupp.single i 1) = P n * (U i).toLinearMap := by
    let L : Fin d → Module.End F A := fun j => (U j).toLinearMap
    have hL : (Set.range L).Pairwise Commute := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      exact LinearMap.ext fun a => hU i j a
    have := Submonoid.isMulCommutative_closure _ hL
    let g : Fin d → Submonoid.closure (Set.range L) :=
      fun j => ⟨L j, Submonoid.subset_closure ⟨j, rfl⟩⟩
    refine ⟨fun n =>
      ((n.prod fun j k => g j ^ k : Submonoid.closure (Set.range L)) : Module.End F A),
      by simp, fun n i => ?_⟩
    dsimp only
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j k => g j ^ k) (pow_zero _), pow_one, Submonoid.coe_mul]
  have hP1 : ∀ n i a, P (n + Finsupp.single i 1) a = P n (U i a) := fun n i a => by
    rw [hPs]; rfl
  obtain ⟨c, hc0, hcs, hc⟩ : ∃ c : (Fin d →₀ ℕ) → E, c 0 = 1 ∧
      (∀ n i, c (n + Finsupp.single i 1) = c n * ((n i : E) + 1)) ∧ ∀ n, c n ≠ 0 := by
    refine ⟨fun n => ∏ j, ((n j).factorial : E), by simp, fun n i => ?_,
      fun n => Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (n j).factorial_ne_zero⟩
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun j hj => by
        rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]]
    rw [Finsupp.single_eq_same, Nat.factorial_succ]
    push_cast
    ring
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A →ₗ[F] MvPowerSeries (Fin d) E,
      ∀ a n, MvPowerSeries.coeff n (Ψ a) = ε (P n a) / c n :=
    ⟨{ toFun := fun a n => ε (P n a) / c n
       map_add' := fun a b => funext fun n => by
         change ε (P n (a + b)) / c n = ε (P n a) / c n + ε (P n b) / c n
         rw [map_add, map_add, add_div]
       map_smul' := fun r a => funext fun n => by
         change ε (P n (r • a)) / c n = r • (ε (P n a) / c n)
         rw [map_smul, map_smul, smul_div_assoc] }, fun _ _ => rfl⟩
  have hcast : ∀ (m : Fin d →₀ ℕ) i, ((m i : E) + 1) ≠ 0 := fun m i => by
    exact_mod_cast Nat.succ_ne_zero (m i)
  have hsplit : ∀ (f : MvPowerSeries (Fin d) E) m i,
      MvPowerSeries.coeff (m + Finsupp.single i 1) f =
      MvPowerSeries.coeff m (MvPowerSeries.pderiv i f) / ((m i : E) + 1) := fun f m i => by
    rw [MvPowerSeries.coeff_pderiv, mul_div_cancel_right₀ _ (hcast m i)]
  have w554030 : ∀ n : Fin d →₀ ℕ, n ≠ 0 → ∃ m i, n = m + Finsupp.single i 1 := by
    intro n hn
    obtain ⟨i, hi : n i ≠ 0⟩ := Finsupp.ne_iff.mp hn
    exact ⟨n - Finsupp.single i 1, i,
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))).symm⟩
  have h0 : ∀ a, MvPowerSeries.constantCoeff (Ψ a) = ε a := fun a => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ, hP0, hc0, div_one]
    rfl
  have hD : ∀ i a, MvPowerSeries.pderiv i (Ψ a) = Ψ (U i a) := by
    intro i a
    ext m
    rw [MvPowerSeries.coeff_pderiv, hΨ, hΨ, hP1, hcs]
    field_simp [hc m, hcast m i]
  have hmul : ∀ (k : ℕ) (n : Fin d →₀ ℕ), n.degree = k → ∀ a b,
      MvPowerSeries.coeff n (Ψ (a * b)) = MvPowerSeries.coeff n (Ψ a * Ψ b) := by
    intro k
    induction k with
    | zero =>
      intro n hn a b
      rw [(Finsupp.degree_eq_zero_iff n).mp hn, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_mul MvPowerSeries.constantCoeff,
        h0, h0, map_mul ε]
    | succ k ih =>
      intro n hn a b
      obtain ⟨m, i, rfl⟩ := w554030 n (by rintro rfl; simp at hn)
      have hm : m.degree = k := by simpa using hn
      rw [hsplit, hsplit, hD, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_add, map_add, map_add, ih m hm, ih m hm, hD, hD]
  have w733541 : ∀ a b, Ψ (a * b) = Ψ a * Ψ b := fun a b =>
    MvPowerSeries.ext fun n => hmul _ n rfl a b
  have w564872 : Ψ 1 = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_one, map_one]
    · obtain ⟨m, i, rfl⟩ := w554030 n hn
      rw [hsplit, hsplit, hD, Derivation.map_one_eq_zero, map_zero, MvPowerSeries.pderiv_one]
  exact ⟨AlgHom.ofLinearMap Ψ w564872 w733541, h0, hD⟩

end w387988.w607049
