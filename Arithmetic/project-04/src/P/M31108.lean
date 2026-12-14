import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w282783.W
open Polynomial Set
variable {F : Type} [Field F] {O : ValuationSubring F} {a b : O.ValueGroup} {p q : F[X]}
def v692636 (O : ValuationSubring F) (a : O.ValueGroup) (p : F[X]) : Prop := ∀ i, O.valuation (p.coeff i) ≤ a
theorem v692636.mul (h : v692636 O a p) (h' : v692636 O b q) : v692636 O (a * b) (p * q) := fun i => by
  rw [coeff_mul]; exact Valuation.map_sum_le _ fun x _ => (map_mul _ _ _).trans_le (mul_le_mul' (h _) (h' _))
theorem v692636.pow (h : v692636 O a p) (n : ℕ) : v692636 O (a ^ n) (p ^ n) := by
  induction n with
  | zero => intro i; rw [pow_zero, pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem v692636.comp (h : v692636 O a p) (h' : v692636 O b q) (l : 1 ≤ b) : v692636 O (a * b ^ p.natDegree) (p.comp q) := fun i => by
  rw [comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff]
  refine Valuation.map_sum_le _ fun n m => ?_
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul' (h n) ((h'.pow n i).trans (pow_le_pow_right' l (le_natDegree_of_mem_supp n m)))

section
variable {A : Type} [CommRing A] [Algebra F A] [Algebra O A] [IsScalarTower O F A] {c : F} {x : A} (l : 1 ≤ O.valuation c)
include l
omit [Algebra O A] [IsScalarTower O F A] in
theorem v509008 {t : F} (h : O.valuation t ≤ O.valuation c) (n : ℕ) : t * c⁻¹ ^ (n + 1) ∈ O := by
  have z := zero_lt_one.trans_le l
  rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, pow_succ', ← mul_assoc]
  exact mul_le_one' ((mul_inv_le_iff₀ z).2 (by rwa [one_mul])) (pow_le_one' ((inv_le_one₀ z).2 l) n)
theorem v485831 (m : p.Monic) (h : v692636 O (O.valuation c) p) (z : aeval x p = 0) : IsIntegral O (algebraMap F A c⁻¹ * x) := by
  obtain ⟨q, e, -, n⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap O F) (p := p.scaleRoots c⁻¹) ((lifts_iff_coeff_lifts _).2 fun i => by
    refine (fun (h : (p.scaleRoots c⁻¹).coeff i ∈ O) => ⟨⟨_, h⟩, rfl⟩) ?_
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with k | k | k
    · rw [show p.natDegree - i = p.natDegree - i - 1 + 1 by omega]; exact v509008 l (h i) _
    · rw [k, m.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]; exact one_mem O
    · rw [coeff_eq_zero_of_natDegree_lt k, zero_mul]; exact zero_mem O) ((monic_scaleRoots_iff _).2 m)
  exact ⟨q, n, by rw [← aeval_def, ← aeval_map_algebraMap F, e]; exact scaleRoots_aeval_eq_zero z⟩
theorem v080867 (h : v692636 O (O.valuation c) p) (z : IsIntegral O (algebraMap F A c⁻¹ * x)) : IsIntegral O (algebraMap F A (c ^ (p.natDegree + 1))⁻¹ * aeval x p) := by
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun i m => ?_
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 m)
  have := (isIntegral_algebraMap (R := O) (A := A) (x := ⟨_, v509008 l (h i) j⟩)).mul (z.pow i)
  rw [IsScalarTower.algebraMap_apply O F A] at this
  convert this using 1
  rw [e, ← inv_pow, Algebra.smul_def]
  show _ = algebraMap F A (p.coeff i * c⁻¹ ^ (j + 1)) * _
  simp only [map_mul, map_pow]
  ring
theorem w650654 (i : IsIntegral F x) (z : IsIntegral O (algebraMap F A c⁻¹ * x)) : v692636 O (O.valuation c ^ (minpoly F x).natDegree) (minpoly F x) := by
  have c0 : c ≠ 0 := (Valuation.pos_iff _).1 (zero_lt_one.trans_le l)
  have m := minpoly.monic (z.tower_top (A := F))
  have d := minpoly.dvd F _ (scaleRoots_aeval_eq_zero (r := c) (minpoly.aeval F (algebraMap F A c⁻¹ * x)))
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at d
  have e := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) ((monic_scaleRoots_iff c).2 m) d ((natDegree_scaleRoots _ _).trans_le
    ((natDegree_le_of_dvd (minpoly.dvd F _ (scaleRoots_aeval_eq_zero (r := c⁻¹) (minpoly.aeval F x))) (scaleRoots_ne_zero (minpoly.monic i).ne_zero _)).trans_eq
      (natDegree_scaleRoots _ _)))
  obtain ⟨q, n, w⟩ := z
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F n (minpoly.dvd F (algebraMap F A c⁻¹ * x) (by rw [aeval_map_algebraMap]; exact w))
  rw [m.leadingCoeff, C_1, mul_one] at hr
  intro j
  rw [← e, natDegree_scaleRoots, coeff_scaleRoots, map_mul, map_pow]
  refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_right' l (Nat.sub_le _ _))
  rw [← hr, coeff_map]
  exact O.valuation_le_one _
end

variable [CharZero F]
theorem w057009 {d : ℕ} {Δ : F[X]} (m : Δ.Monic) (e : Δ.natDegree = d + 1) : ∃ Δ₁ : F[X], Δ₁.Monic ∧ Δ₁.natDegree ≤ d ∧ derivative Δ ∣ Δ₁.comp Δ ∧
    ∀ O : ValuationSubring F, (∀ n : ℕ, (n : F)⁻¹ ∈ O) → ∀ γ ≥ 1, v692636 O γ Δ → v692636 O (γ ^ ((d + 2) * d)) Δ₁ := by
  obtain ⟨g, hg⟩ : ∃ g, g = C ((d + 1 : ℕ) : F)⁻¹ * derivative Δ := ⟨_, rfl⟩
  have w113447 : g.natDegree ≤ d := hg ▸ (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le Δ).trans (by omega))
  have w656176 : g.Monic := monic_of_natDegree_le_of_coeff_eq_one d w113447 (by
    rw [hg, coeff_C_mul, coeff_derivative, ← Nat.cast_succ, show Δ.coeff (d + 1) = 1 from e ▸ m.coeff_natDegree, one_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero)])
  have := (AdjoinRoot.powerBasis' w656176).finite
  have i : IsIntegral F (aeval (AdjoinRoot.root g) Δ) := Algebra.IsIntegral.isIntegral _
  have n := (minpoly.natDegree_le (A := F) (aeval (AdjoinRoot.root g) Δ)).trans ((AdjoinRoot.powerBasis' w656176).finrank.trans_le w113447)
  refine ⟨_, minpoly.monic i, n, (hg ▸ dvd_mul_left _ _ : derivative Δ ∣ g).trans (AdjoinRoot.mk_eq_zero.1 ?_), fun O o γ l h j => ?_⟩
  · rw [← AdjoinRoot.aeval_eq, aeval_comp, minpoly.aeval]
  obtain ⟨c, rfl⟩ := O.valuation_surjective γ
  have r := v485831 (x := AdjoinRoot.root g) l w656176 (fun i => by
    rw [hg, coeff_C_mul, coeff_derivative, ← Nat.cast_succ, map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans
      ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (h _))) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have k : 1 ≤ O.valuation (c ^ (Δ.natDegree + 1)) := by rw [map_pow]; exact one_le_pow_of_one_le' l _
  refine (w650654 k i (v080867 l h r) j).trans ((pow_le_pow_right' k n).trans_eq ?_)
  rw [map_pow, e, pow_mul]

theorem w552738 (d : ℕ) : ∀ Δ : F[X], Δ.Monic → Δ.natDegree ≤ d → ∃ (f : F[X]) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
    S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * derivative f ∣ (∏ a ∈ S, (f - C a)) ^ N ∧ ∀ O : ValuationSubring F, (∀ n : ℕ, (n : F)⁻¹ ∈ O) → ∀ γ ≥ 1, v692636 O γ Δ →
      (∀ a ∈ S, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)) ∧ v692636 O (γ ^ (d + 1) ^ (3 * d)) f := by
  classical
  induction d with
  | zero =>
    intro Δ m e
    refine ⟨X, {0}, 0, monic_X, by simp, by simp, by simp, by simp, by simp [m.natDegree_eq_zero.1 (Nat.le_zero.1 e)], fun O _ γ l _ => ⟨by simp, fun i => ?_⟩⟩
    rw [coeff_X]
    split_ifs
    · simpa using l
    · simp
  | succ d ih =>
    intro Δ m e
    have x0 : d.factorial ≤ (d + 1) ^ (3 * d) := (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left d.le_succ d).trans (Nat.pow_le_pow_right d.succ_pos (by omega)))
    have x1 : (d + 2) * d * (d + 1) ^ (3 * d) + (d + 1) ^ (3 * d) ≤ (d + 1 + 1) ^ (3 * (d + 1)) := by
      rw [← Nat.succ_mul, mul_add 3, pow_add, mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.succ_le_of_lt (by rw [mul_one]; nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)]))
    rcases e.lt_or_eq with e | e
    · obtain ⟨f, S, N, a1, a2, a3, w560602, w531508, w142267, a7⟩ := ih Δ m (by omega)
      exact ⟨f, S, N, a1, a2, a3.trans (Nat.factorial_le d.le_succ), w560602, by omega, w142267, fun O o γ l h =>
        have k := pow_le_pow_right' l (le_of_add_le_right x1)
        ⟨fun a s => ((a7 O o γ l h).1 a s).trans k, fun i => ((a7 O o γ l h).2 i).trans k⟩⟩
    obtain ⟨Δ₁, w747348, w583709, w462446, w810668⟩ := w057009 m e
    obtain ⟨f, S, N, a1, a2, a3, -, w531508, w142267, a7⟩ := ih Δ₁ w747348 w583709
    refine ⟨f.comp Δ, insert (f.coeff 0) S, N + 1, a1.comp m (by omega), by rw [natDegree_comp, e]; positivity,
      by rw [natDegree_comp, e, Nat.factorial_succ, mul_comm]; exact Nat.mul_le_mul_left _ a3, Finset.insert_nonempty _ _,
      (Finset.card_insert_le _ _).trans (by omega), ?_, fun O o γ l h => ?_⟩
    · have u := map_dvd (compRingHom Δ) w142267
      have v := map_dvd (compRingHom Δ) (X_dvd_iff.2 (show (f - C (f.coeff 0)).coeff 0 = 0 by simp))
      simp only [map_mul, map_pow, map_prod, map_sub, coe_compRingHom_apply, C_comp, X_comp] at u v
      rw [pow_succ', derivative_comp]
      exact mul_dvd_mul (v.trans (Finset.dvd_prod_of_mem (fun a => f.comp Δ - C a) (Finset.mem_insert_self _ _))) ((mul_dvd_mul_right w462446 _).trans
        (u.trans (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_insert _ _)) N)))
    · obtain ⟨c1, c2⟩ := a7 O o _ (one_le_pow_of_one_le' l _) (w810668 O o γ l h)
      rw [← pow_mul] at c1 c2
      have k := pow_le_pow_right' l (le_of_add_le_left x1)
      refine ⟨Finset.forall_mem_insert _ _ _ |>.2 ⟨(c2 0).trans k, fun a s => (c1 a s).trans k⟩, fun i => (c2.comp h l i).trans ?_⟩
      rw [← pow_add]
      exact pow_le_pow_right' l ((Nat.add_le_add_left (a3.trans x0) _).trans x1)
end w258468.w282783.W
